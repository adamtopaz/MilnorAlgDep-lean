#!/usr/bin/env python3
"""Check the Tau Ceti dependency against the security rule (CLAUDE.md, section "Tau Ceti").

Run it before any `lake` command after a change to the dependencies; CI runs it in every job
after the caches are restored. It needs `gh` (authenticated, or `GH_TOKEN` set) for the GitHub
API, and never runs anything from the Tau Ceti checkout: it reads files there and asks git for
`HEAD`, the tracked files and the modified files.

Checks (each failure is reported; the exit status is 1 if there is any):

1. Lake redirections. Lake replaces manifest entries by those of
   `<workspace>/.lake/package-overrides.json` and of `lake --packages <file>`, rewrites package
   URLs from `LAKE_PKG_URL_MAP`, takes Reservoir and cache endpoints and a system configuration
   from the environment, and reads its machine-wide artifact cache by default (falling back to
   the workspace root's `enableArtifactCache`). So: no overrides file in the root or the site
   workspace, nothing tracked under `.lake` or `site/.lake`, none of these environment variables
   set, no `~/.lake/config.toml`, and none of the corresponding flags or variables in the CI
   files and the scripts CI runs. The text scan is a tripwire for accidents, not a security
   boundary: changes to workflows and scripts are reviewed by diff.
2. Our Lake configuration. No `lakefile.lean` in the root or `site/` (Lake would prefer it).
   Both `lakefile.toml` files contain only allow-listed keys (top level, `leanOptions`,
   `[[require]]`, `[[lean_lib]]`), set `enableArtifactCache = false`, and require exactly the
   expected packages: the root `mathlib` and `TauCeti` by official git URL and full commit SHA;
   the site the root by path `..` (first) and Verso by its official URL. Only the site sets
   `packagesDir`, to `../.lake/packages`.
3. Both manifests, field by field. Top-level fields as expected (`packagesDir` is
   `.lake/packages` at the root and `../.lake/packages` in the site). Every entry has exactly
   the fields of its type; git entries have `subDir = null`, `manifestFile =
   "lake-manifest.json"`, `configFile` one of `lakefile.lean`/`lakefile.toml` (Lake loads a
   dependency's configuration from the path recorded there), an official Reservoir scope or
   none, a full commit SHA, and a github.com URL. Tau Ceti and Mathlib are at the lakefile pins
   (Tau Ceti not through Reservoir). The only path entry is the site's `MilnorAlgDep = ".."`.
   The site's other packages are the root's (same entry up to `inherited`, `scope`,
   `inputRev`) and the allow-listed Verso packages.
4. Tau Ceti at the pin (GitHub API). The pin is at or behind `security-audit` (resolved to a
   commit SHA first), and is the audit bootstrap or a descendant of it (named in their
   `docs/security-audit.md`). At the pin there is no `lakefile.lean` and no `.lake`, and
   `lakefile.toml` is the blob recorded in `scripts/tauceti-reviewed.txt` with the pin (Tau
   Ceti's audit does not cover its Lake configuration). Every entry of Tau Ceti's manifest is
   in ours as a whole entry (Mathlib's `inputRev` is our pin), ours has nothing else besides
   Tau Ceti, and the toolchain is Tau Ceti's.
5. The local checkout `.lake/packages/TauCeti`, if present (skipped with `--pre-update`):
   `HEAD` is the pin, no tracked file is modified or under `.lake`, `lakefile.toml` is the
   reviewed blob, and there is no `lakefile.lean`. A warning (not a failure) lists compiled Tau
   Ceti modules that nothing in this tree imports: they are expected when branches share
   `.lake/packages`, but could also be an unpacked prebuilt cache.

Usage: python3 -I scripts/check-tauceti-pin.py [--pre-update]

`--pre-update` is for a pin bump (CLAUDE.md): after the hand edits, the local checkout is
still at the old pin. It runs everything except check 5; then `lake update TauCeti`, and the
full check before any other `lake` command.
"""

import argparse
import base64
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import tomllib

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPO = "TauCetiProject/TauCeti"
TAUCETI_URL = f"https://github.com/{REPO}"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4"
VERSO_URL = "https://github.com/leanprover/verso"
# The site's packages besides the root's: Verso and its dependencies.
VERSO_PACKAGES = {
    "verso": VERSO_URL,
    "subverso": "https://github.com/leanprover/subverso",
    "MD4Lean": "https://github.com/acmepjz/md4lean",
    "illuminate": "https://github.com/leanprover/illuminate",
}
# Tau Ceti's audit bootstrap: "earlier intermediate commits are grandfathered, not individually
# audited" (their docs/security-audit.md).
BOOTSTRAP = "8eecb48e9b51da99ca119f190a64ca43c100795b"
REVIEWED = ROOT / "scripts" / "tauceti-reviewed.txt"
SHA = re.compile(r"[0-9a-f]{40}")
GITHUB_URL = re.compile(r"https://github\.com/[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+")

MANIFEST_VERSION = "1.3.0"
MANIFEST_KEYS = {"version", "packagesDir", "packages", "name", "lakeDir", "fixedToolchain"}
GIT_KEYS = {"url", "type", "subDir", "scope", "rev", "name", "manifestFile", "inputRev",
            "inherited", "configFile"}
PATH_KEYS = {"type", "scope", "name", "manifestFile", "inherited", "dir", "copy", "configFile"}
CONFIG_FILES = {"lakefile.lean", "lakefile.toml"}
SCOPES = {"", "leanprover", "leanprover-community"}

# Allow-lists for our two lakefiles. A new key fails until it is reviewed and added here.
LAKEFILES = {
    "root": {
        "path": ROOT / "lakefile.toml",
        "top": {"name", "version", "keywords", "defaultTargets", "enableArtifactCache",
                "leanOptions", "require", "lean_lib"},
        "leanOptions": {"pp.unicode.fun", "relaxedAutoImplicit", "weak.linter.mathlibStandardSet",
                        "weak.linter.style.header", "maxSynthPendingDepth"},
        "lean_lib": {"name", "globs"},
        "packagesDir": None,
    },
    "site": {
        "path": ROOT / "site" / "lakefile.toml",
        "top": {"name", "defaultTargets", "packagesDir", "enableArtifactCache", "leanOptions",
                "require", "lean_lib"},
        "leanOptions": {"pp.unicode.fun", "relaxedAutoImplicit", "autoImplicit",
                        "maxSynthPendingDepth"},
        "lean_lib": {"name"},
        "packagesDir": "../.lake/packages",
    },
}

REVIEW_HINT = (
    "A human-level review of the new lakefile.toml is required before it may be used (Tau "
    "Ceti's audit does not cover its Lake configuration). Read it in full and look in "
    "particular for: preferReleaseBuild, downloadCacheService, cache_service, "
    "enableArtifactCache, restoreAllArtifacts, moreLeanArgs, moreServerArgs, moreLinkArgs, "
    "plugins, dynlibs, precompileModules, extraDepTargets, new requirements, new lean_exe, "
    "script or target entries, a lakefile.lean, post-update hooks. Then record the new pin and "
    "blob in scripts/tauceti-reviewed.txt (supervisor only; CLAUDE.md, section 'Tau Ceti').")

# Environment variables through which Lake (this toolchain: Lake/Config/Env.lean,
# Lake/Config/InstallPath.lean) redirects packages, endpoints, caches or the toolchain, and
# through which `gh` would talk to another host.
ENV_FORBIDDEN = [
    "LAKE_PKG_URL_MAP",              # name -> git URL map applied when materializing packages
    "RESERVOIR_API_URL",             # Reservoir endpoint (scoped packages, build barrels)
    "RESERVOIR_API_BASE_URL",
    "LAKE_CONFIG",                   # system Lake configuration (cache services)
    "LAKE_CACHE_DIR",                # location of the artifact cache
    "LAKE_CACHE_SERVICE",            # remote artifact cache
    "LAKE_CACHE_ARTIFACT_ENDPOINT",
    "LAKE_CACHE_REVISION_ENDPOINT",
    "LAKE_CACHE_KEY",
    "LEAN_GITHASH",                  # makes Lake accept artifacts built by another Lean
    "LAKE_OVERRIDE_LEAN",            # toolchain substitution
    "LAKE_HOME",
    "LEAN",
    "LEAN_SYSROOT",
    "GH_HOST",                       # `gh` on another host
]
ENV_TRUE_FORBIDDEN = ["LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS"]
# Allowed only at their default values: they move the toolchains (and Lake's toolchain cache)
# and the system cache directory.
ENV_DEFAULT_ONLY = {"ELAN_HOME": ".elan", "XDG_CACHE_HOME": ".cache"}

# The same, as they would appear in CI configuration or in the scripts CI runs.
TEXT_FORBIDDEN = [
    (re.compile(r"package-overrides"), "a Lake package overrides file"),
    (re.compile(r"--packages\b"), "`lake --packages` (package overrides)"),
    (re.compile(r"--try-cache\b"), "`lake --try-cache`"),
    (re.compile(r"\blake\s+cache\b"), "Lake's own `lake cache` (downloads artifacts)"),
    (re.compile(r"\blake\s+exe\s+cache\b"),
     "unqualified `lake exe cache` (write `lake exe mathlib/cache`)"),
    (re.compile(r"\blake\s+update\b"), "`lake update`"),
    (re.compile(r"lake-cache-get"), "Tau Ceti's cache script"),
    (re.compile(r"packages/TauCeti"), "a path into the Tau Ceti checkout"),
] + [(re.compile(re.escape(v)), f"`{v}`") for v in ENV_FORBIDDEN + ENV_TRUE_FORBIDDEN]
SCANNED_SCRIPTS = ["site/build.sh", "site/check-deps.py", "site/check-math.js",
                   "site/check-links.py"]

errors = []
warnings = []


def fail(msg):
    errors.append(msg)


def load_toml(path):
    with open(path, "rb") as f:
        return tomllib.load(f)


def load_json(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def rel(path):
    return path.relative_to(ROOT)


def blob_sha(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def git(cwd, *args):
    cmd = ["git", "--no-optional-locks", "-c", "core.fsmonitor=false",
           "-c", "core.hooksPath=/dev/null", "-C", str(cwd), *args]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} in {cwd}: {r.stderr.strip()}")
    return r.stdout


def gh(path):
    r = subprocess.run(["gh", "api", "--hostname", "github.com", path],
                       capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"GitHub API {path}: {r.stderr.strip() or r.stdout.strip()}")
    return json.loads(r.stdout)


def read_reviewed():
    rec = {}
    for line in REVIEWED.read_text().splitlines():
        line = line.strip()
        if line and not line.startswith("#"):
            key, _, val = line.partition(" ")
            rec[key] = val.strip()
    return rec


def flatten(table, prefix=""):
    out = {}
    for k, v in table.items():
        if isinstance(v, dict):
            out.update(flatten(v, f"{prefix}{k}."))
        else:
            out[f"{prefix}{k}"] = v
    return out


# 1. Lake redirections ---------------------------------------------------------------------------

def scanned_lines(path):
    """The lines of a CI file or script, comments dropped, continuations joined, quotes removed."""
    comment = "//" if path.suffix == ".js" else "#"
    text = path.read_text(encoding="utf-8", errors="replace").replace("\\\n", " ")
    for n, line in enumerate(text.splitlines(), 1):
        if line.lstrip().startswith(comment):
            continue
        yield n, re.sub(r"\s+", " ", re.sub(r"[\"'`]", "", line))


def check_redirections():
    for ws in (ROOT, ROOT / "site"):
        f = ws / ".lake" / "package-overrides.json"
        if f.exists() or f.is_symlink():
            fail(f"{rel(f)} exists: Lake would replace manifest entries with it")
    tracked = git(ROOT, "ls-files", "--", ".lake", "site/.lake").strip()
    if tracked:
        fail("files under .lake or site/.lake are tracked by git:\n    "
             + tracked.replace("\n", "\n    "))
    for v in ENV_FORBIDDEN:
        val = os.environ.get(v)
        if val and not (v == "LAKE_PKG_URL_MAP" and val.strip() in ("{}", "")):
            fail(f"environment variable {v} is set ({val!r}); unset it")
    for v in ENV_TRUE_FORBIDDEN:
        val = os.environ.get(v, "").strip().lower()
        if val not in ("", "0", "false", "n", "no", "f", "off"):
            fail(f"environment variable {v} is set ({val!r}); unset it")
    for v, default in ENV_DEFAULT_ONLY.items():
        val = os.environ.get(v)
        if val and pathlib.Path(val).resolve() != (pathlib.Path.home() / default).resolve():
            fail(f"environment variable {v} is {val!r}, not the default ~/{default}; unset it")
    tc = os.environ.get("ELAN_TOOLCHAIN")
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if tc and tc != toolchain:
        fail(f"environment variable ELAN_TOOLCHAIN is {tc!r}, not {toolchain!r}")
    home_config = pathlib.Path.home() / ".lake" / "config.toml"
    if home_config.exists():
        fail(f"{home_config} exists (system Lake configuration, may define cache services)")
    files = sorted((ROOT / ".github" / "workflows").glob("*.y*ml"))
    files += sorted(p for p in (ROOT / ".github" / "actions").rglob("*") if p.is_file())
    files += [ROOT / s for s in SCANNED_SCRIPTS]
    for f in files:
        for n, line in scanned_lines(f):
            for pat, what in TEXT_FORBIDDEN:
                if pat.search(line):
                    fail(f"{rel(f)}:{n}: {what}: {line.strip()}")


# 2. Our Lake configuration ----------------------------------------------------------------------

def check_lakefile(which):
    spec = LAKEFILES[which]
    path = spec["path"]
    if (path.parent / "lakefile.lean").exists():
        fail(f"{rel(path.parent / 'lakefile.lean')} exists: Lake would use it instead of "
             f"{rel(path)}")
    conf = load_toml(path)
    for key in sorted(set(conf) - spec["top"]):
        fail(f"{rel(path)}: key '{key}' is not allow-listed in scripts/check-tauceti-pin.py")
    if conf.get("enableArtifactCache") is not False:
        fail(f"{rel(path)} must set `enableArtifactCache = false` (top level): otherwise Lake "
             "reads its machine-wide artifact cache for every package of this workspace")
    if conf.get("packagesDir") != spec["packagesDir"]:
        fail(f"{rel(path)}: packagesDir is {conf.get('packagesDir')!r}, expected "
             f"{spec['packagesDir']!r}")
    opts = conf.get("leanOptions", {})
    if not isinstance(opts, dict):
        fail(f"{rel(path)}: leanOptions must be a table")
        opts = {}
    for key in sorted(set(flatten(opts)) - spec["leanOptions"]):
        fail(f"{rel(path)}: leanOptions.{key} is not allow-listed in scripts/check-tauceti-pin.py")
    for lib in conf.get("lean_lib", []):
        for key in sorted(set(lib) - spec["lean_lib"]):
            fail(f"{rel(path)}: [[lean_lib]] key '{key}' is not allow-listed")
    reqs = conf.get("require", [])
    names = [r.get("name") for r in reqs]
    for name in sorted({n for n in names if names.count(n) > 1}):
        fail(f"{rel(path)}: duplicate [[require]] '{name}'")
    return conf, {r.get("name"): r for r in reqs}, names


def check_git_require(path, reqs, name, url, sha=True):
    r = reqs.get(name)
    if r is None:
        fail(f"{rel(path)}: no [[require]] '{name}'")
        return None
    if set(r) != {"name", "git", "rev"}:
        fail(f"{rel(path)}: [[require]] '{name}' must have exactly the keys name, git, rev "
             f"(has {sorted(r)})")
    if r.get("git") != url:
        fail(f"{rel(path)}: '{name}' must come from {url}, not {r.get('git')!r}")
    rev = r.get("rev")
    if sha and not (isinstance(rev, str) and SHA.fullmatch(rev)):
        fail(f"{rel(path)}: '{name}' must be pinned by a full commit SHA, not {rev!r}")
        return None
    return rev


def check_lakefiles():
    path = LAKEFILES["root"]["path"]
    _, reqs, names = check_lakefile("root")
    if sorted(names) != ["TauCeti", "mathlib"]:
        fail(f"{rel(path)}: requirements must be exactly mathlib and TauCeti (are {names})")
    tc_rev = check_git_require(path, reqs, "TauCeti", TAUCETI_URL)
    ml_rev = check_git_require(path, reqs, "mathlib", MATHLIB_URL)
    path = LAKEFILES["site"]["path"]
    _, reqs, names = check_lakefile("site")
    if names != ["MilnorAlgDep", "verso"]:
        fail(f"{rel(path)}: requirements must be MilnorAlgDep (first) and verso (are {names})")
    if reqs.get("MilnorAlgDep") not in (None, {"name": "MilnorAlgDep", "path": ".."}):
        fail(f"{rel(path)}: MilnorAlgDep must be required exactly as path '..'")
    check_git_require(path, reqs, "verso", VERSO_URL, sha=False)
    rec = read_reviewed()
    if tc_rev and rec.get("pin") != tc_rev:
        fail(f"scripts/tauceti-reviewed.txt records the reviewed pin {rec.get('pin')}, but "
             f"lakefile.toml pins {tc_rev}. " + REVIEW_HINT)
    return tc_rev, ml_rev, rec


# 3. Both manifests ------------------------------------------------------------------------------

def check_entry_shape(where, e):
    t = e.get("type")
    name = e.get("name")
    if t == "git":
        if set(e) != GIT_KEYS:
            fail(f"{where}: entry '{name}' has fields {sorted(e)}, expected {sorted(GIT_KEYS)}")
        if e.get("subDir") is not None:
            fail(f"{where}: '{name}' has subDir {e.get('subDir')!r}")
        if not (isinstance(e.get("rev"), str) and SHA.fullmatch(e["rev"])):
            fail(f"{where}: '{name}' rev {e.get('rev')!r} is not a full commit SHA")
        if not (isinstance(e.get("url"), str) and GITHUB_URL.fullmatch(e["url"])):
            fail(f"{where}: '{name}' url {e.get('url')!r} is not a github.com repository")
        if not isinstance(e.get("inputRev"), str):
            fail(f"{where}: '{name}' inputRev {e.get('inputRev')!r}")
    elif t == "path":
        if set(e) != PATH_KEYS:
            fail(f"{where}: entry '{name}' has fields {sorted(e)}, expected {sorted(PATH_KEYS)}")
    else:
        fail(f"{where}: entry '{name}' has type {t!r}")
    if e.get("manifestFile") != "lake-manifest.json":
        fail(f"{where}: '{name}' manifestFile is {e.get('manifestFile')!r}")
    if e.get("configFile") not in CONFIG_FILES:
        fail(f"{where}: '{name}' configFile is {e.get('configFile')!r}, not one of "
             f"{sorted(CONFIG_FILES)}")
    if e.get("scope") not in SCOPES:
        fail(f"{where}: '{name}' scope is {e.get('scope')!r}")
    if not isinstance(e.get("inherited"), bool):
        fail(f"{where}: '{name}' inherited is {e.get('inherited')!r}")


def load_manifest(path, name, packages_dir):
    where = rel(path)
    m = load_json(path)
    if set(m) != MANIFEST_KEYS:
        fail(f"{where}: top-level fields {sorted(m)}, expected {sorted(MANIFEST_KEYS)}")
    expected = {"version": MANIFEST_VERSION, "packagesDir": packages_dir, "name": name,
                "lakeDir": ".lake", "fixedToolchain": False}
    for k, v in expected.items():
        if m.get(k) != v:
            fail(f"{where}: {k} is {m.get(k)!r}, expected {v!r}")
    entries = {}
    for e in m.get("packages", []):
        check_entry_shape(where, e)
        if e.get("name") in entries:
            fail(f"{where}: duplicate entry '{e.get('name')}'")
        entries[e.get("name")] = e
    return entries


def without(entry, *keys):
    return {k: v for k, v in entry.items() if k not in keys}


def check_manifests(tc_rev, ml_rev):
    root_path = ROOT / "lake-manifest.json"
    site_path = ROOT / "site" / "lake-manifest.json"
    root = load_manifest(root_path, "MilnorAlgDep", ".lake/packages")
    site = load_manifest(site_path, "MilnorAlgDepSite", "../.lake/packages")
    pins = {"TauCeti": (TAUCETI_URL, tc_rev, "lakefile.toml"),
            "mathlib": (MATHLIB_URL, ml_rev, None)}
    for name, (url, rev, config) in pins.items():
        if rev is None:
            continue
        for path, entries, inherited in ((root_path, root, False), (site_path, site, True)):
            e = entries.get(name)
            if e is None:
                fail(f"{rel(path)}: no entry '{name}'")
                continue
            got = (e.get("type"), e.get("url"), e.get("rev"), e.get("inputRev"),
                   e.get("scope"), e.get("inherited"))
            want = ("git", url, rev, rev, "", inherited)
            if got != want:
                fail(f"{rel(path)}: '{name}' is (type, url, rev, inputRev, scope, inherited) = "
                     f"{got}, expected {want}")
            if config and e.get("configFile") != config:
                fail(f"{rel(path)}: '{name}' configFile is {e.get('configFile')!r}, expected "
                     f"{config!r}")
    for name, e in root.items():
        if e.get("type") != "git":
            fail(f"{rel(root_path)}: '{name}' must be a git entry")
    expected_site = set(root) | {"MilnorAlgDep"} | set(VERSO_PACKAGES)
    if set(site) != expected_site:
        fail(f"{rel(site_path)}: packages {sorted(set(site) - expected_site)} unexpected, "
             f"{sorted(expected_site - set(site))} missing")
    for name, e in site.items():
        if name == "MilnorAlgDep":
            want = {"type": "path", "scope": "", "name": "MilnorAlgDep",
                    "manifestFile": "lake-manifest.json", "inherited": False, "dir": "..",
                    "copy": False, "configFile": "lakefile.toml"}
            if e != want:
                fail(f"{rel(site_path)}: MilnorAlgDep entry is {e}, expected {want}")
        elif name in root:
            r = root[name]
            if without(e, "inherited", "scope", "inputRev") != without(r, "inherited", "scope",
                                                                        "inputRev"):
                fail(f"{rel(site_path)}: '{name}' differs from lake-manifest.json: {e} vs {r}")
            if e.get("inherited") is not True or e.get("scope") not in ("", r.get("scope")):
                fail(f"{rel(site_path)}: '{name}' must be inherited, with scope '' or "
                     f"{r.get('scope')!r}")
        elif name in VERSO_PACKAGES:
            if e.get("type") != "git" or e.get("url") != VERSO_PACKAGES[name]:
                fail(f"{rel(site_path)}: '{name}' must be git {VERSO_PACKAGES[name]}")
            if e.get("scope") != "" or e.get("inherited") != (name != "verso"):
                fail(f"{rel(site_path)}: '{name}' has scope {e.get('scope')!r}, inherited "
                     f"{e.get('inherited')!r}")
    return root


# 4. Tau Ceti at the pin (GitHub API) -----------------------------------------------------------

def check_upstream(tc_rev, ml_rev, root_pkgs, rec):
    ref = gh(f"repos/{REPO}/git/ref/heads/security-audit")
    obj = ref.get("object", {})
    audit = obj.get("sha", "")
    if ref.get("ref") != "refs/heads/security-audit" or obj.get("type") != "commit" \
            or not SHA.fullmatch(audit):
        raise RuntimeError(f"could not resolve refs/heads/security-audit to a commit: {ref}")
    status = gh(f"repos/{REPO}/compare/{tc_rev}...{audit}")["status"]
    if status not in ("identical", "ahead"):
        fail(f"TauCeti {tc_rev} is not at or behind security-audit ({audit}; compare status: "
             f"{status})")
    status = gh(f"repos/{REPO}/compare/{BOOTSTRAP}...{tc_rev}")["status"]
    if status not in ("identical", "ahead"):
        fail(f"TauCeti {tc_rev} is not the audit bootstrap {BOOTSTRAP} or a descendant of it "
             f"(compare status: {status}); earlier commits are not audited")
    tree = {e["path"]: e for e in gh(f"repos/{REPO}/git/trees/{tc_rev}")["tree"]}
    for bad in ("lakefile.lean", ".lake"):
        if bad in tree:
            fail(f"TauCeti {tc_rev} has '{bad}' at its root. " + REVIEW_HINT)
    lf = tree.get("lakefile.toml")
    if lf is None or lf["type"] != "blob" or lf["mode"] != "100644":
        fail(f"TauCeti {tc_rev}: lakefile.toml missing or not a regular file. " + REVIEW_HINT)
    elif lf["sha"] != rec.get("lakefile.toml"):
        fail(f"TauCeti {tc_rev}: lakefile.toml is blob {lf['sha']}, but the reviewed blob in "
             f"scripts/tauceti-reviewed.txt is {rec.get('lakefile.toml')}. " + REVIEW_HINT)

    def blob(path):
        e = tree.get(path)
        if e is None or e["type"] != "blob":
            raise RuntimeError(f"TauCeti {tc_rev} has no file {path}")
        return base64.b64decode(gh(f"repos/{REPO}/git/blobs/{e['sha']}")["content"])

    tc_pkgs = {p["name"]: p for p in json.loads(blob("lake-manifest.json"))["packages"]}
    for name, p in tc_pkgs.items():
        q = root_pkgs.get(name)
        ignore = ("inherited", "inputRev") if name == "mathlib" else ("inherited",)
        if q is None or without(q, *ignore) != without(p, *ignore) \
                or q.get("inherited") != p.get("inherited"):
            fail(f"Tau Ceti's manifest has '{name}' = {p}; lake-manifest.json has {q}")
    extra = sorted(set(root_pkgs) - set(tc_pkgs) - {"TauCeti"})
    if extra:
        fail(f"lake-manifest.json has packages that Tau Ceti's manifest does not: {extra}")
    tc_toolchain = blob("lean-toolchain").decode().strip()
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if toolchain != tc_toolchain:
        fail(f"lean-toolchain is {toolchain}, Tau Ceti at {tc_rev} uses {tc_toolchain}")
    site_toolchain = (ROOT / "site" / "lean-toolchain").read_text().strip()
    if site_toolchain != toolchain:
        fail(f"site/lean-toolchain is {site_toolchain}, lean-toolchain is {toolchain}")
    doc = gh(f"repos/{REPO}/contents/docs/security-audit.md?ref={tc_rev}")
    if BOOTSTRAP not in base64.b64decode(doc["content"]).decode():
        fail(f"Tau Ceti's docs/security-audit.md at {tc_rev} no longer names the bootstrap "
             f"{BOOTSTRAP}; review it and update BOOTSTRAP in this script")


# 5. The local checkout -------------------------------------------------------------------------

IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.']+)", re.M)


def tauceti_imports(path):
    return {m for m in IMPORT.findall(path.read_text(encoding="utf-8", errors="replace"))
            if m == "TauCeti" or m.startswith("TauCeti.")}


def check_checkout(tc_rev, rec):
    tc = ROOT / ".lake" / "packages" / "TauCeti"
    if not tc.exists():
        return
    head = git(tc, "rev-parse", "HEAD").strip()
    if head != tc_rev:
        fail(f".lake/packages/TauCeti is at {head}, not at the pin {tc_rev} (during a pin "
             "bump: run with --pre-update, then `lake update TauCeti`, then this check again)")
    modified = git(tc, "status", "--porcelain", "--untracked-files=no").strip()
    if modified:
        fail(".lake/packages/TauCeti has modified tracked files:\n    "
             + modified.replace("\n", "\n    "))
    if git(tc, "ls-files", "--", ".lake").strip():
        fail(".lake/packages/TauCeti tracks files under .lake")
    if (tc / "lakefile.lean").exists():
        fail(".lake/packages/TauCeti/lakefile.lean exists. " + REVIEW_HINT)
    local = blob_sha((tc / "lakefile.toml").read_bytes())
    if local != rec.get("lakefile.toml"):
        fail(f".lake/packages/TauCeti/lakefile.toml is blob {local}, not the reviewed "
             f"{rec.get('lakefile.toml')}. " + REVIEW_HINT)
    sources = [ROOT / "MilnorAlgDep.lean", *(ROOT / "MilnorAlgDep").rglob("*.lean"),
               *(p for p in (ROOT / "site").rglob("*.lean")
                 if ".lake" not in p.parts and "_out" not in p.parts)]
    todo = set().union(*(tauceti_imports(p) for p in sources if p.is_file()))
    closure = set()
    while todo:
        mod = todo.pop()
        closure.add(mod)
        src = tc.joinpath(*mod.split(".")).with_suffix(".lean")
        if src.is_file():
            todo |= tauceti_imports(src) - closure
    lib = tc / ".lake" / "build" / "lib" / "lean"
    built = {".".join(p.relative_to(lib).with_suffix("").parts) for p in lib.rglob("*.olean")}
    stray = sorted(built - closure)
    if stray:
        # Only a warning: branches sharing one `.lake/packages`, and CI caches from earlier
        # commits, legitimately leave modules that this tree no longer imports.
        warnings.append(
            f".lake/packages/TauCeti/.lake/build holds {len(stray)} compiled Tau Ceti module(s) "
            f"that nothing in this tree imports: {stray[:5]}. This is expected if another "
            "branch shares this .lake/packages; otherwise it may be an unpacked prebuilt Tau "
            "Ceti cache, which must never be used: tell the supervisor, who can delete "
            ".lake/packages/TauCeti/.lake (it is rebuilt from source).")


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--pre-update", action="store_true",
                        help="skip the local checkout (during a pin bump, before `lake update`)")
    args = parser.parse_args()
    tc_rev = ml_rev = None
    try:
        check_redirections()
        tc_rev, ml_rev, rec = check_lakefiles()
        root_pkgs = check_manifests(tc_rev, ml_rev)
        if tc_rev and ml_rev:
            check_upstream(tc_rev, ml_rev, root_pkgs, rec)
            if not args.pre_update:
                check_checkout(tc_rev, rec)
    except (RuntimeError, OSError, KeyError, ValueError, TypeError, AttributeError) as e:
        fail(f"could not complete the check: {e!r}")
    for w in warnings:
        print("check-tauceti-pin: warning: " + w, file=sys.stderr)
    if errors:
        print("check-tauceti-pin: FAILED", file=sys.stderr)
        for e in errors:
            print("  - " + e, file=sys.stderr)
        return 1
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    summary = (f"TauCeti {tc_rev}, at or behind security-audit, after the audit bootstrap; "
               f"reviewed lakefile.toml; Mathlib {ml_rev}; {toolchain}")
    if args.pre_update:
        print(f"check-tauceti-pin: pre-update OK ({summary}). The local checkout was NOT "
              "checked: run `lake update TauCeti`, then this check without --pre-update, "
              "before any other lake command.")
    else:
        print(f"check-tauceti-pin: OK ({summary})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
