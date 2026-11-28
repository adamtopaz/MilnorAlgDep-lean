#!/usr/bin/env python3
"""Check the Tau Ceti dependency against the security rule (CLAUDE.md, section "Tau Ceti").

Run it before any `lake` command after a change to the dependencies; CI runs it in every job
after the caches are restored, and again after the build. It needs `gh` (authenticated, or
`GH_TOKEN` set) for the GitHub API, and never runs anything from the Tau Ceti checkout: it
reads files there and asks git for `HEAD`, its tree, the tracked files and the modified files.

Checks (each failure is reported; the exit status is 1 if there is any):

1. Lake redirections. Lake replaces manifest entries by those of
   `<workspace>/.lake/package-overrides.json` and of `lake --packages <file>`, rewrites package
   URLs from `LAKE_PKG_URL_MAP`, takes Reservoir and cache endpoints and a system configuration
   from the environment, and reads its machine-wide artifact cache by default (falling back to
   the workspace root's `enableArtifactCache`). So: no overrides file in the root or the site
   workspace, nothing tracked under `.lake` or `site/.lake`, none of these environment variables
   set (nor `LEAN_PATH`, `LEAN_SRC_PATH`), no `~/.lake/config.toml`, and none of the
   corresponding flags or variables in the CI files and the scripts CI runs. The text scan is a
   tripwire for accidents, not a security boundary: changes to workflows and scripts are
   reviewed by diff.
2. Symlinks and hard links. No symlink is tracked by git, no `.lean` file or symlink under
   `MilnorAlgDep/` or `site/` resolves to a path outside the repository or inside a `.lake`
   directory (the library glob would build it), and no `.lean` file there has another hard
   link.
3. Our Lake configuration. No `lakefile.lean` in the root or `site/` (Lake would prefer it).
   Both `lakefile.toml` files have exactly the expected contents (below, compared with types:
   `0` is not `false`); only the pins (the `rev` of Tau Ceti and Mathlib, Verso's tag = the
   toolchain version) vary. Any change to a lakefile needs a matching edit here. No string in
   either contains `«` or `»` (Lake decodes them in names, which could point a library at a
   file inside a dependency).
4. Both manifests, field by field. Top-level fields as expected (`packagesDir` is
   `.lake/packages` at the root and `../.lake/packages` in the site). Every entry has exactly
   the fields of its type; git entries have `subDir = null`, `manifestFile =
   "lake-manifest.json"`, `configFile` one of `lakefile.lean`/`lakefile.toml` (Lake loads a
   dependency's configuration from the path recorded there), an official Reservoir scope or
   none, a full commit SHA, and a github.com URL. Tau Ceti and Mathlib are at the lakefile pins
   (Tau Ceti not through Reservoir). The only path entry is the site's `MilnorAlgDep = ".."`.
   The site's other packages are the root's (same entry up to `inherited`, `scope`,
   `inputRev`) and the allow-listed Verso packages. No `«`/`»` anywhere.
5. Tau Ceti at the pin (GitHub API). The pin is at or behind `security-audit` (resolved to a
   commit SHA first), and is the audit bootstrap or a descendant of it (named in their
   `docs/security-audit.md`). At the pin there is no `lakefile.lean` and no `.lake`, and
   `lakefile.toml` is the blob recorded in `scripts/tauceti-reviewed.txt` with the pin (Tau
   Ceti's audit does not cover its Lake configuration). Every entry of Tau Ceti's manifest is
   in ours as a whole entry (Mathlib's `inputRev` is our pin), ours has nothing else besides
   Tau Ceti, and the toolchain is Tau Ceti's.
6. The local checkout `.lake/packages/TauCeti`, if present (skipped with `--pre-update`):
   `HEAD` is the pin and its tree is the one GitHub reports; no tracked file is modified,
   marked assume-unchanged or skip-worktree, or under `.lake`, and no untracked or ignored file
   outside `.lake`; `lakefile.toml` is the reviewed blob; no `lakefile.lean`. Its build
   directory holds no trace of a cache: no `.ltar` file (a module archive, which Lake only
   writes when packing for or restoring from a cache), no `.trace` with `synthetic: true` (Lake
   writes those when it restores a module from its artifact cache, `BuildMetadata.ofFetch`),
   and no `.trace` without the `inputs` and `log` fields that `lake build` always writes
   (Mathlib-style cache tools unpack stripped traces). An unreadable or truncated trace (a
   build killed mid-write) is a warning, a failure with `--ci`. Compiled Tau Ceti modules that
   nothing in this tree imports are a failure with `--ci` (CI deletes this directory after
   restoring its cache and before saving it, so it only holds what the job compiled) and a
   warning otherwise (branches sharing one `.lake/packages` legitimately leave them).

Usage: python3 -I scripts/check-tauceti-pin.py [--pre-update] [--ci]

`--pre-update` is for a pin bump (CLAUDE.md): after the hand edits, the local checkout is
still at the old pin. It runs everything except check 6; then `lake update TauCeti`, and the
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

# The exact contents of our two lakefiles, apart from `require` (checked separately, because
# the pins vary). Any change fails until it is reviewed and made here too.
ROOT_LAKEFILE = {
    "name": "MilnorAlgDep",
    "version": "0.1.0",
    "keywords": ["math"],
    "defaultTargets": ["MilnorAlgDep"],
    "enableArtifactCache": False,
    "leanOptions": {
        "pp": {"unicode": {"fun": True}},
        "relaxedAutoImplicit": False,
        "weak": {"linter": {"mathlibStandardSet": True, "style": {"header": False}}},
        "maxSynthPendingDepth": 3,
    },
    "lean_lib": [{"name": "MilnorAlgDep", "globs": ["MilnorAlgDep.*"]}],
}
SITE_LAKEFILE = {
    "name": "MilnorAlgDepSite",
    "defaultTargets": ["MilnorAlgDepSite"],
    "packagesDir": "../.lake/packages",
    "enableArtifactCache": False,
    "leanOptions": {
        "pp": {"unicode": {"fun": True}},
        "relaxedAutoImplicit": False,
        "autoImplicit": False,
        "maxSynthPendingDepth": 3,
    },
    "lean_lib": [{"name": "MilnorAlgDepSite"}],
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
# Lake/Config/InstallPath.lean) redirects packages, endpoints, caches, search paths or the
# toolchain, and through which `gh` would talk to another host.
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
    "LEAN_PATH",                     # extra search paths for .olean files
    "LEAN_SRC_PATH",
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
# The one allowed mention of the Tau Ceti checkout in CI: deleting its build directory after the
# `.lake` cache is restored and before it is saved, so that CI always compiles the Tau Ceti
# modules from source. (A negative `path` pattern in actions/cache does not exclude anything
# below a matched directory: actions/cache#1356.)
CACHE_EXCLUSION = "run: rm -rf .lake/packages/TauCeti/.lake"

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
    cmd = ["git", "--no-replace-objects", "--no-optional-locks", "-c", "core.fsmonitor=false",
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


def strings(value):
    """Every string (keys included) in a TOML or JSON value."""
    if isinstance(value, str):
        yield value
    elif isinstance(value, dict):
        for k, v in value.items():
            yield k
            yield from strings(v)
    elif isinstance(value, list):
        for v in value:
            yield from strings(v)


def same(a, b):
    """Equality that also compares types: `0` is not `False`, `3` is not `3.0`."""
    if type(a) is not type(b):
        return False
    if isinstance(a, dict):
        return a.keys() == b.keys() and all(same(a[k], b[k]) for k in a)
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(same(x, y) for x, y in zip(a, b))
    return a == b


def check_no_guillemets(where, value):
    bad = sorted({s for s in strings(value) if "«" in s or "»" in s})
    if bad:
        fail(f"{where}: strings with « or » (Lake decodes them in names): {bad}")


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
            if line.strip() == CACHE_EXCLUSION:
                continue
            for pat, what in TEXT_FORBIDDEN:
                if pat.search(line):
                    fail(f"{rel(f)}:{n}: {what}: {line.strip()}")


# 2. Symlinks -----------------------------------------------------------------------------------

def check_symlinks():
    for line in git(ROOT, "ls-files", "-s").splitlines():
        mode, _, rest = line.partition(" ")
        if mode == "120000":
            fail(f"symlink tracked by git: {rest.split(chr(9), 1)[-1]}")

    def suspicious(path):
        real = path.resolve()
        try:
            inside = real.relative_to(ROOT)
        except ValueError:
            return f"resolves outside the repository, to {real}"
        if ".lake" in inside.parts:
            return f"resolves into a .lake directory, to {inside}"
        return None

    paths = [ROOT / "MilnorAlgDep.lean"]
    for top in (ROOT / "MilnorAlgDep", ROOT / "site"):
        for dirpath, dirnames, filenames in os.walk(top, followlinks=False):
            d = pathlib.Path(dirpath)
            if d == ROOT / "site":
                dirnames[:] = [n for n in dirnames if n not in (".lake", "_out")]
            paths += [d / n for n in dirnames + filenames]
    for p in paths:
        if p.is_symlink() or p.suffix == ".lean":
            why = suspicious(p)
            if why:
                fail(f"{rel(p)} {why}; the library glob would build it")
        if p.suffix == ".lean" and not p.is_symlink() and p.exists() \
                and os.lstat(p).st_nlink > 1:
            fail(f"{rel(p)} has {os.lstat(p).st_nlink} hard links: its contents may be shared "
                 "with a file elsewhere (for example inside .lake)")


# 3. Our Lake configuration ----------------------------------------------------------------------

def check_exact(path, conf, expected):
    for key in sorted(set(conf) | set(expected)):
        if not same(conf.get(key), expected.get(key)):
            fail(f"{rel(path)}: {key} is {conf.get(key)!r}, expected exactly "
                 f"{expected.get(key)!r} (a change must also be made, after review, in "
                 "scripts/check-tauceti-pin.py)")


def check_lakefiles():
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    revs = {}
    for path, expected in ((ROOT / "lakefile.toml", ROOT_LAKEFILE),
                           (ROOT / "site" / "lakefile.toml", SITE_LAKEFILE)):
        if (path.parent / "lakefile.lean").exists():
            fail(f"{rel(path.parent / 'lakefile.lean')} exists: Lake would use it instead of "
                 f"{rel(path)}")
        conf = load_toml(path)
        check_no_guillemets(rel(path), conf)
        reqs = conf.pop("require", [])
        check_exact(path, conf, expected)
        if path.parent == ROOT:
            shape = [("mathlib", MATHLIB_URL), ("TauCeti", TAUCETI_URL)]
            for (name, url), r in zip(shape, reqs):
                if r.get("name") == name and r.get("git") == url and set(r) == {"name", "git",
                                                                                 "rev"}:
                    revs[name] = r.get("rev")
            want = [{"name": n, "git": u, "rev": revs.get(n, "<full commit SHA>")}
                    for n, u in shape]
            if not same(reqs, want) or not all(isinstance(v, str) and SHA.fullmatch(v)
                                       for v in revs.values()):
                fail(f"{rel(path)}: requirements are {reqs}, expected exactly mathlib then "
                     f"TauCeti, by git URL and full commit SHA: {want}")
        else:
            verso_tag = toolchain.rpartition(":")[2]
            want = [{"name": "MilnorAlgDep", "path": ".."},
                    {"name": "verso", "git": VERSO_URL, "rev": verso_tag}]
            if not same(reqs, want):
                fail(f"{rel(path)}: requirements are {reqs}, expected exactly {want}")
    tc_rev = revs.get("TauCeti") if SHA.fullmatch(revs.get("TauCeti") or "") else None
    ml_rev = revs.get("mathlib") if SHA.fullmatch(revs.get("mathlib") or "") else None
    rec = read_reviewed()
    if tc_rev and rec.get("pin") != tc_rev:
        fail(f"scripts/tauceti-reviewed.txt records the reviewed pin {rec.get('pin')}, but "
             f"lakefile.toml pins {tc_rev}. " + REVIEW_HINT)
    return tc_rev, ml_rev, rec


# 4. Both manifests ------------------------------------------------------------------------------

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
    check_no_guillemets(where, m)
    if set(m) != MANIFEST_KEYS:
        fail(f"{where}: top-level fields {sorted(m)}, expected {sorted(MANIFEST_KEYS)}")
    expected = {"version": MANIFEST_VERSION, "packagesDir": packages_dir, "name": name,
                "lakeDir": ".lake", "fixedToolchain": False}
    for k, v in expected.items():
        if not same(m.get(k), v):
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
            if not same(got, want):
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
            if not same(e, want):
                fail(f"{rel(site_path)}: MilnorAlgDep entry is {e}, expected {want}")
        elif name in root:
            r = root[name]
            if not same(without(e, "inherited", "scope", "inputRev"),
                        without(r, "inherited", "scope", "inputRev")):
                fail(f"{rel(site_path)}: '{name}' differs from lake-manifest.json: {e} vs {r}")
            if e.get("inherited") is not True or e.get("scope") not in ("", r.get("scope")):
                fail(f"{rel(site_path)}: '{name}' must be inherited, with scope '' or "
                     f"{r.get('scope')!r}")
        elif name in VERSO_PACKAGES:
            if e.get("type") != "git" or e.get("url") != VERSO_PACKAGES[name]:
                fail(f"{rel(site_path)}: '{name}' must be git {VERSO_PACKAGES[name]}")
            if e.get("scope") != "" or not same(e.get("inherited"), name != "verso"):
                fail(f"{rel(site_path)}: '{name}' has scope {e.get('scope')!r}, inherited "
                     f"{e.get('inherited')!r}")
    return root


# 5. Tau Ceti at the pin (GitHub API) -----------------------------------------------------------

def check_upstream(tc_rev, ml_rev, root_pkgs, rec):
    """Returns the SHA of the tree of the pinned commit."""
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
    tree_info = gh(f"repos/{REPO}/git/trees/{tc_rev}")
    tree = {e["path"]: e for e in tree_info["tree"]}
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

    tc_manifest = json.loads(blob("lake-manifest.json"))
    check_no_guillemets(f"Tau Ceti's lake-manifest.json at {tc_rev}", tc_manifest)
    tc_pkgs = {p["name"]: p for p in tc_manifest["packages"]}
    for name, p in tc_pkgs.items():
        q = root_pkgs.get(name)
        ignore = ("inherited", "inputRev") if name == "mathlib" else ("inherited",)
        if q is None or not same(without(q, *ignore), without(p, *ignore)) \
                or not same(q.get("inherited"), p.get("inherited")):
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
    commit = gh(f"repos/{REPO}/git/commits/{tc_rev}")
    if commit.get("sha") != tc_rev:
        raise RuntimeError(f"GitHub returned commit {commit.get('sha')} for {tc_rev}")
    return commit["tree"]["sha"]


# 6. The local checkout -------------------------------------------------------------------------

IMPORT = re.compile(r"^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?([\w.']+)", re.M)


def tauceti_imports(path):
    return {m for m in IMPORT.findall(path.read_text(encoding="utf-8", errors="replace"))
            if m == "TauCeti" or m.startswith("TauCeti.")}


def check_checkout(tc_rev, tree_sha, rec, ci):
    tc = ROOT / ".lake" / "packages" / "TauCeti"
    if not tc.exists():
        return
    head = git(tc, "rev-parse", "HEAD").strip()
    if head != tc_rev:
        fail(f".lake/packages/TauCeti is at {head}, not at the pin {tc_rev} (during a pin "
             "bump: run with --pre-update, then `lake update TauCeti`, then this check again)")
    local_tree = git(tc, "rev-parse", "HEAD^{tree}").strip()
    if local_tree != tree_sha:
        fail(f".lake/packages/TauCeti: the tree of HEAD is {local_tree}, GitHub reports "
             f"{tree_sha} for the pin")
    changed = git(tc, "status", "--porcelain", "--untracked-files=all", "--ignored", "--",
                  ".", ":(exclude).lake").strip()
    if changed:
        fail(".lake/packages/TauCeti has modified, untracked or ignored files outside .lake:\n"
             "    " + changed.replace("\n", "\n    "))
    flagged = [line for line in git(tc, "ls-files", "-v").splitlines() if not line.startswith("H ")]
    if flagged:
        fail(f".lake/packages/TauCeti has {len(flagged)} index entries that are not plain "
             f"tracked files (assume-unchanged, skip-worktree, ...), e.g. {flagged[:3]}")
    if git(tc, "ls-files", "--", ".lake").strip():
        fail(".lake/packages/TauCeti tracks files under .lake")
    if (tc / "lakefile.lean").exists():
        fail(".lake/packages/TauCeti/lakefile.lean exists. " + REVIEW_HINT)
    local = blob_sha((tc / "lakefile.toml").read_bytes())
    if local != rec.get("lakefile.toml"):
        fail(f".lake/packages/TauCeti/lakefile.toml is blob {local}, not the reviewed "
             f"{rec.get('lakefile.toml')}. " + REVIEW_HINT)

    build = tc / ".lake"
    ltars = sorted(str(p.relative_to(build)) for p in build.rglob("*.ltar"))
    if ltars:
        fail(f".lake/packages/TauCeti/.lake holds {len(ltars)} .ltar module archive(s), e.g. "
             f"{ltars[:3]}: Lake only writes them when packing for or restoring from a cache. "
             "Tau Ceti's prebuilt cache must never be used; tell the supervisor.")
    stripped, synthetic, broken = [], [], []
    for p in sorted(build.rglob("*.trace")):
        name = str(p.relative_to(build))
        try:
            trace = json.loads(p.read_text())
        except (OSError, ValueError):
            broken.append(name)
            continue
        if not (isinstance(trace, dict) and "inputs" in trace and "log" in trace):
            stripped.append(name)
        elif trace.get("synthetic") is not False:
            synthetic.append(name)
    if stripped:
        fail(f".lake/packages/TauCeti/.lake holds {len(stripped)} trace file(s) without the "
             f"`inputs` and `log` that `lake build` writes, e.g. {stripped[:3]}: they come "
             "from an unpacked cache. Tau Ceti's prebuilt cache must never be used; tell the "
             "supervisor.")
    if synthetic:
        fail(f".lake/packages/TauCeti/.lake holds {len(synthetic)} trace file(s) that are not "
             f"`synthetic: false`, e.g. {synthetic[:3]}: Lake writes `synthetic: true` when it "
             "restores a module from its artifact cache instead of compiling it. Tau Ceti's "
             "build products must never come from a cache; tell the supervisor.")
    if broken:
        msg = (f".lake/packages/TauCeti/.lake holds {len(broken)} unreadable or truncated "
               f"trace file(s), e.g. {broken[:3]} (a build killed mid-write?): delete "
               ".lake/packages/TauCeti/.lake and rebuild.")
        if ci:
            fail(msg)
        else:
            warnings.append(msg)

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
    lib = build / "build" / "lib" / "lean"
    built = {".".join(p.relative_to(lib).with_suffix("").parts) for p in lib.rglob("*.olean")}
    stray = sorted(built - closure)
    if stray and ci:
        fail(f".lake/packages/TauCeti/.lake/build holds {len(stray)} compiled Tau Ceti "
             f"module(s) that nothing in this tree imports: {stray[:5]}. CI deletes this "
             "directory after restoring the cache, so they did not come from this build.")
    elif stray:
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
    parser.add_argument("--ci", action="store_true",
                        help="stray compiled Tau Ceti modules are a failure (unshared .lake)")
    args = parser.parse_args()
    tc_rev = ml_rev = None
    try:
        check_redirections()
        check_symlinks()
        tc_rev, ml_rev, rec = check_lakefiles()
        root_pkgs = check_manifests(tc_rev, ml_rev)
        if tc_rev and ml_rev:
            tree_sha = check_upstream(tc_rev, ml_rev, root_pkgs, rec)
            if not args.pre_update:
                check_checkout(tc_rev, tree_sha, rec, args.ci)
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
