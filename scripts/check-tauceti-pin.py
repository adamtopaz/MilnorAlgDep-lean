#!/usr/bin/env python3
"""Check the Tau Ceti dependency against the security rule (CLAUDE.md, section "Tau Ceti").

Run it before any `lake` command after a change to the dependencies; CI runs it first in every
job. It needs `gh` (authenticated, or `GH_TOKEN` set) for the GitHub API, and never runs
anything from the Tau Ceti checkout: it only reads files there and asks git for `HEAD`, the
tracked files and the modified files.

Checks (each failure is reported; the exit status is 1 if there is any):

1. Lake redirections. Lake replaces manifest entries by those of
   `<workspace>/.lake/package-overrides.json` and of `lake --packages <file>`, rewrites package
   URLs from `LAKE_PKG_URL_MAP`, takes Reservoir and cache endpoints and a system configuration
   from the environment, and reads its machine-wide artifact cache by default. So: no overrides
   file in the root or the site workspace, nothing tracked under `.lake` or `site/.lake`, none
   of these environment variables set, no `~/.lake/config.toml`, none of the corresponding
   flags or variables in the workflow files and `site/build.sh`, and `enableArtifactCache =
   false` in `lakefile.toml`.
2. Our pins. `lakefile.toml` requires `TauCeti` and `mathlib` exactly once each, by git URL
   (the official repositories) and full commit SHA; `lake-manifest.json` and
   `site/lake-manifest.json` record the same URLs and SHAs (Tau Ceti not through Reservoir); the
   site does not require either itself.
3. Tau Ceti at the pin (GitHub API). The pin is at or behind `security-audit`, and is the audit
   bootstrap commit or a descendant of it (named in their `docs/security-audit.md`). At the
   pin there is no `lakefile.lean` and no `.lake`, and `lakefile.toml` is the blob recorded in
   `scripts/tauceti-reviewed.txt` (Tau Ceti's audit does not cover its Lake configuration).
   Every package of Tau Ceti's manifest is in ours with the same URL and revision, ours has no
   other package except Tau Ceti, and the toolchain is Tau Ceti's.
4. The local checkout `.lake/packages/TauCeti`, if present: `HEAD` is the pin, no tracked file
   is modified, `lakefile.toml` is the reviewed blob, and there is no `lakefile.lean`. A warning
   (not a failure) lists compiled Tau Ceti modules that nothing in this tree imports: they are
   expected when branches share `.lake/packages`, but could also be an unpacked prebuilt cache.

Usage: python3 -I scripts/check-tauceti-pin.py
"""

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
# Tau Ceti's audit bootstrap: "earlier intermediate commits are grandfathered, not individually
# audited" (their docs/security-audit.md).
BOOTSTRAP = "8eecb48e9b51da99ca119f190a64ca43c100795b"
REVIEWED = ROOT / "scripts" / "tauceti-reviewed.txt"
SHA = re.compile(r"[0-9a-f]{40}")

REVIEW_HINT = (
    "A human-level review of the new lakefile.toml is required before it may be used (Tau "
    "Ceti's audit does not cover its Lake configuration). Read it in full and look in "
    "particular for: preferReleaseBuild, downloadCacheService, cache_service, "
    "enableArtifactCache, restoreAllArtifacts, moreLeanArgs, moreServerArgs, moreLinkArgs, "
    "plugins, dynlibs, precompileModules, extraDepTargets, new requirements, new lean_exe, "
    "script or target entries, a lakefile.lean, post-update hooks. Then record the new pin and "
    "blob in scripts/tauceti-reviewed.txt (supervisor only; CLAUDE.md, section 'Tau Ceti').")

# Environment variables through which Lake (this toolchain: Lake/Config/Env.lean,
# Lake/Config/InstallPath.lean) redirects packages, endpoints, caches or the toolchain.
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
]
ENV_TRUE_FORBIDDEN = ["LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS"]

# The same, as they would appear in CI configuration or in our build scripts.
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


def blob_sha(data):
    return hashlib.sha1(b"blob %d\0" % len(data) + data).hexdigest()


def git(cwd, *args):
    cmd = ["git", "-c", "core.fsmonitor=false", "-c", "core.hooksPath=/dev/null",
           "-C", str(cwd), *args]
    r = subprocess.run(cmd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)} in {cwd}: {r.stderr.strip()}")
    return r.stdout


def gh(path):
    r = subprocess.run(["gh", "api", path], capture_output=True, text=True)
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


# 1. Lake redirections ---------------------------------------------------------------------------

def check_redirections():
    for ws in (ROOT, ROOT / "site"):
        f = ws / ".lake" / "package-overrides.json"
        if f.exists() or f.is_symlink():
            fail(f"{f.relative_to(ROOT)} exists: Lake would replace manifest entries with it")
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
        if val not in ("", "0", "false", "n", "no", "off"):
            fail(f"environment variable {v} is set ({val!r}); unset it")
    tc = os.environ.get("ELAN_TOOLCHAIN")
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if tc and tc != toolchain:
        fail(f"environment variable ELAN_TOOLCHAIN is {tc!r}, not {toolchain!r}")
    home_config = pathlib.Path.home() / ".lake" / "config.toml"
    if home_config.exists():
        fail(f"{home_config} exists (system Lake configuration, may define cache services)")
    files = sorted((ROOT / ".github" / "workflows").glob("*.y*ml")) + [ROOT / "site" / "build.sh"]
    for f in files:
        for n, line in enumerate(f.read_text().splitlines(), 1):
            if line.lstrip().startswith("#"):  # a comment, in YAML and in shell
                continue
            for pat, what in TEXT_FORBIDDEN:
                if pat.search(line):
                    fail(f"{f.relative_to(ROOT)}:{n}: {what}: {line.strip()}")
    if load_toml(ROOT / "lakefile.toml").get("enableArtifactCache") is not False:
        fail("lakefile.toml must set `enableArtifactCache = false` (top level): otherwise Lake "
             "reads its machine-wide artifact cache for Tau Ceti modules")


# 2. Our pins ------------------------------------------------------------------------------------

def requires(path):
    reqs = {}
    for r in load_toml(path).get("require", []):
        name = r.get("name")
        if name in reqs:
            fail(f"{path.relative_to(ROOT)}: duplicate [[require]] '{name}'")
        reqs[name] = r
    return reqs


def check_require(reqs, name, url):
    r = reqs.get(name)
    if r is None:
        fail(f"lakefile.toml: no [[require]] '{name}'")
        return None
    if set(r) != {"name", "git", "rev"}:
        fail(f"lakefile.toml: [[require]] '{name}' must have exactly the keys name, git, rev "
             f"(has {sorted(r)})")
    if r.get("git") != url:
        fail(f"lakefile.toml: '{name}' must come from {url}, not {r.get('git')!r}")
    rev = r.get("rev")
    if not (isinstance(rev, str) and SHA.fullmatch(rev)):
        fail(f"lakefile.toml: '{name}' must be pinned by a full commit SHA, not {rev!r}")
        return None
    return rev


def check_manifest_entry(manifest_path, pkgs, name, url, rev):
    p = pkgs.get(name)
    where = manifest_path.relative_to(ROOT)
    if p is None:
        fail(f"{where}: no entry '{name}'")
        return
    if p.get("type") != "git" or p.get("url") != url or p.get("rev") != rev:
        fail(f"{where}: '{name}' is {p.get('type')} {p.get('url')} {p.get('rev')}, "
             f"lakefile.toml pins git {url} {rev}")
    if p.get("subDir") is not None:
        fail(f"{where}: '{name}' has subDir {p.get('subDir')!r}")


def check_our_pins():
    reqs = requires(ROOT / "lakefile.toml")
    tc_rev = check_require(reqs, "TauCeti", TAUCETI_URL)
    ml_rev = check_require(reqs, "mathlib", MATHLIB_URL)
    site_reqs = requires(ROOT / "site" / "lakefile.toml")
    for name in ("TauCeti", "mathlib"):
        if name in site_reqs:
            fail(f"site/lakefile.toml must not require '{name}' (it is inherited from the root)")
    root_pkgs = {}
    for mpath in (ROOT / "lake-manifest.json", ROOT / "site" / "lake-manifest.json"):
        pkgs = {}
        for p in load_json(mpath)["packages"]:
            if p["name"] in pkgs:
                fail(f"{mpath.relative_to(ROOT)}: duplicate entry '{p['name']}'")
            pkgs[p["name"]] = p
        if tc_rev:
            check_manifest_entry(mpath, pkgs, "TauCeti", TAUCETI_URL, tc_rev)
            tc = pkgs.get("TauCeti", {})
            if tc.get("scope", "") != "":
                fail(f"{mpath.relative_to(ROOT)}: 'TauCeti' must not come through Reservoir "
                     f"(scope {tc.get('scope')!r})")
        if ml_rev:
            check_manifest_entry(mpath, pkgs, "mathlib", MATHLIB_URL, ml_rev)
        if mpath.parent == ROOT:
            root_pkgs = pkgs
    rec = read_reviewed()
    if tc_rev and rec.get("pin") != tc_rev:
        fail(f"scripts/tauceti-reviewed.txt records the reviewed pin {rec.get('pin')}, but "
             f"lakefile.toml pins {tc_rev}. " + REVIEW_HINT)
    return tc_rev, ml_rev, root_pkgs, rec


# 3. Tau Ceti at the pin (GitHub API) -----------------------------------------------------------

def check_upstream(tc_rev, ml_rev, root_pkgs, rec):
    status = gh(f"repos/{REPO}/compare/{tc_rev}...security-audit")["status"]
    if status not in ("identical", "ahead"):
        fail(f"TauCeti {tc_rev} is not at or behind security-audit (compare status: {status})")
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
        if q is None or (q.get("url"), q.get("rev")) != (p.get("url"), p.get("rev")):
            got = None if q is None else f"{q.get('url')} {q.get('rev')}"
            fail(f"Tau Ceti's manifest has '{name}' at {p.get('url')} {p.get('rev')}; "
                 f"lake-manifest.json has {got}")
    extra = sorted(set(root_pkgs) - set(tc_pkgs) - {"TauCeti"})
    if extra:
        fail(f"lake-manifest.json has packages that Tau Ceti's manifest does not: {extra}")
    tc_toolchain = blob("lean-toolchain").decode().strip()
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if toolchain != tc_toolchain:
        fail(f"lean-toolchain is {toolchain}, Tau Ceti at {tc_rev} uses {tc_toolchain}")
    doc = gh(f"repos/{REPO}/contents/docs/security-audit.md?ref={tc_rev}")
    if BOOTSTRAP not in base64.b64decode(doc["content"]).decode():
        fail(f"Tau Ceti's docs/security-audit.md at {tc_rev} no longer names the bootstrap "
             f"{BOOTSTRAP}; review it and update BOOTSTRAP in this script")


# 4. The local checkout -------------------------------------------------------------------------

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
        fail(f".lake/packages/TauCeti is at {head}, not at the pin {tc_rev}")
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
    todo = set().union(*(tauceti_imports(p) for p in sources))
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
    try:
        check_redirections()
        tc_rev, ml_rev, root_pkgs, rec = check_our_pins()
        if tc_rev and ml_rev:
            check_upstream(tc_rev, ml_rev, root_pkgs, rec)
            check_checkout(tc_rev, rec)
    except (RuntimeError, OSError, KeyError, ValueError) as e:
        fail(f"could not complete the check: {e}")
    for w in warnings:
        print("check-tauceti-pin: warning: " + w, file=sys.stderr)
    if errors:
        print("check-tauceti-pin: FAILED", file=sys.stderr)
        for e in errors:
            print("  - " + e, file=sys.stderr)
        return 1
    print(f"check-tauceti-pin: OK (TauCeti {tc_rev}, at or behind security-audit, after the "
          f"audit bootstrap; reviewed lakefile.toml; Mathlib {ml_rev}; "
          f"{(ROOT / 'lean-toolchain').read_text().strip()})")
    return 0


if __name__ == "__main__":
    sys.exit(main())
