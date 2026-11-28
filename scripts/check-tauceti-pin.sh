#!/usr/bin/env bash
# Checks the Tau Ceti pin against the security rule (CLAUDE.md, section "Tau Ceti"):
#
# 1. `lakefile.toml` pins Tau Ceti by a full commit SHA, and `lake-manifest.json` records the
#    same SHA;
# 2. that commit is the head of, or an ancestor of, Tau Ceti's `security-audit` branch (GitHub
#    compare API);
# 3. Mathlib and the toolchain are exactly the ones Tau Ceti pins at that commit.
#
# Run it before any `lake` command after changing the pins; CI runs it first in every job.
# Needs `gh` (authenticated, or `GH_TOKEN` set) and `python3`. Reads only GitHub metadata and
# two small files of the Tau Ceti repository; it never runs anything from Tau Ceti.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

repo=TauCetiProject/TauCeti

read -r tc_lakefile ml_lakefile < <(python3 -I -c '
import tomllib
reqs = {r["name"]: r for r in tomllib.load(open("lakefile.toml", "rb"))["require"]}
print(reqs["TauCeti"]["rev"], reqs["mathlib"]["rev"])')

read -r tc_manifest ml_manifest < <(python3 -I -c '
import json
pkgs = {p["name"]: p for p in json.load(open("lake-manifest.json"))["packages"]}
print(pkgs["TauCeti"]["rev"], pkgs["mathlib"]["rev"])')

fail() { echo "check-tauceti-pin: $*" >&2; exit 1; }

[[ "$tc_lakefile" =~ ^[0-9a-f]{40}$ ]] ||
  fail "lakefile.toml must pin TauCeti by a full commit SHA, not '$tc_lakefile'"
[ "$tc_manifest" = "$tc_lakefile" ] ||
  fail "lake-manifest.json records TauCeti at $tc_manifest, lakefile.toml pins $tc_lakefile"

status=$(gh api "repos/$repo/compare/$tc_lakefile...security-audit" --jq .status)
case "$status" in
  identical | ahead) ;;
  *) fail "TauCeti $tc_lakefile is not at or behind security-audit (compare status: $status)" ;;
esac

tc_mathlib=$(gh api "repos/$repo/contents/lake-manifest.json?ref=$tc_lakefile" --jq .content |
  base64 -d | python3 -I -c '
import json, sys
pkgs = {p["name"]: p for p in json.load(sys.stdin)["packages"]}
print(pkgs["mathlib"]["rev"])')
tc_toolchain=$(gh api "repos/$repo/contents/lean-toolchain?ref=$tc_lakefile" --jq .content |
  base64 -d | tr -d '[:space:]')

[ "$ml_lakefile" = "$tc_mathlib" ] ||
  fail "lakefile.toml pins Mathlib at $ml_lakefile, Tau Ceti at $tc_lakefile pins $tc_mathlib"
[ "$ml_manifest" = "$tc_mathlib" ] ||
  fail "lake-manifest.json records Mathlib at $ml_manifest, Tau Ceti pins $tc_mathlib"
[ "$(tr -d '[:space:]' < lean-toolchain)" = "$tc_toolchain" ] ||
  fail "lean-toolchain is $(cat lean-toolchain), Tau Ceti at $tc_lakefile uses $tc_toolchain"

echo "check-tauceti-pin: OK (TauCeti $tc_lakefile, $status relative to security-audit;" \
  "Mathlib $ml_lakefile; $tc_toolchain)"
