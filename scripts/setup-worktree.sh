#!/usr/bin/env bash
# Run once from the root of a fresh git worktree of this repo.
# Shares the (read-only) dependency checkout + Mathlib build cache of the main checkout,
# so that no worktree ever downloads or rebuilds Mathlib.
set -euo pipefail
MAIN=/home/adam/projects/autoformalization/MilnorAlgDep
here=$(git rev-parse --show-toplevel)
if [ "$here" = "$MAIN" ]; then echo "already in main checkout"; exit 0; fi

# The shared checkout must already be at the revisions this branch pins; otherwise the first
# `lake` command here would move the main checkout's packages (and rebuild Mathlib).
for pkg in mathlib TauCeti; do
  want=$(python3 -I -c '
import json, sys
pkgs = {p["name"]: p for p in json.load(open(sys.argv[1]))["packages"]}
print(pkgs[sys.argv[2]]["rev"])' "$here/lake-manifest.json" "$pkg")
  dir="$MAIN/.lake/packages/$pkg"
  have=$(git -C "$dir" rev-parse HEAD 2>/dev/null || echo "missing")
  if [ "$have" != "$want" ]; then
    echo "setup-worktree: the main checkout has not been switched to the pinned dependencies;" >&2
    echo "  tell the supervisor ($dir is at $have, this branch pins $want)." >&2
    exit 1
  fi
done

mkdir -p "$here/.lake"
if [ ! -e "$here/.lake/packages" ]; then
  ln -s "$MAIN/.lake/packages" "$here/.lake/packages"
fi
echo "worktree ready: $here"
