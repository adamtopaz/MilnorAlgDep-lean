# MilnorAlgDep — agent guide

Lean 4 / Mathlib formalization of `blueprint/milnor-k-fields.tex` ("Steinberg-compatible
homomorphisms of multiplicative groups and the reconstruction of fields from Milnor K-theory").
Read `PLAN.md` first: it has the architecture, the work packages and their status.

GitHub: `adamtopaz/MilnorAlgDep-lean` (remote `origin`, default branch `main`).

## Dependencies

- Lean `leanprover/lean4:v4.37.0-rc1` (`lean-toolchain`).
- [Tau Ceti](https://github.com/TauCetiProject/TauCeti) (`TauCeti`), a library downstream of
  Mathlib, pinned by commit SHA; read the section "Tau Ceti" below before touching it.
- Mathlib, pinned in `lakefile.toml` by commit SHA to exactly the commit that Tau Ceti's own
  `lake-manifest.json` records at our Tau Ceti pin (same URL), so there is one Mathlib. The
  toolchain is also Tau Ceti's. Mathlib and Tau Ceti move together, and only the supervisor
  moves them.
- The site (`site/`) additionally uses Verso, at the tag matching the toolchain
  (`site/README.md`, "Updating dependencies").

## Working in a worktree

Work-package agents run in their own git worktree. First thing, from the worktree root:

```bash
git fetch origin && git checkout -b <your-branch> origin/main   # branch name given in your brief
/home/adam/projects/autoformalization/MilnorAlgDep/scripts/setup-worktree.sh
```

The script symlinks `.lake/packages` to the main checkout so Mathlib is never downloaded or
rebuilt. Never run `lake update`, `lake exe cache get`, or `lake clean`, and never edit
`lakefile.toml`, `lake-manifest.json` or `lean-toolchain` unless your brief says so.
If a build starts compiling Mathlib files, stop it immediately and report. (Compiling a few
Tau Ceti modules is expected the first time a file importing them is built: no cache has them.)

## Building

- `lake build MilnorAlgDep.Foo.Bar` builds one module and its imports. Use this while iterating.
- `lake build` builds every file under `MilnorAlgDep/` (the library uses a glob). Run it before
  every push.
- Run at most one `lake` command at a time; the machine is shared with other agents.
- Do not edit `MilnorAlgDep.lean` (the root import file); the supervisor regenerates it.
- Prefer narrow imports (`import Mathlib.RingTheory.Kaehler.Basic`, ...) over `import Mathlib`
  once a file is stable. `import Mathlib` is fine while exploring.
- Mathlib source is in `.lake/packages/mathlib/Mathlib/`; grep it before proving a standard
  fact from scratch. `#loogle` and `#leansearch` work (network is available).

## Rules

1. **No cheating.** No `axiom`, no `native_decide`, no `sorry` hidden behind `opaque`/`unsafe`,
   no weakening a statement to make it provable, no changing a hypothesis so the conclusion
   becomes vacuous. `sorry` is allowed only as an explicit, documented placeholder, and each one
   must be listed in the PR description.
2. **Frozen statements.** The statements of the main theorems and the definitions they mention
   (listed in `PLAN.md` under "Frozen interface") may not be changed without the supervisor's
   approval. If you think one is wrong or awkward, say so in your report with a concrete
   proposal. Internal lemmas are yours to restate, split or reorganize.
3. **The blueprint is an unrefereed draft.** Its proofs are a guide, not a script: any correct
   proof is fine, and a different route is welcome when it is easier in Lean. If a blueprint
   statement looks false, or a proof step has a gap you cannot close, stop and report it
   precisely (what fails, a counterexample if you have one, what would repair it). Do not paper
   over it.
4. **Stay in scope.** Touch only the files your brief assigns. If you need a lemma that belongs
   to another package, put it in your own file under a `-- TODO(move)` comment and mention it
   in the report.
5. **Commit often**, push to your branch, and open a PR against `main` when the brief's
   acceptance criteria are met (or when you are stopping with partial progress: say so in the
   PR title with `[WIP]`). PR description: what was done, what was changed relative to the
   blueprint and why, and the list of remaining `sorry`s. Do not merge PRs yourself.
6. **Report faithfully.** Your final message is read by the supervisor only. State what
   compiles, what does not, and what is still `sorry`. Give the PR URL.

## Tau Ceti

Tau Ceti is developed largely by AI agents. Its branch `security-audit` is a cursor marking the
prefix of its `main` that has passed their security inspection (`docs/security-audit.md` in the
Tau Ceti repository). The rules, from the project owner, are not negotiable:

- **Only commits at or behind `security-audit` may ever be used.**
- Tau Ceti is pinned by full commit SHA in `lakefile.toml` (`rev = "<sha>"`), never by branch or
  tag, and `lake-manifest.json` must record the same SHA. `scripts/check-tauceti-pin.sh` checks
  this, the ancestry against `security-audit`, and that Mathlib and the toolchain are the ones
  Tau Ceti pins; CI runs it before any `lake` command.
- **Only the supervisor bumps the pin** (and runs `scripts/check-tauceti-pin.sh` before any
  `lake` command after doing so). Work-package agents never change it.
- **Never run anything from the Tau Ceti checkout** (`.lake/packages/TauCeti`): not its
  `scripts/` (in particular not `scripts/lake-cache-get.sh`), not its `lake exe` targets, not
  its test or lint drivers, and no `lake` command with that directory as working directory.
- **Never download Tau Ceti's prebuilt olean cache**: the audit covers sources, not artifacts.
  The Tau Ceti modules we import are compiled from source by `lake build`. (Mathlib's cache,
  `lake exe cache get`, is fine.)
- Reading its sources is fine. Tau Ceti's own agent instructions (`.claude/CLAUDE.md` in its
  checkout) are for agents working on Tau Ceti and do not apply here.

`MilnorAlgDep/Milnor/Comparison/TauCeti.lean` identifies Tau Ceti's Milnor K-ring with ours.

## File header (Lean module system)

Mathlib is built with the Lean module system and warns about every non-module file that
imports it. All files in this project are modules and start like this:

```lean
module

public import Mathlib.RingTheory.Kaehler.Basic
public import MilnorAlgDep.Foundations.VGroup

/-!
# Title
...
-/

@[expose] public section

namespace MilnorAlgDep
```

`public import` + `@[expose] public section` makes everything visible downstream exactly as in
a non-module file; do not use `private` imports or non-exposed sections unless you know why.
A module can only import modules, so there are no exceptions. Warnings are not acceptable in
merged files (unused variables, deprecations, linter warnings, `sorry` excepted where the brief
allows it).

The Mathlib standard linter set includes `linter.style.numericProjections`: write `x.property`
and `x.val` (or `↑x`) for a subtype, not `x.2` and `x.1`.

In this Mathlib `Polynomial` is an `abbrev` for `AddMonoidAlgebra R ℕ`: `Polynomial.ext` is
deprecated, `coeff` is not opened by `open Polynomial`, the sum lemma is `finsetSum_coeff`.

## Style

- Namespace `MilnorAlgDep`. Mathlib naming conventions and style (100-column lines,
  `fun x ↦ _`, `theorem foo_bar`, structure fields in `camelCase`).
- Every file starts with a module docstring saying which part of the blueprint it formalizes;
  every definition and every theorem corresponding to a numbered blueprint statement gets a
  docstring that names it (for example "Blueprint Lemma 4.5 (Trichotomy)"). The Verso
  companion text links to these.
- Keep proofs readable: name intermediate facts, avoid 200-line tactic blocks, split lemmas.
- No `set_option maxHeartbeats` above 400000 without a comment explaining why.
- Commit messages end with: `Co-Authored-By: Claude <noreply@anthropic.com>`
- PR descriptions end with: `🤖 Generated with [Claude Code](https://claude.com/claude-code)`
