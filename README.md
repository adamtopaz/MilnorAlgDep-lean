# MilnorAlgDep

A Lean 4 / Mathlib formalization of

> *Steinberg-compatible homomorphisms of multiplicative groups and the reconstruction of
> fields from Milnor K-theory* (working draft, `blueprint/milnor-k-fields.tex`).

Status: **complete**. The library `MilnorAlgDep/` contains no `sorry`, and the main theorems
depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## What is proved

Theorem A: a homomorphism `ψ : Kˣ → (Lˣ/lˣ) ⊗ ℚ` which is injective modulo constants, sends `x`
and `1 - x` to algebraically dependent classes, and has two algebraically independent values, is
a rational multiple of the map induced by a field embedding of `K` into the perfect closure of
`L`. Consequently homomorphisms of rational Milnor K-rings that are injective in degree one come
from field embeddings (Theorems B, C, D). Two independent elements suffice in every
characteristic; an earlier version of the blueprint asked for three in positive characteristic,
and proved Proposition 6.1 with the lemmas that are now in its Appendix A.

All statements are in the namespace `MilnorAlgDep`:

| Blueprint | Lean | File |
|-----------|------|------|
| Theorem A, `L` perfect | `theoremA_perfect` | `MilnorAlgDep/TheoremA.lean` |
| Theorem A, any `L` | `theoremA` | `MilnorAlgDep/TheoremA.lean` |
| Theorem A, uniqueness (Lemma 6.13) | `theoremA_perfect_unique`, `theoremA_unique` | `MilnorAlgDep/TheoremA.lean` |
| Converse of Theorem A | `theoremA_converse`, `theoremA_converse_perfectClosure` | `MilnorAlgDep/Converse.lean` |
| Hypotheses of Theorem A are satisfiable | `theoremA_perfect_hypotheses`, `theoremA_perfect_hypotheses_ratFunc` (`ℚ(X₀, X₁)`), `theoremA_hypotheses`, `theoremA_hypotheses_ratFunc_charP` (`𝔽_p(X₀, X₁)`) | `MilnorAlgDep/Converse.lean` |
| Theorem B (relative) | `theoremB`, `theoremB_unique` | `MilnorAlgDep/Milnor/TheoremB.lean` |
| Theorem C (absolute) | `theoremC`, `theoremC_unique` | `MilnorAlgDep/Milnor/TheoremC.lean` |
| Theorem D (isomorphisms) | `theoremD` | `MilnorAlgDep/Milnor/TheoremD.lean` |
| `ℚ ⊗ K^M_*(L) ≅ 𝒦_*(L)`, and `𝒦_*(L\|l)` as a quotient of `𝒦_*(L)` | `MilnorK.ratEquiv`, `MilnorKQ.relQuotEquiv` | `MilnorAlgDep/Milnor/Comparison/` |
| Lemma 5.1 (the lattice `W_A` and `dlog_A`) | `W`, `dlogA`, `dlogA_ne_zero_iff`, `span_dlogA_eq_omega`, `exists_trBasis_dlogA` | `MilnorAlgDep/CharP/DLogA.lean`, `CharP/StepATwo.lean` |
| Lemma 5.2 (leading terms) | `symbolV`, `ite_symbolV_add`, `hgtV_lt_of_add_eq`, `hgtV_eq_of_add_eq` | `MilnorAlgDep/CharP/StepATwo.lean` |
| Proposition 6.1, Lemmas 6.2-6.4 (Step A) | `CharPHyp.n_eq_zero`, `CharPHyp.n_lt_n_mul`, `CharPHyp.n_mul_eq`, `CharPHyp.not_vAlgIndep_of_pos` | `MilnorAlgDep/CharP/StepATwo.lean` |
| Appendix A, Lemmas A.1-A.5 (formalized; these declarations are not used for Theorems A-D) | `not_linearIndependent_modelD_of_not_algebraicIndependent`, `IsNormalized.trichotomy_lt` (and siblings), `quadrangle`, `CharPHyp.c_eq_ν`, `CharPHyp.c_add_c` | `MilnorAlgDep/CharP/Models.lean`, `Trichotomy.lean`, `Quadrangle.lean`, `StepA.lean` |

The encodings (the group `V l L`, algebraic independence `VAlgIndep`, the rational Milnor ring
`MilnorKQ`, perfect closures) are explained in the module docstrings of these files and in the
companion text. The rational Milnor rings are defined by generators and relations; the last row
of the table relates them to the blueprint's definitions.

The blueprint is an unrefereed draft. The formalization found no error in it; the places where
the formal proofs differ from the blueprint's (mostly simplifications) are listed in the
Formalization chapter of the companion text. Remark A.6 of the blueprint (the original proof of
Proposition 6.1, with three elements) is not formalized; Lemma 3.1 is replaced by a criterion
with differentials.

## Building

The toolchain is pinned in `lean-toolchain`. With [elan](https://github.com/leanprover/elan)
installed:

```bash
python3 -I scripts/check-tauceti-pin.py   # check the Tau Ceti pin (needs `gh`)
lake exe mathlib/cache get                 # download the Mathlib build cache
lake build                                 # builds every file under MilnorAlgDep/
```

The project depends on [Tau Ceti](https://github.com/TauCetiProject/TauCeti), and through it on
Mathlib. Tau Ceti is pinned by commit SHA to a commit at or behind its `security-audit` branch
(the part of its history that has passed its security inspection), with its `lakefile.toml`
reviewed by hand; Mathlib and the toolchain are the ones Tau Ceti pins. Nothing from the Tau
Ceti checkout is run and no Tau Ceti build cache is used: `lake build` compiles the Tau Ceti
modules we import from source. `scripts/check-tauceti-pin.py` checks all this; see the section
"Tau Ceti" in `CLAUDE.md`.

## Checking the axioms

Compile a scratch file such as

```lean
import MilnorAlgDep

#print axioms MilnorAlgDep.theoremA
#print axioms MilnorAlgDep.theoremA_perfect
#print axioms MilnorAlgDep.theoremA_perfect_unique
#print axioms MilnorAlgDep.theoremA_unique
#print axioms MilnorAlgDep.theoremB
#print axioms MilnorAlgDep.theoremC
#print axioms MilnorAlgDep.theoremD
```

with `lake env lean -DmaxSynthPendingDepth=3 Scratch.lean`. Each line should report
`[propext, Classical.choice, Quot.sound]`.

## More

- Companion text (Verso): https://adamtopaz.github.io/MilnorAlgDep-lean/, an exposition of the
  blueprint in which each numbered statement is followed by its Lean counterpart. Source in
  `site/`; build with `site/build.sh` (see `site/README.md`).
- `PLAN.md`: architecture, work packages, and the log of decisions and deviations from the
  blueprint.
- `CLAUDE.md`: conventions for the agents that did the formalization.
