# Formalization plan

Source: `blueprint/milnor-k-fields.tex`. Section and lemma numbers below refer to it.
Goal: Theorems A, B, C, D in Lean 4 with Mathlib, no `sorry`, no extra axioms, plus a Verso
companion text published on GitHub Pages.

This file is the shared source of truth. The supervisor keeps the status table current.

## Architecture

### Strategy

1. **Theorem A is proved separately in characteristic 0 and characteristic p.** The blueprint
   is written uniformly (`Γ = 0` or `ℤ`, `L_A = L` in characteristic 0), but in Lean the
   uniform treatment would force `p = 1` case splits through the whole theory of levels.
   So: Sections 3–5 and Step A (6.2) are formalized for `p` prime only, and the characteristic
   0 proof uses `Ω[L⁄l]` directly. The final `theoremA` is a case split on `ringChar L`.
2. **Step B is abstract.** Lemmas 6.6–6.8 and Proposition 6.9 only use: a field `K₀`, a field
   `F`, an `F`-vector space `Ω`, and a homomorphism `Δ : K₀ˣ → Ω` with three properties. This is
   proved once (`StepB/Abstract.lean`) and used by both characteristics.
3. **Milnor K-theory is defined rationally and relatively in one go.** `𝒦(L|l)` is the
   quotient of the tensor algebra over `ℚ` of `V_{L|l}` by the Steinberg relations
   `[a] ⊗ [1 - a]`; the absolute ring `𝒦(L)` is the same construction with `L^× ⊗ ℚ`.
   (This is canonically isomorphic to the blueprint's `ℚ ⊗ K^M_*(L)` modulo the ideal generated
   by `l^×`; proving that comparison is a stretch goal, not on the critical path.)
4. **Theorems B, C, D are proved from the statement of Theorem A**, in parallel with its proof.

### Module map

```
MilnorAlgDep/
  Heights/              number fields with height (see Heights/README.md)
  Foundations/          setting l ⊆ L, the group V_{L|l}, classes [a], (V1)-(V3),
                        points Q_a, algebraic (in)dependence in V            (Section 2.1-2.3)
  Standard/             (S1)-(S3), Lemma 2.2 (eigenvalue lemma), Lemma 3.1   (Sections 2.4, 3)
  StepB/Abstract.lean   abstract Step B: Lemmas 6.6-6.8, Prop 6.9
  Char0/                Theorem A when char L = 0
  CharP/
    Levels.lean         Lemma 3.2, levels, normalized triples, Lemma 3.5
    Models.lean         Section 4: models, Lemmas 4.2-4.3; Lemma A.1 (lax)
    LevelV.lean         levels and heights in V (Section 5), CharPHyp (Section 6.1)
    DLogA.lean          Section 5: the lattice W_A and dlog_A (Lemma 5.1)
    StepATwo.lean       Section 5: leading terms (Lemma 5.2);
                        Section 6.2: Lemmas 6.2-6.4, Prop 6.1
    AdaptedModel.lean   Section 6.3: K₀, Δ, Lemma 6.5
    StepA.lean          Section 6.2: n(s) and its elementary properties;
                        Lemmas A.4, A.5 (gauge, cocycle): not used by Theorem A
    Trichotomy.lean, Quadrangle.lean
                        Lemmas A.2, A.3: formalized, not used by Theorem A
    StepCFields.lean    Section 6.6: eigenvalue lemma in a model, eq (Epower), norm argument
    StepC.lean          Section 6.6: eq (roots), Lemmas 6.10, 6.11, Prop 6.12
    Main.lean           end of proof (6.7)
  Reduction.lean        reduction to perfect fields (6.1)
  Uniqueness.lean       Lemma 6.13
  TheoremA.lean         statement and final assembly of Theorem A
  Converse.lean         converse of Theorem A, non-vacuity of its hypotheses
  Milnor/
    Defs.lean           𝒦(L|l), 𝒦(L), grading, degree one, functoriality, r^deg
    Tame.lean           Lemma 7.1 (tame symbol), extension of valuations
    Symbols.lean        Lemma 7.2
    TheoremB.lean, TheoremC.lean, TheoremD.lean
docs site (Verso)       see WP-V
```

### Frozen interface

Once WP0 is merged, the following may only change with the supervisor's approval:

- the definitions in `Foundations/` that the main theorems mention
  (`V`, the class map `[·]`, algebraic independence in `V`);
- the definition of the rational Milnor ring and its grading in `Milnor/Defs.lean`;
- the statements `theoremA`, `theoremA_perfect`, `theoremB`, `theoremC`, `theoremD`.

### Design notes

- Internal theory is developed for `(l L : Type*) [Field l] [Field L] [Algebra l L]`, so that
  Mathlib's `AlgebraicIndependent l`, `IsSeparable l`, `IntermediateField l L`, `Ω[L⁄l]` apply
  directly. The top-level theorems take `l : Subfield L` and `k : Subfield K`.
- "Relatively algebraically closed" is spelled out in top-level statements
  (`∀ x : L, IsAlgebraic l x → x ∈ l`).
- `V_{L|l}` is an additive `ℚ`-vector space. The homomorphism `ψ` is `Additive Kˣ →+ V`
  (or an equivalent bundling chosen in WP0 and then used everywhere).
- Perfect closures: `theoremA_perfect` assumes `L` perfect and produces `τ : K →+* L`.
  `theoremA` is for arbitrary `L` and produces `τ` into a perfect closure of `L`.
- Characteristic p code uses `(p : ℕ) [Fact p.Prime] [CharP L p]` and `Γ = ℤ`.

### Number fields: Milnor rings with a height

For number fields `K` and `L`, an isomorphism of their multiplicative groups modulo all
roots of unity that scales the normalized absolute logarithmic height by a given positive
factor determines unique bijections of the finite and infinite places and one unique common
sign. The logarithmic coordinates scale by that factor times the sign
(`Heights.places_of_height`).

For root-of-unity subgroups `H ≤ Kˣ` and `H' ≤ Lˣ`, a graded isomorphism of the integral
Milnor rings modulo those subgroups whose degree-one map preserves that height comes from a
unique field isomorphism carrying `H` onto `H'` and a unique grading sign
(`Heights.numberField_reconstruction`).

The height supplies arithmetic information on degree one where rational coefficients
can erase higher-degree information. Already over `ℚ`, every rational Milnor grade
`n ≥ 2` vanishes. [`MilnorKQ.grade_rat_eq_bot`][tate-rational-heights]

Over `ℚ(i)`, `Heights.gaussian_exchange` exchanges the primes generated by `2 + i` and
`2 - i`. Write `G` for the field units modulo all roots of unity.
The exchange preserves the height on `G`. A graded ℚ-algebra automorphism of the
rational Milnor ring modulo all roots of unity agrees with it on the classes of field units.
No graded integral automorphism modulo all roots of unity induces the exchange on `G`.
Rational degree-two vanishing is formalized for `ℚ` and for `ℚ(i)`
(`Heights.gaussian_square_zero`). The general number-field vanishing remains unformalized.

[tate-rational-heights]: MilnorAlgDep/Kronecker/Tate.lean

[Module guide and proof map](MilnorAlgDep/Heights/README.md)

## The Kronecker programme (blueprint Section 9)

Theorem D does not cover fields of transcendence degree one over `ℚ` (Kronecker dimension two).
Blueprint Section 9 (new, independent of Theorems A-D) is the integral reconstruction theorem
for function fields of curves; its exposition is also Chapter 9 of the companion site.

**Proved, no `sorry`, standard axioms only.** Let `k`, `k'` be fields of characteristic `0` with
`k` algebraic over `ℚ`, and `F`, `F'` function fields of one variable over them. Every
isomorphism of graded rings `K^M_*(F) → K^M_*(F')` of integral Milnor rings is `τ_*` or
`(-1)^deg ∘ τ_*` for a unique field isomorphism `τ : F → F'`:
`MilnorK.exists_eq_mapEquiv_functionField'`, `MilnorK.nonempty_ringEquiv_functionField_iff'`
(`Kronecker/Integral/FunctionField/Main.lean`); uniqueness and exclusion of the mixed case:
`MilnorK.eq_of_eq_mapEquiv_or`, `MilnorK.mapEquiv_ne_trans_negDeg` (`Kronecker/Integral/Main.lean`;
packaged as `MilnorK.existsUnique_eq_mapEquiv_functionField` when `k`, `k'` are algebraically closed
in `F`, `F'`).
Abstract form over curve data: `Kronecker.exists_ringEquiv_of_isAlgebraic`,
`Kronecker.exists_ringEquiv_of_map_mem_iff`, `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`,
`MilnorK.exists_eq_mapEquiv_of_map_mem_iff` (`Kronecker/Integral/Theorem.lean`, `Main.lean`);
rational function fields: `MilnorK.exists_eq_mapEquiv_ratFunc` (`Kronecker/Integral/Main.lean`).
Function field theory comes from Tau Ceti.

**Proved, not in the blueprint.**

- *Arbitrary constant fields, no twist* (`notes/integral.md`, Section 5): the theorem above holds
  for arbitrary constant fields `k`, `k'` of characteristic `0`
  (`MilnorK.exists_eq_mapEquiv_functionField_of_charZero`, `existsUnique_…`, `isGraded_iff_…`,
  `MilnorK.nonempty_ringEquiv_functionField_iff_of_charZero`), and in every characteristic when
  neither `k` nor `k'` is algebraic over the prime field
  (`MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic`, `existsUnique_…`)
  (`Kronecker/Integral/FunctionField/General.lean`); fields finitely generated and not algebraic
  over `ℚ`: `MilnorK.exists_eq_mapEquiv_of_essFiniteType`
  (`Kronecker/Integral/FinitelyGenerated.lean`). When `k` and `k'` are not algebraic over `ℚ`
  the proof removes the twist of `MilnorK.integralTheoremD_sharp` with two discrete valuations
  (`MilnorK.eq_id_of_valuationSubring_ne`, `MilnorK.exists_eq_mapEquiv_of_valuationSubring_ne`,
  `Milnor/Integral/NoTwist.lean`).
- *Constants preserved* (`Kronecker/Integral/FunctionField/MapConstants.lean`):
  `MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff`, `existsUnique_…`.
- *Relative integral Milnor rings* (`Milnor/Integral/Relative/`, `notes/integral.md`, Section 4):
  `MilnorKRel H = K^M_*(L) / ⟨{h} : h ∈ H⟩`, `MilnorKRel.integralTheoremB` (modulo constants,
  characteristic `0`), `MilnorKRel.integralTheoremD` (modulo roots of unity, any characteristic).
- *Rational coefficients, every genus* (`Kronecker/Rational/CurveTheorem.lean`): for function
  fields of one variable over characteristic-zero constants algebraic over `ℚ`, every graded
  `ℚ`-algebra isomorphism of their absolute rational Milnor rings is `r^deg ∘ τ_*` for a unique
  field isomorphism `τ` and nonzero rational scale `r`
  (`MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`). The genus-zero theorem
  `MilnorKQ.exists_eq_degScale_comp_map_ratFunc` permits any characteristic-zero target base.
  [Proof and Lean declarations](notes/rational-curves.md)

**Other results outside the Section 9 integral proof.** `Kronecker/NoGo.lean` (Step B forces a
derivation: differentials cannot see the arithmetic direction), `Kronecker/Tate.lean`
(`ℚ ⊗ K₂(ℚ) = 0`), `Kronecker/Lang/` (torsion points on curves in `𝔾_m²`),
`Kronecker/Rigidity.lean`, `Kronecker/Kaplansky.lean` (inputs to rational reconstruction),
`Milnor/Integral/` (integral form of Theorem D, its sharp form, and the twisted
automorphisms `MilnorK.exists_twisted_ringEquiv`).

**Open in the arithmetic curve programme.** Homomorphisms that are not isomorphisms, fields
not finitely generated over their constants, and characteristic `p` when a constant field
is algebraic over `𝔽_p`. The integral theorem already covers characteristic `p` when
both constant fields are transcendental over `𝔽_p`.

[Integral reconstruction modulo any torsion subgroup](notes/integral.md#6-integral-reconstruction-of-curves-modulo-torsion) is formalized as `MilnorKRel.existsUnique_eq_mapEquiv_functionField_of_torsion` in `Kronecker/Integral/Relative/Main.lean`.
The naive statement with all constants divided out is false over an algebraically closed
constant field because for `K = ℚ̄(t)` the classes `e_a = [t − a]` form a degree-one basis,
the Steinberg relation for `(t − a)/(b − a)` gives `e_a e_b = 0` for `a ≠ b`, and squares
vanish over `ℚ`, so multiplying one `e_a` by `2` gives a graded automorphism that no field
automorphism induces, even after a common degree scaling.

The working notes `notes/kronecker.tex` are on the branch `kronecker`.

**Follow-ups.**

- `Kronecker/Places.lean`: the general statement that `u` vanishes on all principal units
  `1 + 𝔪` of the valuation ring of a tame pair, in every transcendence degree (proved on `1 + S`,
  `TamePair.u_one_add_of_mem_S`, and on `1 + 𝔪` when no two elements are algebraically
  independent, `TamePair.u_one_add_of_valuation_lt_one`).
- A concrete `TamePair` example (non-vacuity of the hypotheses), for instance from a discrete
  valuation of `k(t)`.
- A `ℚ_p` instance (`p` odd) for the hypotheses of `MilnorK.exists_twisted_ringEquiv`.
- Homomorphisms of Milnor rings that are not isomorphisms.

```
MilnorAlgDep/
  Milnor/Comparison/      K^M_*, ℚ ⊗ K^M_*, relative ring; TauCeti.lean (Tau Ceti's K^M_*)
  Milnor/Integral/        integral form of Theorem D, sharp form, twisted automorphisms
  Kronecker/
    TameValues.lean       tame pairs, rational values (Lemma 9.10)
    Places.lean           the places theorem (Theorem 9.12)
    Additivity.lean       additivity from zeros, poles and the fibre over one (Lemma 9.22)
    Integral/             the integral theorem (Section 9.2-9.8); README.md
      FunctionField/      curve data for function fields, Lemma R (Section 9.9); README.md
    Rational/             rational reconstruction for curves of every genus
    NoGo.lean             no-go for differentials (motivation of Section 9)
    Tate.lean, Lang/, Rigidity.lean, Kaplansky.lean    outside the Section 9 integral proof
```

## Work packages

Lemma numbers in this table are those of the blueprint before its revision of 2026-11-28
(old Lemmas 4.5, 4.6, 5.1, 6.2, 6.3 are now A.1-A.5, old Lemma 6.4 is Lemma 5.1).

Status: `todo`, `active`, `review`, `done`.

| WP | Content | Depends on | Status |
|----|---------|------------|--------|
| WP0 | Foundations + frozen statements (with `sorry`) | — | done |
| WP-B | Abstract Step B | — | done |
| WP-S | Standard facts: S1–S3, Lemma 2.2, Lemma 3.1 | — | done |
| WP-V1 | Verso site infrastructure + GitHub Pages | — | done |
| WP-R | Eigenvalue lemma (Lemma 2.2), `Standard/Eigenvalue.lean` | — | done |
| WP-K0 | Existence of valuations, `Milnor/ValuationExt.lean` | — | done |
| WP-K1 | `Milnor/Defs`: grading, degree one, functoriality | WP0 | done |
| WP-K2 | Tame symbol, Lemma 7.2 | WP-K1 | done |
| WP-K3 | Theorems B, C, D from Theorem A | WP-K2 | done |
| WP-U | Uniqueness, Lemma 6.13 | WP0 | done |
| WP-A0 | Theorem A in characteristic 0 | WP0, WP-B, WP-S | done |
| WP-P1 | Section 3 proofs: `Standard/SepCrit`, `CharP/Frobenius`, `CharP/Model`, `CharP/Levels`, `CharP/Normalized` (interface for Sections 3-5 merged) | WP0, WP-S | done |
| WP-P2 | Section 4 proofs: `CharP/Models` (Lemma 4.3, heights, lines, lax, propagation) | WP-P1 interface | done |
| WP-P3 | `CharP/Trichotomy`, `CharP/Quadrangle` (Lemmas 4.6, 5.1) | WP-P1 interface | done |
| WP-P4 | Section 6 skeleton; Step A (`LevelV`, `StepA`: gauge, cocycle, Prop 6.1); Lemma 6.4; `Main.lean` from the skeleton | WP-P1..P3 | done |
| WP-P5 | Lemma 6.5 in `CharP/AdaptedModel` (6 `sorry`) | WP-P4 | done |
| WP-P6a | `CharP/StepCFields` (eigenvalue lemma in a model, `eq:Epower`, norm argument; 5 `sorry`) | WP-P4 | done |
| WP-P6b | `CharP/StepC` (`eq:roots`, Lemmas 6.10, 6.11, Prop 6.12; 15 `sorry`) | WP-P4 | done |
| WP-P7 | Reduction to perfect fields, assembly of Theorem A | — | done |
| WP-V2 | Verso companion text (a: char 0 + K-theory, b: Sections 3-5 done; c: Section 6 in char p) | all | done |
| WP-Z | Final pass: cleanup and strengthening (Z1), independent statement audit (Z2) | all | done |

### Stub files and wiring (supervisor)

`TheoremA.lean` is frozen and only forwards to:

- `Reduction.lean`: `theoremA_perfect_aux` (from the two cases below), `theoremA_aux` (WP-P7);
- `Uniqueness.lean`: `theoremA_perfect_unique_aux` (WP-U);
- `Char0/Main.lean`: `theoremA_perfect_of_charZero` (WP-A0);
- `CharP/Main.lean`: `theoremA_core_charP`, for perfect `K`, `L` (WP-P6);
- `Milnor/Symbols.lean`: Lemma 7.2 (WP-K2).

The statements in these stub files are frozen too.

## Log

- 2026-11-18: all files use the Lean module system (see `CLAUDE.md`).
- 2026-11-18: WP-S proves (S3)(b) via the perfect core instead of a discrete valuation, and
  Lemma 4.6 for arbitrary families over a perfect field. WP-R proves Lemma 2.2 from the minimal
  polynomial, without Gauss's lemma. WP-B needed no hypothesis beyond (H0)-(H3).

(The supervisor records decisions, deviations from the blueprint and discovered gaps here.)
- 2026-11-18: Theorem A is proved when `char L = 0`; uniqueness (Lemma 6.13), the reductions,
  Lemmas 7.1 and 7.2 and the `GradedAlgebra` instance are proved. Remaining `sorry`s:
  `CharP/Main.lean` (the characteristic p core) and Theorems B, C, D (WP-K3 in progress).
- Possible strengthening for the final audit: drop `hφsymm` from `theoremD` (redundant given
  `MilnorKQ.gradedAlgebra`), and note that Lemma 7.2(a) does not use `IsRelAlgClosed`.
- 2026-11-18: Theorems B, C, D are proved from the statement of Theorem A (WP-K3). The only
  remaining `sorry` is `theoremA_core_charP` in `CharP/Main.lean`. The root file is regenerated
  with `scripts/mk-root.sh`; the copyright-header linter is disabled in `lakefile.toml`.
- 2026-11-18: Sections 3-5 are proved in characteristic p (levels, Lemma 3.5, models, Lemma 4.3,
  lax, trichotomy, quadrangle). Lemma 3.1 is not formalized: it is replaced by a differential
  separability criterion (`Standard/SepCrit.lean`). Blueprint Lemma 4.6(c) holds under the weaker
  hypothesis `i ≤ j` (`IsNormalized.hgt_le_of_hgt_le`).
- Docstring numbering to fix in the final audit: blueprint numbering is Lemma 2.1 = (S1)-(S3),
  Lemma 2.2 = eigenvalue, Lemma 4.5 = lax, Lemma 4.6 = trichotomy; some WP-S docstrings say
  "Lemma 2.3" / "Lemma 4.6" for (S) / lax. Several helper lemmas are marked `TODO(move)`.
- 2026-11-18: Section 6 skeleton merged; `theoremA_core_charP` is proved from the skeleton
  statements. Step A (gauge, cocycle, Proposition 6.1) and Lemma 6.4 are proved. Remaining
  `sorry`s: `AdaptedModel` (6), `StepCFields` (5), `StepC` (15). Companion text for Chapters 1-5,
  7-9 and the characteristic 0 part of Chapter 6 is published.
- 2026-11-18: **All `sorry`s are gone.** `theoremA`, `theoremA_perfect`, `theoremA_perfect_unique`,
  `theoremB`, `theoremC`, `theoremD` (and the uniqueness clauses) depend only on `propext`,
  `Classical.choice`, `Quot.sound`; the frozen statements and the definitions they mention are
  byte-identical to the interface reviewed in PR #5. No error was found in the blueprint; the
  simplifications found on the way are recorded in the PR descriptions (#22, #27, #28).
- Final pass (supervisor decision): unused hypotheses may be dropped from frozen statements
  (`hφsymm` in `theoremD`, `hr'` in `theoremB_unique`/`theoremC_unique`, `IsRelAlgClosed` in
  Lemma 7.2(a)); nothing else about the frozen statements changes.
- 2026-11-18: Final pass merged. WP-Z1: unused hypotheses dropped (`[PerfectField K]` in
  `theoremB`/`theoremC`, `hr'` in the two uniqueness clauses, `hφsymm` in `theoremD`,
  `IsRelAlgClosed` in Lemma 7.2(a)); `theoremA_unique`; `Converse.lean` (converse of Theorem A,
  non-vacuity, including the explicit field `Frac ℚ[X, Y]`); helper lemmas moved; docstrings fixed.
  WP-Z2: independent audit, no problem found (kernel replay of every module, dependency walk,
  faithfulness of each statement, non-vacuity). WP-Z3: `Milnor/Comparison/` relates `MilnorKQ` to
  `ℚ ⊗ K^M_*` and to the quotient by the ideal of `l^×`. The companion text covers the whole
  blueprint. **The project is complete.**
- 2026-11-28: Theorem A with two independent elements in every characteristic (PR #32). New
  proof of Proposition 6.1 by leading terms (`CharP/StepATwo.lean`): for `ψ`-independent small
  `x, y` one has `n(xy) > max(n(x), n(y))`, which is impossible in a perfect field of positive
  characteristic. This settles the blueprint's former open point (1) and removes the gauge,
  cocycle, trichotomy and quadrangle lemmas from the proof. The frozen statements change, with
  Adam's approval: `Fin 2` in the (A3)-type hypotheses of `theoremA`, `theoremA_perfect`,
  `theoremB`, `theoremC`, `theoremD`, and `CharPHyp.x : Fin 2 → Kˣ`. The blueprint was revised
  accordingly (new Section 5 on the lattice of a model and leading terms; Lemmas 6.2-6.4; the
  former Lemmas 4.5, 4.6, 5.1, 6.2, 6.3 are now Appendix A, still formalized but unused), and the
  Lean docstrings, the companion site and `README.md` follow the new numbering.
- 2026-11-28: Kronecker programme. The integral theorem for function fields of one variable over
  fields algebraic over `ℚ`, any genus, is proved with no `sorry` (tame pairs and the places
  theorem #33, additivity #39, the integral theorem #41-#43, #45, #46): curve data, tame
  compatibility, constants (Proposition 9.14), the local correspondence, the signs, additivity,
  and curve data for function fields from Tau Ceti (Riemann's theorem, the different). Also merged
  and not used by it: Tate's theorem #36, Lang's theorem #37, rigidity and Kaplansky #38, the
  integral form of Theorem D with twisted automorphisms #40. The project depends on Tau Ceti for
  function field theory (see `CLAUDE.md`). Blueprint Section 9 (new, independent of Theorems
  A-D), the companion chapter 9, `README.md` and this file describe the theorem; the frozen
  statements are unchanged.
