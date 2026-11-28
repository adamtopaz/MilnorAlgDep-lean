# Integral Kronecker theorem for curves

Follows the proof of the integral theorem for curves (Kronecker programme, issue #35), items
E1–E20 of its formalization list §9 (E18–E20 in `FunctionField/`).

**Status: E1–E6, E8–E10 and E12–E17 are proved here, and E18–E20 (curve data for function fields
of one variable) in `FunctionField/`, with no `sorry`** (E11 is not needed; E7, E21 and E22 were
not part of these work packages). The final theorem for rational function fields (`Main.lean`):

> Let `k`, `l` be fields of characteristic `0`, with `k` algebraic over `ℚ`. Every isomorphism of
> graded rings `φ : K^M_*(k(t)) ≃+* K^M_*(l(t))` of integral Milnor rings is `τ_*` or
> `(-1)^deg ∘ τ_*` for a unique field isomorphism `τ : k(t) ≃+* l(t)`.

```lean
theorem MilnorK.exists_eq_mapEquiv_ratFunc {k l : Type*} [Field k] [Field l] [CharZero k]
    [CharZero l] [Algebra.IsAlgebraic ℚ k] (φ : MilnorK (RatFunc k) ≃+* MilnorK (RatFunc l))
    (hφ : IsGraded (φ : MilnorK (RatFunc k) →+* MilnorK (RatFunc l))) :
    ∃ τ : RatFunc k ≃+* RatFunc l,
      φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg (RatFunc l))
```

This is the integral Kronecker theorem for curves in the case of rational function fields
(genus 0 with a rational point), with no arithmetic input (no `ℚ ⊗ K₂` of the constants, no
torsion points on curves). It holds for any curve data with (C5) whose constants are algebraic
over `ℚ` (`MilnorK.exists_eq_mapEquiv_of_isAlgebraic`), and for arbitrary constant fields of
characteristic `0` under the hypothesis (T1) that constants are mapped to constants
(`MilnorK.exists_eq_mapEquiv_of_map_mem_iff`). Curves of positive genus and function fields that
are not rational, including genus-0 curves without a rational point, are covered by
`FunctionField/Main.lean`, which constructs curve data with (C5) from Riemann–Roch for every
function field of one variable in characteristic `0`: `MilnorK.exists_eq_mapEquiv_functionField`,
and `MilnorK.exists_eq_mapEquiv_functionField'` without the hypothesis that `k` is algebraically
closed in `F` (see `FunctionField/README.md`). Not covered: rational coefficients; homomorphisms
that are not isomorphisms; fields that are not function fields of one variable, in particular
fields that are not finitely generated over their constants; characteristic `p`; constant fields
that are not algebraic over `ℚ` (for instance algebraically closed ones such as `ℂ`) without
(T1).

## Files

| File | Content | Statements |
|---|---|---|
| `Defs.lean` | `CurveData`, `CurveData.C4`, `CurveData.C5`, `C5.c4`, `ord`, `oneUnits`, `tameUnit`, `IsTameCompatible`, its consequences `zpow_mem_oneUnits` and `smul_cls_eq` | §1.3, §9 |
| `Basic.lean` | constants congruent at a point are equal, product formula `∑ᶠ deg · ord = 0`, zeros and poles of non-constants, `exists_eq_one_sub_mul_one_sub`, `map_mem_of_oneUnits`, `eq_of_ord_eq_mul` | E1 |
| `TamePair.lean` | `tamePair` (`m = ord_P ∘ ψ`, `u = [ψ]`), `ord_map_eq_zero_of_isAlgebraic` | E3, 4.1(b) |
| `Constants.lean` | `eq_zero_of_div_pow_eq_one`, `InConst`, `InConst.one_sub`, `InConst.of_isAlgebraic`, `constSubfield`, `map_mem_iff_mem`, `map_mem_iff_mem_of_le` | E4–E6, Prop. 4.1 |
| `Local.lean` | `exists_ord_map_eq_mul`, `map_mem_oneUnits_of_ord_eq`, `LocalCorrespondence`, `exists_localCorrespondence` | E8–E10, Lemma 2.2 |
| `Signs.lean` | `LocalCorrespondence.finsum_zero_le_finsum_pole`, `LocalCorrespondence.r_eq_r` | E12–E13, Prop. 4.2 |
| `Global.lean` | `ext0`, `ext0_one_sub`, `ext0_sub_of_simple`, `ext0_sub_of_mem`, `ext0_add_of_mem`, `ext0_sub_of_notMem`, `LocalCorrespondence.exists_ringEquiv` | E14–E15, Lemmas 3.1–3.3, §3.4 |
| `Theorem.lean` | `exists_ringEquiv_of_map_mem_iff` (with (T1)), `exists_ringEquiv_of_isAlgebraic` | E16 |
| `Milnor.lean` | `MilnorK.tameSymbol`, `MilnorK.degOneEquiv`, `MilnorK.isTameCompatible_degOneEquiv(_symm)`, `MilnorK.mapEquiv`, `MilnorK.negDeg`, `MilnorK.exists_ringEquiv_eq_mapEquiv_of_isGraded` (conditional on the abstract theorem) | E2, §1.1–§1.2 |
| `RatFunc.lean` | `RatFuncCurve.constants`, `ratFuncCurveData` (curve data for `k(t)`, points = Tau Ceti places), `ratFuncCurveData_c5`, `ratFuncCurveData_c4` | E17 |
| `Main.lean` | `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`, `MilnorK.exists_eq_mapEquiv_of_map_mem_iff`, uniqueness (`MilnorK.existsUnique_eq_mapEquiv_of_isAlgebraic`, `MilnorK.mapEquiv_ne_trans_negDeg`), `MilnorK.isGraded_iff_of_isAlgebraic`; for `k(t)`: `MilnorK.exists_eq_mapEquiv_ratFunc`, `MilnorK.existsUnique_eq_mapEquiv_ratFunc`, `MilnorK.nonempty_ringEquiv_ratFunc_iff`, `MilnorK.isGraded_iff_ratFunc_rat` (`k = l = ℚ`) | Theorems 1, 2 |
| `FunctionField/` | `functionFieldCurveData` (curve data for a function field of one variable, points = Tau Ceti places), (C5) by Lemma R; `MilnorK.exists_eq_mapEquiv_functionField`, `MilnorK.exists_eq_mapEquiv_functionField'` and variants; see `FunctionField/README.md` | E18–E20, Theorems 1, 2 |

## Changes relative to the proof

* `CurveData` has two fields not in §9: `nonempty` (without points `K = k`, and the theorem
  fails for `K = k`, `L = l`) and `not_algebraicIndependent` (`trdeg (K | k) ≤ 1`, needed by the
  places theorem in Lemma 2.2 (1)).
* E3: `u = [ψ (·)]` in `VOf (1 + 𝔪_P) = ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))`, no uniformizer and no residue field.
* Prop. 4.2: the identity (i) is not used. With `a P = deg P · [F ≡ 1 at π P]`,
  `b P = deg P · [F ≡ 0 at π P]`, `s P = [r_P = -1]`, the inequality (ii) for `F` and `1 - F`
  gives `∑ a ≤ ∑ s b` and `∑ b ≤ ∑ s a`, so `∑ (1 - s)(a + b) ≤ 0`, false at `P₊`. Inequality
  (ii) itself (`finsum_zero_le_finsum_pole`) needs no reducedness.
* Lemma 3.3: `e'` is chosen so that both `t' - e'` and `t - e''` have only simple zeros (C3 for
  `t` and `t'`), rather than proving `t'^*(e') = t^*(e'')`.
* Theorem 2: only `k` needs to be algebraic over `ℚ` (Prop. 4.1 (d) is applied to `ψ` only), and
  only (C5) on `K` is used.
* Main theorem: "`k` algebraic over `ℚ`" is `Algebra.IsAlgebraic ℚ k` for the type `k`; the
  abstract theorem takes `∀ c ∈ k, IsAlgebraic ℚ c` for the subfield of constants. The bridge is
  `RatFuncCurve.isAlgebraic_of_mem_constants` (in `Main.lean`). (T1) in the Milnor form is stated
  for `MilnorK.degOneEquiv φ hφ`.

## What is next

* The cases listed as not covered above. (Curves of positive genus are done: curve data
  (C1)–(C3), (C5) and `not_algebraicIndependent` for every function field of one variable in
  characteristic `0`, with Riemann–Roch for (C5), are in `FunctionField/`.)
* E11 (Lemma 2.3, signs when all degrees are 1) is not needed: Prop. 4.2 covers it.
