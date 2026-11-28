# The integral theorem for function fields of curves (Blueprint Section 9)

This directory formalizes Section 9 of the blueprint (`blueprint/milnor-k-fields.tex`), "Function
fields of curves over number fields: the integral Milnor ring". The curve data for function
fields of one variable (Blueprint Section 9.9) are in `FunctionField/`.

**Status: complete, no `sorry`.** The main theorems depend only on `propext`, `Classical.choice`,
`Quot.sound`. For rational function fields (`Main.lean`, Blueprint Remark 9.28):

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

The abstract form (Blueprint Theorem 9.4) holds for any curve data with (C5) whose constants are
algebraic over `ℚ` (`MilnorK.exists_eq_mapEquiv_of_isAlgebraic`), and for arbitrary constant
fields of characteristic `0` under the hypothesis (T1) that constants are mapped to constants
(`MilnorK.exists_eq_mapEquiv_of_map_mem_iff`). Function fields of one variable of arbitrary genus
(Blueprint Theorem 9.3) are `FunctionField/Main.lean`: `MilnorK.exists_eq_mapEquiv_functionField`
and, without the hypothesis that `k` is algebraically closed in `F`,
`MilnorK.exists_eq_mapEquiv_functionField'` (see `FunctionField/README.md`). What is not covered
is listed in Blueprint Remark 9.29: rational coefficients; homomorphisms that are not
isomorphisms; fields that are not function fields of one variable, in particular fields that are
not finitely generated over their constants; characteristic `p`; constant fields that are not
algebraic over `ℚ` (for instance algebraically closed ones such as `ℂ`) without (T1).

## Files and blueprint statements

| File | Content | Blueprint |
|---|---|---|
| `Defs.lean` | `CurveData`, `CurveData.C4`, `CurveData.C5`, `C5.c4`, `ord`, `oneUnits`, `tameUnit`, `IsTameCompatible`, `IsTameCompatible.zpow_mem_oneUnits`, `IsTameCompatible.smul_cls_eq` | Definitions 9.1, 9.2; Lemma 9.7 |
| `Milnor.lean` | `MilnorK.tameSymbol`, `MilnorK.degOneEquiv`, `MilnorK.map_neg_one_of_mulEquiv`, `MilnorK.isTameCompatible_degOne(Equiv)(_symm)`, `MilnorK.mapEquiv`, `MilnorK.negDeg`, `MilnorK.degOneEquiv_mapEquiv`, `MilnorK.exists_ringEquiv_eq_mapEquiv_of_isGraded` | Lemmas 9.5, 9.6 |
| `Basic.lean` | constants congruent at a point are equal, product formula `∑ᶠ deg · ord = 0`, zeros and poles of non-constants, `exists_eq_one_sub_mul_one_sub`, `map_mem_of_oneUnits`, `eq_of_ord_eq_mul` | consequences of Definition 9.1; Lemma 9.16; proof of Proposition 9.19 |
| `TamePair.lean` | `tamePair` (`m = ord_P ∘ ψ`, `u = [ψ]`), `ord_map_eq_zero_of_isAlgebraic` | Lemma 9.9; proof of Proposition 9.14 (b) |
| `Constants.lean` | `eq_zero_of_div_pow_eq_one`, `InConst`, `InConst.one_sub`, `InConst.of_isAlgebraic`, `constSubfield`, `map_mem_iff_mem`, `map_mem_iff_mem_of_le` | Lemma 9.13; Proposition 9.14 |
| `Local.lean` | `exists_ord_map_eq_mul`, `map_mem_oneUnits_of_ord_eq`, `LocalCorrespondence`, `LocalCorrespondence.v_map_sub_lt_one`, `exists_localCorrespondence` | Lemmas 9.17, 9.18; Proposition 9.19 |
| `Signs.lean` | `LocalCorrespondence.finsum_zero_le_finsum_pole`, `LocalCorrespondence.r_eq_r` | Lemma 9.20; Proposition 9.21 |
| `Global.lean` | `ext0`, `ext0_one_sub`, `ext0_sub_of_simple`, `ext0_sub_of_mem`, `ext0_add_of_mem`, `ext0_sub_of_notMem`, `LocalCorrespondence.exists_ringEquiv` | Lemmas 9.22, 9.23, 9.24; Proposition 9.25 for `r_P = 1` |
| `Theorem.lean` | `exists_ringEquiv_of_map_mem_iff`, `exists_ringEquiv_of_isAlgebraic` | Theorem 9.4 for group isomorphisms; Proposition 9.25 and Corollary 9.15 are proved inside these two theorems (no separate declarations) |
| `RatFunc.lean` | `RatFuncCurve.constants`, `ratFuncCurveData`, `ratFuncCurveData_c5`, `ratFuncCurveData_c4` | Remark 9.28 |
| `Main.lean` | `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`, `MilnorK.exists_eq_mapEquiv_of_map_mem_iff`, `MilnorK.existsUnique_eq_mapEquiv_of_isAlgebraic`, `MilnorK.eq_of_eq_mapEquiv_or`, `MilnorK.mapEquiv_ne_trans_negDeg`, `MilnorK.isGraded_iff_of_isAlgebraic`; for `k(t)`: `MilnorK.exists_eq_mapEquiv_ratFunc`, `MilnorK.existsUnique_eq_mapEquiv_ratFunc`, `MilnorK.nonempty_ringEquiv_ratFunc_iff`, `MilnorK.isGraded_iff_ratFunc_rat` | Theorem 9.4; Remark 9.28 |
| `FunctionField/` | `functionFieldCurveData`, (C5) via `FunctionFieldCurve.exists_ord_c5`; `MilnorK.exists_eq_mapEquiv_functionField'` and variants; see `FunctionField/README.md` | Proposition 9.26, Lemma 9.27, Theorem 9.3 |

Also used, outside this directory: `Kronecker/TameValues.lean` (Definition 9.8 `TamePair`,
Lemma 9.10), `Kronecker/Places.lean` (Corollary 9.11, Theorem 9.12) and `Kronecker/Additivity.lean`
(Lemma 9.22 (a) in a general form, and the last step of Proposition 9.25).

## Remarks

* `CurveData` contains two conditions besides (C1)–(C3): there is a point (without points (C1)
  forces `K = k`, and the theorem fails for `K = k`, `L = l`), and no two elements of `K` are
  algebraically independent over `k` (the hypothesis of the places theorem, used in
  Lemma 9.17).
* Lemma 9.9: `u = [ψ (·)]` in `VOf (1 + 𝔪_P) = ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))`, no uniformizer and no
  residue field.
* Proposition 9.21 adds the inequality of Lemma 9.20 for `F` and for `1 - F`; Lemma 9.20 itself
  needs no simplicity hypothesis.
* Lemma 9.24: `e'` is chosen so that both `t' - e'` and `t - e''` have only simple zeros.
* Theorem 9.4: only `k` needs to be algebraic over `ℚ` (Proposition 9.14 (d) is applied to `ψ`
  only), and only (C5) on `K` is used. "`k` algebraic over `ℚ`" is `Algebra.IsAlgebraic ℚ k` for
  the type `k` in the final theorems and `∀ c ∈ k, IsAlgebraic ℚ c` for the subfield of constants
  in the abstract theorem; the bridge is `RatFuncCurve.isAlgebraic_of_mem_constants` (in
  `Main.lean`). (T1) in the Milnor form is stated for `MilnorK.degOneEquiv φ hφ`.
