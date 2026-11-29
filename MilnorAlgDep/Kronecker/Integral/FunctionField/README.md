# Curve data for function fields of one variable

Blueprint Section 9.9: curve data (`Kronecker.CurveData`, `../Defs.lean`, Blueprint
Definition 9.1) with (C5) for an arbitrary algebraic function field of one variable in
characteristic 0 (Blueprint Proposition 9.26 and Lemma 9.27), from Tau Ceti's function field
library (Stichtenoth, Chapter I, and the different, §3.5), and the integral theorem for such
fields (Blueprint Theorem 9.3, for curves of arbitrary genus).

**Status: complete, no `sorry`.** All results depend only on `propext`, `Classical.choice`,
`Quot.sound`.

## Setting

`k`, `F` fields, `[Algebra k F]`, `[CharZero k]`, `hF : TauCeti.IsFunctionField k F` (`F` is
finite over `k(x)` for some `x` transcendental over `k`), `hex : IsIntegrallyClosedIn k F` (`k` is
algebraically closed in `F`; Tau Ceti's "exact constant field"). Points: `TauCeti.Place k F`
(normalized discrete valuations of `F` trivial on `k`), `v P = P.valuation`,
`deg P = P.degree = [κ(P) : k]`. Constants: `FunctionFieldCurve.constants k F`, the image of `k`.

## Files

| File | Content | Blueprint |
|---|---|---|
| `Basic.lean` | `constants`; (C1) `finite_mulSupport_valuation`, `finprod_valuation_pow_degree`, `mem_constants_of_forall_valuation_eq_one`; (C2) `exists_integers_eq`; `not_algebraicIndependent` | Proposition 9.26: (C1), (C2), `trdeg ≤ 1` |
| `Ramification.lean` | (C3) `finite_setOf_exists_valuation_sub_lt`, `finite_ramification` (from finiteness of the different) | Proposition 9.26: (C3) |
| `CurveData.lean` | `functionFieldCurveData k F hF hex : CurveData F (constants k F) (Place k F)` | Proposition 9.26 |
| `LemmaR.lean` | `exists_ord_c5` and its steps, `functionFieldCurveData_c5`, `functionFieldCurveData_c4` | Lemma 9.27 |
| `Main.lean` | `Kronecker.exists_ringEquiv_functionField` (tame-compatible group isomorphisms); `MilnorK.exists_eq_mapEquiv_functionField`, `existsUnique_…`, `isGraded_iff_…`, `nonempty_ringEquiv_functionField_iff`; primed versions without `hex` | Theorem 9.3 |
| `General.lean` | `MilnorK.exists_eq_mapEquiv_functionField_of_charZero` (characteristic `0`, arbitrary constant fields), `MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic` (any characteristic, constant fields not algebraic over the prime field), `MilnorK.eq_id_functionField` (no twist), `existsUnique_…`, `nonempty_…` | Blueprint §11.4 and `notes/integral.md`, Section 5 |
| `MapConstants.lean` | `MilnorK.exists_eq_mapEquiv_functionField_of_map_mem_iff`, `MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff`, `existsUnique_…`: arbitrary constant fields of characteristic `0`, with the hypothesis (T1) that the degree-one part maps constants onto constants | Theorem 9.4 with (T1), for Proposition 9.26 |

## Main theorem

```lean
theorem MilnorK.exists_eq_mapEquiv_functionField [Algebra.IsAlgebraic ℚ k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F')
```

(`[CharZero k] [CharZero k']`.) `MilnorK.exists_eq_mapEquiv_functionField'` drops `hex`, `hex'`
by passing to the algebraic closures of `k` in `F` and `k'` in `F'`. Uniqueness of `τ` holds in
general by `MilnorK.eq_of_eq_mapEquiv_or`, and only one of the two cases occurs by
`MilnorK.mapEquiv_ne_trans_negDeg` (both in `../Main.lean`);
`MilnorK.existsUnique_eq_mapEquiv_functionField` packages this when `k`, `k'` are algebraically
closed in `F`, `F'`.

**Covered:** isomorphisms of graded rings `K^M_*(F) ≃+* K^M_*(F')` between integral Milnor rings
(integer coefficients), in characteristic `0`, where `F / k` and `F' / k'` are algebraic function
fields of one variable, of arbitrary genus, with or without a place of degree one. Only the
constant field `k` of the source is assumed algebraic over `ℚ`; `k'` is an arbitrary field of
characteristic `0` (a posteriori `F' ≅ F`).

**Scope of the proof of Theorem 9.3**

* The integral proof uses that the degree-one part of `φ` is a group isomorphism `Fˣ ≃* F'ˣ`.
  Blueprint Theorem 10.1 treats rational coefficients when both bases are algebraic over `ℚ`.
* homomorphisms that are not isomorphisms: the proof uses the inverse of the degree-one part;
* fields that are not function fields of one variable, in particular fields that are not finitely
  generated over their constants (for instance the algebraic closure of `ℚ(t)`);
* characteristic `p` (by this proof); when neither `k` nor `k'` is algebraic over `𝔽_p` the
  theorem holds by another proof, `MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic`
  (`General.lean`);
* constant fields that are not algebraic over `ℚ`, for instance algebraically closed ones such as
  `ℂ`, without the hypothesis (T1) that the degree-one part of `φ` maps the constants onto the
  constants (by this proof). The theorem holds for arbitrary constant fields of characteristic `0`
  by another proof, which removes the twist of the sharp integral Theorem D with two places:
  `MilnorK.exists_eq_mapEquiv_functionField_of_charZero` (`General.lean`). With (T1), the
  abstract theorem `MilnorK.exists_eq_mapEquiv_of_map_mem_iff` (`../Main.lean`) applies to the
  curve data `functionFieldCurveData` over any constant field of characteristic `0`; this case is
  `MilnorK.exists_eq_mapEquiv_functionField_of_map_mem_iff` (constants the images of `k`, `k'`,
  algebraically closed in `F`, `F'`), `MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff`
  and
  `MilnorK.existsUnique_eq_mapEquiv_functionField_of_isAlgebraic_iff` (constants the elements
  algebraic over `k`, `k'`), in `MapConstants.lean`.

## Remarks on the proofs

* (C2) is proved without the hypothesis that the value group is cyclic (Tau Ceti proves
  discreteness).
* (C3): for `t ∉ k`, a place `Q` with `ord_Q (t - e) ≥ 2` lies in the finite set of places with
  `ord_Q t ≥ 0` at which no `q(t)` (`q` irreducible) is a prime element (Tau Ceti's
  `Place.finite_setOf_forall_irreducible_ord_aeval_ne_one`, from the different), and each such
  place accounts for at most one `e`.
* Lemma 9.27, step 1 (`L(D - R) ⊊ L(D)` for every place `R`): one could bound `ℓ(D - R) ≤ g`
  when `deg (D - R) < 2g - 1` with the full Riemann–Roch theorem and a canonical divisor `W`
  (`ℓ(E) = deg E + 1 - g + ℓ(W - E)` and `ℓ(W - E) ≤ deg (W - E) + 1` give `ℓ(E) ≤ g` whenever
  `deg E ≤ 2g - 2`). The proof here uses Riemann's theorem for divisors of large degree, in the form
  "there is `c` with `ℓ(D) = deg D + 1 - g` for `deg D ≥ c`"
  (`TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus`), and `ℓ(E) ≤ deg E + 1` for
  `L(E) ≠ 0`: if `deg D ≥ c⁺ + g + 1`, then `ℓ(D - R) < ℓ(D)` for every place `R`.
* Lemma 9.27, steps 3–4 are valuation-level (no pull-back divisors `φ^*(-c)`): `f = f₁ - e f₂` for a
  pair `f₁, f₂ ∈ L(n Q₁ - Q₂)` and a constant `e` avoiding a finite set.

## Tau Ceti

Imports: `FunctionField.Divisor.ProductFormula`, `FunctionField.Place.OfValuationSubring`,
`FunctionField.Different.Separating` (only for (C3)), `FunctionField.RiemannRoch.Genus`,
`RingTheory.IntegralClosure.IntegrallyClosed`. The Tau Ceti closure of the library grows from 34
to 187 modules (Mathlib: from 2680 to 2892); `Different.Separating`, used only for (C3), accounts
for 71 of them (116 without it). Compiling the 153 new Tau Ceti modules from source took 1 min 39 s
wall clock on a 32-core machine (5 min 33 s user CPU, 1 min 31 s system).
