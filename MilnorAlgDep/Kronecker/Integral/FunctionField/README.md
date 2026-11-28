# Curve data for function fields of one variable

Issue #35, items E18–E20 of R5 §9 (written proof "Integral Milnor K-rings of function fields of
curves over fields algebraic over ℚ"): curve data (`Kronecker.CurveData`, `../Defs.lean`) with
(C5) for an arbitrary algebraic function field of one variable in characteristic 0, from Tau
Ceti's function field library (Stichtenoth, Chapter I, and the different, §3.5), and the
integral Kronecker theorem for such fields.

**Status: complete, no `sorry`.** All results depend only on `propext`, `Classical.choice`,
`Quot.sound`.

## Setting

`k`, `F` fields, `[Algebra k F]`, `[CharZero k]`, `hF : TauCeti.IsFunctionField k F` (`F` is
finite over `k(x)` for some `x` transcendental over `k`), `hex : IsIntegrallyClosedIn k F` (`k` is
algebraically closed in `F`; Tau Ceti's "exact constant field"). Points: `TauCeti.Place k F`
(normalized discrete valuations of `F` trivial on `k`), `v P = P.valuation`,
`deg P = P.degree = [κ(P) : k]`. Constants: `FunctionFieldCurve.constants k F`, the image of `k`.

## Files

| File | Content | R5 |
|---|---|---|
| `Basic.lean` | `constants`; (C1) `finite_mulSupport_valuation`, `finprod_valuation_pow_degree`, `mem_constants_of_forall_valuation_eq_one`; (C2) `exists_integers_eq`; `not_algebraicIndependent` | E18 |
| `Ramification.lean` | (C3) `finite_setOf_exists_valuation_sub_lt`, `finite_ramification` (from finiteness of the different) | E19 |
| `CurveData.lean` | `functionFieldCurveData k F hF hex : CurveData F (constants k F) (Place k F)` | E18–E19 |
| `LemmaR.lean` | Lemma R: `exists_ord_c5`, `functionFieldCurveData_c5`, `functionFieldCurveData_c4` | E20, §4.2 |
| `Main.lean` | `Kronecker.exists_ringEquiv_functionField` (tame-compatible group isomorphisms); `MilnorK.exists_eq_mapEquiv_functionField`, `existsUnique_…`, `isGraded_iff_…`, `nonempty_ringEquiv_functionField_iff`; primed versions without `hex` | Theorem 2 |

## Main theorem

```lean
theorem MilnorK.exists_eq_mapEquiv_functionField [Algebra.IsAlgebraic ℚ k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hF' : IsFunctionField k' F')
    (hex' : IsIntegrallyClosedIn k' F') (φ : MilnorK F ≃+* MilnorK F')
    (hφ : IsGraded (φ : MilnorK F →+* MilnorK F')) :
    ∃ τ : F ≃+* F', φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg F')
```

(`[CharZero k] [CharZero k']`.) `MilnorK.exists_eq_mapEquiv_functionField'` drops `hex`, `hex'`
by passing to the algebraic closures of `k` in `F` and `k'` in `F'`.

## Changes relative to R5 and the survey R6

* (C2) is proved without the hypothesis that the value group is cyclic (Tau Ceti proves
  discreteness).
* (C3): for `t ∉ k`, a place `Q` with `ord_Q (t - e) ≥ 2` lies in the finite set of places with
  `ord_Q t ≥ 0` at which no `q(t)` (`q` irreducible) is a prime element (Tau Ceti's
  `Place.finite_setOf_forall_irreducible_ord_aeval_ne_one`, from the different), and each such
  place accounts for at most one `e`.
* Lemma R, step 1: R5 claims `ℓ(D - R) ≤ g` when `deg (D - R) < 2g - 1`, which Riemann–Roch and
  `ℓ(E) ≤ deg E + 1` do not give. The proof here uses only Riemann's theorem in the form "there
  is `c` with `ℓ(D) = deg D + 1 - g` for `deg D ≥ c`"
  (`TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus`) and `ℓ(E) ≤ deg E + 1` for
  `L(E) ≠ 0`: if `deg D ≥ c⁺ + g + 1`, then `ℓ(D - R) < ℓ(D)` for every place `R`. No canonical
  divisor is needed.
* Lemma R, steps 3–4 are valuation-level (no pull-back divisors `φ^*(-c)`): `f = f₁ - e f₂` for a
  pair `f₁, f₂ ∈ L(n Q₁ - Q₂)` and a constant `e` avoiding a finite set.

## Tau Ceti

Imports: `FunctionField.Divisor.ProductFormula`, `FunctionField.Place.OfValuationSubring`,
`FunctionField.Different.Separating` (only for (C3)), `FunctionField.RiemannRoch.Genus`,
`RingTheory.IntegralClosure.IntegrallyClosed`. The Tau Ceti closure of the library grows from 34
to 187 modules (Mathlib: from 2680 to 2892); `Different.Separating`, used only for (C3), accounts
for 71 of them (116 without it). Compiling the 153 new Tau Ceti modules from source took 1 min 39 s
wall clock on a 32-core machine (5 min 33 s user CPU, 1 min 31 s system).
