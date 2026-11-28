module

public import MilnorAlgDep.Kronecker.Integral.FunctionField.Ramification

/-!
# Curve data for a function field of one variable

Kronecker programme, integral theorem for function fields of curves (issue #35), following the
written proof `R5` ("Integral Milnor K-rings of function fields of curves over fields algebraic
over ℚ"), §9, items E18–E19: curve data (`MilnorAlgDep.Kronecker.CurveData`) for an algebraic
function field of one variable `F / k` (Tau Ceti's `TauCeti.IsFunctionField k F`) of
characteristic `0` in which `k` is algebraically closed (`IsIntegrallyClosedIn k F`, Tau Ceti's
"exact constant field"). The constants are the image of `k`; the points are the places of
`F / k` (`TauCeti.Place k F`), with their normalized valuations, and the degree of a point is the
degree `[κ(P) : k]` of its residue field (`TauCeti.Place.degree`).

The axioms are proved in `FunctionField/Basic.lean` ((C1), (C2), `trdeg ≤ 1`) and
`FunctionField/Ramification.lean` ((C3)); Lemma R (C5), hence (C4), is
`FunctionField/LemmaR.lean`.

## Main definitions

* `MilnorAlgDep.Kronecker.functionFieldCurveData`: the curve data of `F / k`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep

namespace Kronecker

open FunctionFieldCurve TauCeti

/-- **Curve data for a function field of one variable** (Kronecker programme, integral theorem,
R5 §9, items E18–E19; issue #35). Let `F / k` be an algebraic function field of one variable
(`TauCeti.IsFunctionField k F`) over a field `k` of characteristic `0` that is algebraically
closed in `F` (`IsIntegrallyClosedIn k F`). Then `F`, the constants `k ⊆ F`
(`FunctionFieldCurve.constants`), the places of `F / k` as points, with their normalized
valuations, and the degrees `[κ(P) : k]` of their residue fields form curve data. -/
def functionFieldCurveData (k F : Type*) [Field k] [Field F] [Algebra k F] [CharZero k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    CurveData F (constants k F) (Place k F) where
  v P := P.valuation
  exists_uniformizer P := P.valuation_surjective _
  v_eq_one_of_mem P _ hc hc0 := valuation_eq_one_of_mem_constants P hc hc0
  eq_of_valuationSubring_eq h := Place.integers_injective (by
    rwa [Place.integers_def, Place.integers_def])
  deg P := P.degree
  deg_pos P := P.one_le_degree_of_isFunctionField hF
  nonempty := Place.nonempty hF
  not_algebraicIndependent := not_algebraicIndependent hF
  finite_mulSupport hf := finite_mulSupport_valuation hF hf
  finprod_pow_deg hf := finprod_valuation_pow_degree hF hf
  mem_of_forall_v_eq_one hf h := mem_constants_of_forall_valuation_eq_one hF hex hf h
  exists_valuationSubring_eq O hO hk _ := by
    obtain ⟨P, hP⟩ := exists_integers_eq hF O hO fun c ↦ hk _ (algebraMap_mem_constants c)
    exact ⟨P, by rwa [Place.integers_def] at hP⟩
  finite_ramification ht := finite_ramification hF hex ht

variable {k F : Type*} [Field k] [Field F] [Algebra k F] [CharZero k] {hF : IsFunctionField k F}
  {hex : IsIntegrallyClosedIn k F}

@[simp]
theorem functionFieldCurveData_v (P : Place k F) :
    (functionFieldCurveData k F hF hex).v P = P.valuation :=
  rfl

@[simp]
theorem functionFieldCurveData_deg (P : Place k F) :
    (functionFieldCurveData k F hF hex).deg P = P.degree :=
  rfl

/-- The order of `functionFieldCurveData` is the order of the place. -/
theorem functionFieldCurveData_ord (P : Place k F) (f : F) :
    (functionFieldCurveData k F hF hex).ord P f = P.ord f := by
  rw [CurveData.ord, functionFieldCurveData_v, Place.ord_def]

end Kronecker

end MilnorAlgDep
