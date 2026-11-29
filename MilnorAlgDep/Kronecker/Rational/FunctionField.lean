module

public import MilnorAlgDep.Kronecker.Rational.Defs
public import MilnorAlgDep.Kronecker.Integral.FunctionField.CurveData

/-!
# `AllPlaces` for function fields of one variable

The hypothesis `CurveData.AllPlaces` of the rational local theory (`Kronecker/Rational/Local.lean`:
every valuation subring `O ≠ F` containing the constants is the ring of a point) holds for the curve
data `functionFieldCurveData k F hF hex` of a function field of one variable
(`Kronecker/Integral/FunctionField/CurveData.lean`): the proof of (C2) there
(`FunctionFieldCurve.exists_integers_eq`, from Tau Ceti's `Place.existsUnique_integers_eq`) does
not use the hypothesis that the value group is cyclic.

So the generic part of the rational theory (the rational tame pair, the constants, the
correspondence of points with rational weights) applies to function fields of one variable of any
genus over fields of characteristic `0`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open TauCeti

/-- **`AllPlaces` for function fields of one variable**: every valuation subring `O ≠ F`
containing the constants `k` is the valuation ring of a place of `F` over `k` (Tau Ceti's
`Place.existsUnique_integers_eq`, through `FunctionFieldCurve.exists_integers_eq`). -/
theorem functionFieldCurveData_allPlaces (k F : Type*) [Field k] [Field F] [Algebra k F]
    [CharZero k] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    (functionFieldCurveData k F hF hex).AllPlaces := by
  intro O hO hk
  obtain ⟨P, hP⟩ := FunctionFieldCurve.exists_integers_eq hF O hO
    fun c ↦ hk _ (FunctionFieldCurve.algebraMap_mem_constants c)
  exact ⟨P, by rwa [Place.integers_def] at hP⟩

end Kronecker

end MilnorAlgDep
