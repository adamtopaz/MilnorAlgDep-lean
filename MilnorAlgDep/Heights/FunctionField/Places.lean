module

public import MilnorAlgDep.Heights.FunctionField.Lattice
public import MilnorAlgDep.Heights.Geometry
public import MilnorAlgDep.Heights.SpanMass

/-!
# Places from height similarities

Stage I, Lemma 4 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- A height similarity extends to a real-linear similarity of the zero-sum spaces.
Stage I, Lemma 4 of `notes/heights-function-fields.md` (FF2). -/
theorem extend_mass (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hM : PrincipalMultiples hK) (hN : PrincipalMultiples hL)
    (u : PG k K ≃* PG l L) {c : ℝ} (h : Scales hK hL le_rfl le_rfl u c) :
    ∃ E : X (Place k K) ≃ₗ[ℝ] X (Place l L),
      (∀ x, E (logVector hK (.ofMul x)) = logVector hL (.ofMul (u x))) ∧
      ∀ z, mass (E z) = c * mass z := by sorry

/-- A height similarity determines the unique signed order match and scales all place degrees.
Stage I, Lemma 4 of `notes/heights-function-fields.md` (FF2). -/
theorem scaled_places (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hM : PrincipalMultiples hK) (hN : PrincipalMultiples hL)
    (u : PG k K ≃* PG l L) {c : ℝ} (hc : 0 < c) (h : Scales hK hL le_rfl le_rfl u c) :
    ∃ a : Action k K l L, (∀ b, Orders u b ↔ b = a) ∧
      ∀ P, ((a.1 P).degree : ℝ) = c * P.degree := by sorry

end MilnorAlgDep.Heights.FunctionField
