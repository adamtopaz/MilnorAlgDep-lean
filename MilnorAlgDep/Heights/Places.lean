module

public import MilnorAlgDep.Heights.Geometry
public import MilnorAlgDep.Heights.Realification

/-!
# The place correspondence from height

Extension of height similarities and the place correspondence A1 (Lemmas 3 and 6 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- A height similarity on the quotient groups extends to a linear mass similarity with the same
ratio. Part of Lemma 3 of `notes/heights.md` (package W3). -/
theorem extend_similarity (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∃ A : X (Places K) ≃ₗ[ℝ] X (Places L),
      (∀ x : G K, A (logVector K (.ofMul x)) = logVector L (.ofMul (u x))) ∧
      ∀ z, mass (A z) = c * mass z := by sorry

/-- A1 gives the unique place correspondence and common sign for a given positive height ratio.
Part of Lemma 6 of `notes/heights.md` (package W3). -/
theorem places_of_height (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∃! a : PlaceAction K L, Matches u c a := by sorry

/-- At matched finite places the weights scale by the height ratio and primitive orders agree up
to the common sign. Part of Lemma 6 of `notes/heights.md` (package W3). -/
theorem matched_orders {u : G K ≃* G L} {c : ℝ} (hc : 0 < c)
    {a : PlaceAction K L} (ha : Matches u c a) (v : FinitePlace K) :
    weight (a.fin v) = c * weight v ∧ ∀ (x : Kˣ) (y : Lˣ),
      u (x : G K) = (y : G L) → ordAt (a.fin v) y = (a.sign : ℤ) * ordAt v x := by sorry

end MilnorAlgDep.Heights
