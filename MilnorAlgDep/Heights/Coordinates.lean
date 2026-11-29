module

public import MilnorAlgDep.Heights.Defs

/-!
# Number-field coordinates

Product formula, height normalization and recognition of coordinate images, from Lemmas 1 and 6 of
`notes/heights.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable (K : Type*) [Field K] [NumberField K]

/-- The absolute logarithmic height equals the ambient logarithmic sum divided by the degree of
the number field. Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem abs_height_eq (x : K) :
    NumberField.absLogHeight₁ x = Height.logHeight₁ x / Module.finrank ℚ K := by sorry

/-- The height of a quotient class is the absolute logarithmic height of any representative.
Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem height_mk {H : Subgroup Kˣ} (hH : H ≤ Mu K) (x : Kˣ) :
    height K hH (x : Kˣ ⧸ H) = NumberField.absLogHeight₁ (x : K) := by sorry

/-- The logarithmic coordinates have finite support and sum to zero by the product formula. Part
of Lemma 1 of `notes/heights.md` (package W2). -/
theorem coord_support_sum (x : Kˣ) :
    (Function.support (coord K x)).Finite ∧ ∑ᶠ v, coord K x v = 0 := by sorry

variable {K}

/-- The primitive finite order is surjective and its negative times the positive local weight
gives the normalized logarithm. Part of Lemma 6 of `notes/heights.md` (package W2). -/
theorem finite_coord (v : FinitePlace K) :
    Function.Surjective (ordAt v) ∧ 0 < weight v ∧
    ∀ x, coord K x (.inl v) = -(ordAt v x : ℝ) * weight v := by sorry

/-- At each infinite place the logarithmic coordinate has dense image. Part of Lemma 6 of
`notes/heights.md` (package W2). -/
theorem infinite_coord (w : InfinitePlace K) :
    DenseRange (fun x : Kˣ ↦ coord K x (.inr w)) := by sorry

/-- The set of all places of a number field is infinite. Part of Lemma 6 of `notes/heights.md`
(package W2). -/
theorem places_infinite : Infinite (Places K) := by sorry

end MilnorAlgDep.Heights
