module

public import MilnorAlgDep.Kronecker.Rational.Relative.PhaseRelation
public import MilnorAlgDep.Kronecker.Rational.Relative.Scales

/-!
# Descent of the constant action

The constant embedding of Part B5 of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

variable {k l : Type*} [Field k] [Field l]

/-- The uniform polynomial relation and the target finiteness tests give a scaled
embedding of the source constants into the actual target base.
See Part B5 of `notes/relative-general.md`. Proof package C. -/
theorem descend [CharZero k] [CharZero l] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (α : VOf I ≃ₗ[ℚ] VOf J) (h : Relation I J α) (hJ : P J) :
    ∃ (σ : k →+* l) (r : ℚˣ), ∀ x : kˣ, α (cl I (x : k)) = (r : ℚ) • cl J (σ x) := by sorry

end MilnorAlgDep.Kronecker.RationalRelative
