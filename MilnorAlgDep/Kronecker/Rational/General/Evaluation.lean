module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces

/-!
# Specialization by eventual regularity

Evaluation into an ultrapower in §6 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open Filter RationalCurve

variable {l L : Type*} [Field l] [Field L] [Algebra l L]

/-- §6 of `notes/rational-general.md` (WP4). Eventual regularity for each input makes evaluation
a field embedding over the diagonal constants. -/
theorem specialize_of_eventually_mem (U : Ultrafilter ℕ) (P : ℕ → Point l L)
    (reg : ∀ z : L, ∀ᶠ n in (U : Filter ℕ), z ∈ (P n).val)
    (i : l →+* D) (j : ∀ n, κ (P n) →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (κ (P n))) = i) :
    ∃ J : L →+* Ω U, (∀ z : L, J z = ((fun n ↦ j n (value (P n) z)) : Ω U)) ∧
      J.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral
