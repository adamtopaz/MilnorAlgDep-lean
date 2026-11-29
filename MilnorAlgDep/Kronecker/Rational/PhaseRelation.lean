module

public import MilnorAlgDep.Kronecker.Rational.Fiber

/-!
# A polynomial relation on transported constant classes

Lemma 2 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Lemma 2 of `notes/rational-curves.md` (WP1). Transporting a pencil
gives one polynomial relation on all unit pairs summing to one, up to roots of unity. -/
theorem phaseRelation_of_horizontal [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (i : l →+* D) :
    PhaseRelation C.α i := by
  sorry

end MilnorAlgDep.Kronecker.RationalCurve
