module

public import MilnorAlgDep.Kronecker.Rational.PhaseRelation
public import MilnorAlgDep.Kronecker.Rational.General.Geometry
public import MilnorAlgDep.Kronecker.Rational.General.Residue

/-!
# Phase relations from horizontal points

The constant-pair polynomial in §2 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §2 of `notes/rational-general.md` (WP5). A horizontal correspondence supplies the tests for
the phase relation on constant classes. -/
theorem phase_of_horizontal [CharZero k] (hK : Algebra.trdeg k K = 1)
    (hL : Algebra.trdeg l L = 1) (ek : IsIntegrallyClosedIn k K)
    (el : IsIntegrallyClosedIn l L) (C : Horizontal k l ψ) (i : l →+* D) :
    PhaseRelation C.α i := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral
