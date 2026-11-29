module

public import MilnorAlgDep.Kronecker.Rational.General.Geometry
public import MilnorAlgDep.Kronecker.Rational.General.Residue
public import MilnorAlgDep.Kronecker.Rational.Theorem
public import Mathlib.FieldTheory.PrimeField

/-!
# Correspondence of horizontal points

The prime-field bootstrap and pullback of points in §1 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §1 of `notes/rational-general.md` (WP3). The rational value kernel determines the valuation
ring. -/
theorem eq_of_vq_kernel {P Q : Point k K}
    (h : LinearMap.ker (vq P) = LinearMap.ker (vq Q)) : P = Q := by
  apply Subtype.ext
  apply ValuationSubring.unitGroup_injective
  ext x
  rw [ValuationSubring.mem_unitGroup_iff, ValuationSubring.mem_unitGroup_iff,
    ← vq_eq_zero P, ← vq_eq_zero Q, ← LinearMap.mem_ker, h, LinearMap.mem_ker]

/-- §1 of `notes/rational-general.md` (WP3). The degree-one map takes rational-number classes
into the target constants. -/
theorem prime_constants [CharZero l] [CharZero K]
    (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    (ht : ∀ (P : Point l L) (d : Coordinate P), Tame ψ.toLinearMap P d) (a : ℚ) :
    ψ (ratCls (a : K)) ∈ LinearMap.range (push (algebraMap l L)) := by sorry

/-- §1 of `notes/rational-general.md` (WP3). Each target point pulls back to a unique source
point with the same value kernel and with compatible principal-unit kernels. -/
theorem point_under [CharZero K] (hK : Algebra.trdeg ℚ K = 1)
    (hk : ∀ a : k, IsAlgebraic ℚ (algebraMap k K a))
    (P : Point l L) (d : Coordinate P) (ht : Tame ψ.toLinearMap P d)
    (hc : ∀ a : ℚ, ψ (ratCls (a : K)) ∈ LinearMap.range (push (algebraMap l L))) :
    ∃! Q : Point k K,
      (∀ w, vq Q w = 0 ↔ vq P (ψ w) = 0) ∧
      (∀ w, uq Q w = 0 → uq P (ψ w) = 0) := by sorry

/-- §1 of `notes/rational-general.md` (WP3). A graded equivalence determines the horizontal
correspondence on points, constants and local quotients. -/
theorem horizontal_of_graded [CharZero k] [CharZero l]
    [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Horizontal k l (MilnorKQ.degOneEquiv φ hφ)) := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral
