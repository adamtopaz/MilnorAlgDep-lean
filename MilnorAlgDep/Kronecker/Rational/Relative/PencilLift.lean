module

public import MilnorAlgDep.Kronecker.Rational.Relative.Specialization
public import MilnorAlgDep.Kronecker.Rational.Relative.PowerPair

/-!
# Lifting and translating pencils

The coherent pencil lifts in Parts B6–B9 of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

/-- Lift the scaled rational classes to actual field elements with the prescribed
action on constants, preserving transcendence and translation by constants.
See Parts B6–B9 of `notes/relative-general.md`. Proof package S. -/
theorem liftPencils [Algebra k K] [Algebra l L] [CharZero k] [CharZero l]
    (hL : Algebra.trdeg l L = 1) (hK : Algebra.trdeg k K = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (I : Subgroup kˣ) (J : Subgroup lˣ) (hJ : P J)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (C : Matches I J ψ)
    (σ : k →+* l) (s : ℚ) (hs : 0 < s) (hc : ∀ x : kˣ, C.α (cl I (x : k)) = s • cl J (σ x)) :
    ∃ T : K → L, (∀ c : k, T (algebraMap k K c) = algebraMap l L (σ c)) ∧
      (∀ x : Kˣ, T (x : K) ≠ 0 ∧ ψ (cl (inField K I) (x : K)) = s • cl (inField L J) (T x)) ∧
      (∀ x : K, Transcendental k x → Transcendental l (T x)) ∧
      ∀ (x : K) (c : k), T (x + algebraMap k K c) = T x + algebraMap l L (σ c) := by sorry

end MilnorAlgDep.Kronecker.RationalRelative
