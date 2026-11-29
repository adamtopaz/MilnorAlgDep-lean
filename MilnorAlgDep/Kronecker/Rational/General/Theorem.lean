module

public import MilnorAlgDep.Kronecker.Rational.General.Correspondence
public import MilnorAlgDep.Kronecker.Rational.General.Dimension
public import MilnorAlgDep.Kronecker.Rational.General.Phase
public import MilnorAlgDep.Kronecker.Rational.General.Specialization
public import MilnorAlgDep.Kronecker.Rational.CurveGlue
public import MilnorAlgDep.Kronecker.Rational.PencilLift
public import MilnorAlgDep.Kronecker.Rational.PhaseConstants

/-!
# Rational reconstruction in transcendence degree one

Gluing and the conclusion of §§10 and 11 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §10 of `notes/rational-general.md` (WP7). A positive scale on constants gives a field
isomorphism inducing the entire degree-one map. -/
theorem positive_lift [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (C : Horizontal k l ψ) (σ : k ≃+* l) {s : ℚ} (hs : 0 < s)
    (hc : ∀ c : k, C.α (ratCls c) = s • ratCls (σ c)) :
    ∃ τ : K ≃+* L, ∀ x, ψ (ratCls x) = s • ratCls (τ x) := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral

namespace MilnorAlgDep.MilnorKQ

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- §11 of `notes/rational-general.md` (WP7). Target A. In transcendence degree one a graded
equivalence is induced by a unique field isomorphism and nonzero degree scale. -/
theorem existsUnique_eq_degScale_comp_map_trdegOne
    (hK : Algebra.trdeg ℚ K = 1) (hL : Algebra.trdeg ℚ L = 1)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le) := by sorry

end MilnorAlgDep.MilnorKQ
