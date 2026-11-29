module

public import MilnorAlgDep.Kronecker.Rational.General.Residue

/-!
# Local action of reconstruction

The signs and local maps of §11 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §11 of `notes/rational-general.md` (WP7). The field isomorphism pulls back the valuation
rings and gives the common sign of all value scales. -/
theorem common_sign (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L)
    (a : Coordinate (C.π P)) (b : Coordinate P) :
    (C.π P).val = P.val.comap (τ : K →+* L) ∧
      ∀ c : ℚ, (∀ w, b.line ((C.atPair P).onValue w) = c * a.line w) →
        0 < c / r := by sorry

/-- §11 of `notes/rational-general.md` (WP7). The value equivalence is the rationalized action of
the field isomorphism multiplied by the common scale. -/
theorem value_action (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) :
    ∃! γ : G (C.π P) ≃ₗ[ℚ] G P,
      (∀ x : Kˣ, γ (vq (C.π P) (ratCls (x : K))) = vq P (ratCls (τ (x : K)))) ∧
      ∀ w, (C.atPair P).onValue w = r • γ w := by sorry

/-- §11 of `notes/rational-general.md` (WP7). The residue field isomorphism commutes with
reduction of regular elements. Both evaluations are zero at corresponding poles, and the
action on rational residue classes includes the common scale. -/
theorem residue_action (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) :
    ∃ e : κ (C.π P) ≃+* κ P, (∀ x : K, e (value (C.π P) x) = value P (τ x)) ∧
      ∀ w, (C.atPair P).onModPrincipal (residueIn (C.π P) w) =
        residueIn P (r • push (e : κ (C.π P) →+* κ P) w) := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral
