module

public import MilnorAlgDep.Heights.Residues
public import MilnorAlgDep.Heights.TameUnits

/-!
# Descent to smaller root subgroups

Passage to full-root quotients and removal of the residual twist (Lemma 12 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open MilnorKRel

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- A graded isomorphism modulo root subgroups descends to the full-root quotients with the same
action on representatives. Part of Lemma 12 of `notes/heights.md` (package W8). -/
theorem quotient_roots (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) :
    ∃ (f : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L)) (hf : IsGraded f.toRingHom),
      ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ H') →
        degOneEquiv f hf (x : G K) = (y : G L) := by sorry

/-- Given a field isomorphism and an isomorphism of degree-one quotient groups, the field
isomorphism identifies the root subgroups. Part of Lemma 12 of `notes/heights.md` (package W8). -/
theorem subgroups_match (τ : K ≃+* L) (u : Kˣ ⧸ H ≃* Lˣ ⧸ H')
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : H'.comap (Units.map (τ : K →* L)) = H := by sorry

/-- A graded automorphism modulo a root subgroup is the identity if its degree-one action is the
identity modulo all roots. Part of Lemma 12 of `notes/heights.md` (package W8). -/
theorem relative_no_twist (φ : MilnorKRel H ≃+* MilnorKRel H)
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K)
    (h : ∀ x y : Kˣ, degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) → y / x ∈ Mu K) :
    φ = RingEquiv.refl _ := by sorry

end MilnorAlgDep.Heights
