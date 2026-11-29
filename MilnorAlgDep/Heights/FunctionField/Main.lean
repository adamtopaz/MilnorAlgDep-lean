module

public import MilnorAlgDep.Heights.FunctionField.Lines
public import MilnorAlgDep.Heights.FunctionField.ProjectiveLift
public import MilnorAlgDep.Heights.FunctionField.Relative
public import MilnorAlgDep.Heights.FunctionField.StageI
public import MilnorAlgDep.Heights.Uniqueness
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv

/-!
# Integral Milnor reconstruction from the pole height

Theorem F2 and its converse in `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti MilnorKRel

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]
variable {H : Subgroup Kˣ} {J : Subgroup Lˣ}

/-- Orienting the degree-one action by a common sign gives a collineation and forces scale one.
Stage II, Lemmas 6–11 of `notes/heights-function-fields.md` (FF8). -/
theorem signed_lines [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃ (s : ℤˣ) (u : PG k K ≃* PG l L),
      (∀ x, u x = (degOneEquiv φ hφ x) ^ (s : ℤ)) ∧ Lines u := by sorry

/-- For the full-constant quotient, the graded map comes from a unique field map and sign.
Stage II, Lemmas 12 and 14 of `notes/heights-function-fields.md` (FF8). -/
theorem full_reconstruction [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

/-- Theorem F2 for arbitrary subgroups of constants, with scale one and a unique inducing pair.
Stage II, Lemmas 6–14 of `notes/heights-function-fields.md` (FF8). -/
theorem reconstruction [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (φ : MilnorKRel H ≃+* MilnorKRel J)
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL hH hJ (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

/-- A signed field isomorphism of pairs induces a graded height isometry.
Stage II, Lemma 14 of `notes/heights-function-fields.md` (FF8). -/
theorem inducing_isometry [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (g : (K ≃+* L) × ℤˣ)
    (hsub : J.comap (Units.map (g.1 : K →* L)) = H) :
    ∃ (φ : MilnorKRel H ≃+* MilnorKRel J) (hφ : IsGraded φ.toRingHom),
      Induces g φ ∧ Scales hK hL hH hJ (degOneEquiv φ hφ) 1 := by sorry

example (B : Subgroup kˣ) :
    B.map (Units.map (algebraMap k K : k →* K)) ≤ constUnits k K := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

example [Finite k] [Finite l] (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (⊥ : Subgroup Kˣ) ≃+* MilnorKRel (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toRingHom) (h : Scales hK hL bot_le bot_le (degOneEquiv φ hφ) 1) :
    ∃! g : (K ≃+* L) × ℤˣ, Induces g φ :=
  (reconstruction hK hL exK exL bot_le bot_le φ hφ zero_lt_one h).2

example [Finite k] [Finite l] (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) (h : Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) 1) :
    ∃! g : (K ≃+* L) × ℤˣ, Induces g φ :=
  (reconstruction hK hL exK exL le_rfl le_rfl φ hφ zero_lt_one h).2

end MilnorAlgDep.Heights.FunctionField
