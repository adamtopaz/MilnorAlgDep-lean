module

public import MilnorAlgDep.Heights.FunctionField.Counts
public import MilnorAlgDep.Heights.FunctionField.Places
public import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# The function-field places theorem

Theorem F1 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Theorem F1 of `notes/heights-function-fields.md`. For one-variable function fields over
their exact finite constant fields, an isomorphism of the multiplicative groups modulo all
constants that scales the pole-degree height by a positive factor determines exactly one pair
of a place bijection and a common sign matching the normalized orders of every class. Matched
place degrees, constant-field sizes and genera agree, and the factor is one. -/
theorem places_of_height [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) {c : ℝ} (hc : 0 < c) (h : Scales hK hL le_rfl le_rfl u c) :
    c = 1 ∧ Nat.card k = Nat.card l ∧ genus k K = genus l L ∧
      ∃ a : Action k K l L, (∀ b, Orders u b ↔ b = a) ∧
        ∀ P, (a.1 P).degree = P.degree := by
  obtain ⟨a, ha, hscale⟩ :=
    scaled_places hK hL exK exL (principalMultiples hK) (principalMultiples hL) u hc h
  obtain ⟨hq, hg, hd⟩ := count_invariants hK hL
    (exists_forall_dim_eq_degree_add_one_sub_genus hK exK)
    (exists_forall_dim_eq_degree_add_one_sub_genus hL exL) u a ((ha a).mpr rfl)
  obtain ⟨P⟩ := Place.nonempty hK
  have hP : (0 : ℝ) < P.degree := by exact_mod_cast P.one_le_degree_of_isFunctionField hK
  refine ⟨mul_right_cancel₀ hP.ne' ?_, hq, hg, a, ha, hd⟩
  rw [one_mul, ← hscale P, hd P]

/-- For one-variable function fields over exact finite constants, a pole-height isometry of
the full-constant unit quotients determines a unique signed match of the normalized orders. -/
theorem places_of_height_preserving [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (h : Scales hK hL le_rfl le_rfl u 1) :
    ∃! a : Action k K l L, Orders u a := by
  obtain ⟨_, _, _, a, ha, _⟩ := places_of_height hK hL exK exL u zero_lt_one h
  exact ⟨a, (ha a).mpr rfl, fun b ↦ (ha b).mp⟩

/-- Rational function fields over finite fields of different sizes admit no positive
pole-height similarity between their full-constant unit quotients. -/
theorem ratFunc_no_scales_of_card_ne [Finite k] [Finite l] (hne : Nat.card k ≠ Nat.card l)
    (u : PG k (RatFunc k) ≃* PG l (RatFunc l)) {c : ℝ} (hc : 0 < c) :
    ¬ Scales (IsFunctionField.ratFunc k) (IsFunctionField.ratFunc l) le_rfl le_rfl u c := by
  intro h
  exact hne (places_of_height _ _ (by infer_instance) (by infer_instance) u hc h).2.1

end MilnorAlgDep.Heights.FunctionField
