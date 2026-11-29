module

public import Mathlib.Data.ZMod.Basic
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

/-- Theorem F1 recovers the unique signed order match, all place degrees, constant size and genus.
The positive similarity factor must equal one.
Stage I, Lemmas 4–5 of `notes/heights-function-fields.md` (FF3). -/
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

example (u : PG (ZMod 2) (RatFunc (ZMod 2)) ≃* PG l L) [Finite l]
    (hL : IsFunctionField l L) (exL : IsIntegrallyClosedIn l L) {c : ℝ} (hc : 0 < c)
    (h : Scales (IsFunctionField.ratFunc (ZMod 2)) hL le_rfl le_rfl u c) : c = 1 :=
  (places_of_height (IsFunctionField.ratFunc _) hL (by infer_instance) exL u hc h).1

end MilnorAlgDep.Heights.FunctionField
