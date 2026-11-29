module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import MilnorAlgDep.TheoremA

/-!
# A generic ultrapower for a polynomial pair

This file is not in the blueprint. It constructs the ultrapowers used in the polynomial-pair
lemma and verifies the hypotheses of Blueprint Theorem A.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.PolynomialPair

open Filter MvPolynomial

variable {k l : Type*} [Field k] [Field l]

theorem finite_fiber (β : kˣ →* lˣ) (hβ : (β.ker : Set kˣ).Finite) (b : lˣ) :
    {a : kˣ | β a = b}.Finite := by
  by_cases h : ∃ a, β a = b
  · obtain ⟨a, ha⟩ := h
    refine Set.Finite.of_injOn (f := fun x ↦ x / a) (fun x hx ↦ ?_)
      (fun x y _ _ hxy ↦ div_left_injective hxy) hβ
    change β x = b at hx
    change β (x / a) = 1
    rw [map_div, hx, ha, div_self']
  · convert Set.finite_empty using 1
    ext x
    exact iff_false_intro fun hx ↦ h ⟨x, hx⟩

theorem infinite_unit_image [CharZero k] (β : kˣ →* lˣ)
    (hβ : (β.ker : Set kˣ).Finite) : (Set.range fun a ↦ (β a : l)).Infinite := by
  have hk : Infinite kˣ := by
    refine Infinite.of_injective (fun n : ℕ ↦ Units.mk0 ((n : k) + 1) ?_) ?_
    · exact_mod_cast Nat.succ_ne_zero n
    · intro n m h
      exact Nat.cast_injective (R := k) (add_right_cancel (congrArg Units.val h))
  intro h
  have h' : (Set.range β).Finite := by
    refine Set.Finite.of_injOn (f := Units.val) ?_ Units.val_injective.injOn h
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have : Finite kˣ := (β.finite_iff_finite_ker_range).2 ⟨hβ, h'⟩
  exact not_finite kˣ

theorem exists_eval_pair_ne_zero (β : kˣ →* lˣ)
    (hβ : (Set.range fun a ↦ (β a : l)).Infinite) {G : MvPolynomial (Fin 2) l}
    (hG : G ≠ 0) : ∃ ab : kˣ × kˣ, eval ![(β ab.1 : l), (β ab.2 : l)] G ≠ 0 := by
  by_contra! hz
  apply hG
  refine MvPolynomial.funext_set (fun _ ↦ Set.range fun a ↦ (β a : l)) (fun _ ↦ hβ)
    (q := 0) fun v hv ↦ ?_
  obtain ⟨a, ha⟩ := hv 0 (Set.mem_univ _)
  obtain ⟨b, hb⟩ := hv 1 (Set.mem_univ _)
  have he : v = ![(β a : l), (β b : l)] := by
    ext i
    fin_cases i <;> simp [ha, hb]
  rw [he, map_zero]
  exact hz (a, b)

theorem exists_generic_ultrafilter (β : kˣ →* lˣ)
    (hβ : (Set.range fun a ↦ (β a : l)).Infinite) :
    ∃ U : Ultrafilter (kˣ × kˣ), ∀ G : MvPolynomial (Fin 2) l, G ≠ 0 →
      ∀ᶠ ab in (U : Filter (kˣ × kˣ)), eval ![(β ab.1 : l), (β ab.2 : l)] G ≠ 0 := by
  classical
  let S (G : MvPolynomial (Fin 2) l) :=
    {ab : kˣ × kˣ | eval ![(β ab.1 : l), (β ab.2 : l)] G ≠ 0}
  let T := S '' {G | G ≠ 0}
  have hT (A : Finset (Set (kˣ × kˣ))) (hA : (A : Set _) ⊆ T) :
      (⋂₀ (A : Set (Set (kˣ × kˣ)))).Nonempty := by
    have hrep (s : A) : ∃ G : MvPolynomial (Fin 2) l, G ≠ 0 ∧ S G = s.val :=
      hA s.property
    choose G hG hs using hrep
    obtain ⟨ab, hab⟩ := exists_eval_pair_ne_zero β hβ
      (Finset.prod_ne_zero_iff.2 fun s _ ↦ hG s : (∏ s : A, G s) ≠ 0)
    rw [map_prod, Finset.prod_ne_zero_iff] at hab
    refine ⟨ab, Set.mem_sInter.2 fun s hsA ↦ ?_⟩
    have hm : ab ∈ S (G ⟨s, hsA⟩) := hab ⟨s, hsA⟩ (Finset.mem_univ _)
    rw [hs] at hm
    exact hm
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty T hT
  exact ⟨U, fun G hG ↦ hU ⟨G, hG, rfl⟩⟩

end MilnorAlgDep.Kronecker.PolynomialPair
