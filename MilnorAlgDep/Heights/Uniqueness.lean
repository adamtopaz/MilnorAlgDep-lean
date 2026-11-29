module

public import MilnorAlgDep.Heights.Relative

/-!
# Uniqueness of induction

Uniqueness of the signed field isomorphism (Lemma 13 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField MilnorKRel

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

namespace Uniqueness

omit [NumberField K] [NumberField L] in
/-- A signed inducing pair sends a degree-one generator to the corresponding signed class. -/
theorem induces_ι {φ : MilnorKRel H ≃+* MilnorKRel H'} {g : (K ≃+* L) × ℤˣ}
    (hg : Induces g φ) (x : Kˣ) :
    φ (ι H (.ofMul (x : Kˣ ⧸ H))) =
      ι H' (.ofMul (((Units.map ((g.1 : K →+* L) : K →* L) x ^ (g.2 : ℤ)) : Lˣ) : Lˣ ⧸ H')) := by
  obtain ⟨τ, s⟩ := g
  obtain ⟨h, hφ⟩ := hg
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [ite_eq_left rfl] at hφ
    rw [hφ]
    simpa only [Units.val_one, zpow_one] using mapEquiv_ι τ h x
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    rw [ite_eq_right hne] at hφ
    rw [hφ]
    simpa only [Units.val_neg, Units.val_one, zpow_neg_one] using trans_negDeg_mapEquiv_ι τ h x

/-- The classes of two and its reciprocal differ modulo any subgroup of roots of unity in a
number field. -/
private theorem two_ne_inv (hH' : H' ≤ Mu L) :
    let t := Units.mk0 (2 : L) two_ne_zero
    (t : Lˣ ⧸ H') ≠ ((t⁻¹ : Lˣ) : Lˣ ⧸ H') := by
  dsimp only
  intro h
  have ht := hH' (QuotientGroup.eq_iff_div_mem.mp h)
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp ht
  have hpow := congrArg (fun u : Lˣ ↦ (u : L)) hp
  have he : (↑((Units.mk0 (2 : L) two_ne_zero) /
      (Units.mk0 (2 : L) two_ne_zero)⁻¹) : L) = (4 : ℕ) := by
    norm_num [Units.val_div_eq_div_val]
  rw [Units.val_pow_eq_pow_val, Units.val_one] at hpow
  rw [he, ← Nat.cast_pow, ← Nat.cast_one (R := L), Nat.cast_inj] at hpow
  exact (one_lt_pow₀ (by decide : (1 : ℕ) < 4) hn.ne').ne' hpow

/-- Two field isomorphisms agreeing on field units modulo a target root subgroup coincide. -/
private theorem eq_of_mk_eq (hH' : H' ≤ Mu L) {τ ν : K ≃+* L}
    (h : ∀ x : Kˣ, ((Units.map ((τ : K →+* L) : K →* L) x : Lˣ) : Lˣ ⧸ H') =
      ((Units.map ((ν : K →+* L) : K →* L) x : Lˣ) : Lˣ ⧸ H')) : τ = ν := by
  let : Finite (Mu L) := Relative.finite_roots L
  let m := Nat.card (Mu L)
  have hm : 0 < m := Nat.card_pos
  have hp (x : K) : τ x ^ m = ν x ^ m := by
    by_cases hx : x = 0
    · simp [hx]
    let u := Units.mk0 x hx
    have hr : Units.map ((τ : K →+* L) : K →* L) u / Units.map ((ν : K →+* L) : K →* L) u ∈ Mu L :=
      hH' (QuotientGroup.eq_iff_div_mem.mp (h u))
    have hpow := congrArg (fun a : Mu L ↦ ((a.val : Lˣ) : L))
      (pow_card_eq_one' (x := (⟨_, hr⟩ : Mu L)))
    rw [Subgroup.coe_pow, Subgroup.coe_one, Units.val_pow_eq_pow_val,
      Units.val_one, Units.val_div_eq_div_val] at hpow
    change (τ x / ν x) ^ m = 1 at hpow
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (by simp [hx]))] at hpow
  ext x
  open Polynomial in
  have hpoly : (X + C (τ x)) ^ m = (X + C (ν x)) ^ m := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := L))).mono ?_
    rintro _ ⟨n, rfl⟩
    simpa [add_comm] using hp (x + n)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hcoeff := congrArg (fun p : Polynomial L ↦ p.coeff k) hpoly
  have he : τ x * (m : L) = ν x * (m : L) := by
    rw [hk] at hcoeff ⊢
    simpa [Polynomial.coeff_X_add_C_pow, Nat.add_sub_cancel_left, Nat.choose_succ_self_right]
      using hcoeff
  exact mul_right_cancel₀ (mod_cast hm.ne' : (m : L) ≠ 0) he

end Uniqueness

open Uniqueness in
/-- For number fields, if the target subgroup lies in the roots of unity, any two signed
field isomorphisms inducing the same relative Milnor ring isomorphism agree.
Part of Lemma 13 of `notes/heights.md` (package W8). -/
theorem unique_inducing {φ : MilnorKRel H ≃+* MilnorKRel H'} (hH' : H' ≤ Mu L)
    {a b : (K ≃+* L) × ℤˣ} (ha : Induces a φ) (hb : Induces b φ) : a = b := by
  have h (x : Kˣ) :
      ((Units.map ((a.1 : K →+* L) : K →* L) x ^ (a.2 : ℤ) : Lˣ) : Lˣ ⧸ H') =
        ((Units.map ((b.1 : K →+* L) : K →* L) x ^ (b.2 : ℤ) : Lˣ) : Lˣ ⧸ H') :=
    Additive.ofMul.injective (ι_inj.mp ((induces_ι ha x).symm.trans (induces_ι hb x)))
  have hs : a.2 = b.2 := by
    let t := Units.mk0 (2 : K) two_ne_zero
    let t' := Units.mk0 (2 : L) two_ne_zero
    have ht (τ : K ≃+* L) : Units.map ((τ : K →+* L) : K →* L) t = t' := Units.ext (map_ofNat τ 2)
    have htwo := h t
    rw [ht a.1, ht b.1] at htwo
    rcases Int.units_eq_one_or a.2 with ea | ea <;>
      rcases Int.units_eq_one_or b.2 with eb | eb
    · exact ea.trans eb.symm
    · exact False.elim (two_ne_inv hH' (by simpa [ea, eb] using htwo))
    · exact False.elim (two_ne_inv hH' (by simpa [ea, eb] using htwo.symm))
    · exact ea.trans eb.symm
  refine Prod.ext (eq_of_mk_eq hH' fun x ↦ ?_) hs
  have hx := h x
  rw [hs] at hx
  rcases Int.units_eq_one_or b.2 with hb' | hb'
  · simpa [hb'] using hx
  · exact inv_injective (by simpa [hb', QuotientGroup.mk_inv] using hx)

end MilnorAlgDep.Heights
