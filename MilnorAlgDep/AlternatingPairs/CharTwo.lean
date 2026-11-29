module

public import MilnorAlgDep.AlternatingPairs.Main
public import MilnorAlgDep.AlternatingPairs.RigidElementsGeneral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The alternating pair theorem over every prime field

The prime-field map and pair forms discussed after Blueprint Theorem 11.4.
It treats
coefficients of characteristic 2 (Lean 3 `main_theorem_mul_setup.mk_rigid_pair_char_two` and
`main_theorem_mul_char_two` in `src/recover.lean` of `adamtopaz/lean-acl-pairs`) and assembles
the generalized map and pair forms over every prime field (Lean 3 `main_theorem_mul` and
`main_alternating_theorem_of_prime_field`). Topaz's published Theorem 3.1 is over `ℚ`.

Let `Ψ` be alternating with `Ψ(-1) = 0` over the prime coefficient field `𝔽₂`. The coefficients
of a linear dependence are `0` or `1`, so every `x ∉ T = ker Ψ` is `T`-rigid. Thus `(T, T)`
is a rigid pair. `T` need not be 2-saturated, and the general theorem of Arason–Elman–Jacob
(`RigidPair.exists_valuationSubring_of_sq`) gives `R` with `Rˣ ⊆ T ∪ t T`, so `Ψ(Rˣ) ⊆ {0, Ψ t}`.
No Key Claim is needed. The prime-field map form assumes `Ψ(-1) = 0`. This is automatic if
`2 ≠ 0` in the coefficient field or if the source field has characteristic two.

## Main results

* `MilnorAlgDep.AlternatingPairs.exists_valuationSubring_of_isAlternating_of_two_eq_zero`
* `MilnorAlgDep.AlternatingPairs.exists_valuationSubring_of_isAlternating_of_isPrimeField`
* `MilnorAlgDep.AlternatingPairs.IsAlternatingPair.exists_valuationSubring_of_isPrimeField`
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K Λ V : Type*} [Field K] [Field Λ] [AddCommGroup V] [Module Λ V]

/-- In a prime field with `2 = 0`, every element is `0` or `1` (Lean 3
`eq_zero_or_one_of_is_prime_field_of_two`). -/
theorem eq_zero_or_eq_one_of_two_eq_zero [IsPrimeField Λ] (h2 : (2 : Λ) = 0) (a : Λ) :
    a = 0 ∨ a = 1 := by
  have hcast (n : ℤ) : (n : Λ) = ((n % 2 : ℤ) : Λ) := by
    conv_lhs => rw [← Int.mul_ediv_add_emod n 2]
    push_cast
    rw [h2, zero_mul, zero_add]
  have h01 (n : ℤ) : (n : Λ) = 0 ∨ (n : Λ) = 1 := by
    rw [hcast n]
    rcases Int.emod_two_eq_zero_or_one n with h | h <;> rw [h] <;> simp
  obtain ⟨p, q, hq, rfl⟩ := IsPrimeField.exists_eq_intCast_div a
  have hq1 : (q : Λ) = 1 := (h01 q).resolve_left hq
  rw [hq1, div_one]
  exact h01 p

/-- **The alternating pair theorem, map form, in characteristic 2** (Lean 3
`main_theorem_mul_char_two`): over a prime field with `2 = 0`, if `Ψ` is alternating and
`Ψ(-1) = 0`, there is a valuation ring `R` such that `Ψ` kills `1 + 𝔪_R` and the `Λ`-span of
`Ψ(Rˣ)` has dimension at most one. -/
theorem exists_valuationSubring_of_isAlternating_of_two_eq_zero [IsPrimeField Λ]
    (h2 : (2 : Λ) = 0) {Ψ : Additive Kˣ →+ V} (hΨ : IsAlternating Λ Ψ)
    (hneg : Ψ (.ofMul (-1)) = 0) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w := by
  set T : Set K := {x | x ≠ 0 ∧ toFun Ψ x = 0}
  have hT : IsMulSubgroup T :=
    { zero_notMem := fun h ↦ h.1 rfl
      one_mem := ⟨one_ne_zero, toFun_one Ψ⟩
      mul_mem := fun hx hy ↦ ⟨mul_ne_zero hx.1 hy.1, by
        rw [toFun_mul Ψ hx.1 hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem := fun hx ↦ ⟨inv_ne_zero hx.1, by rw [toFun_inv Ψ hx.1, hx.2, neg_zero]⟩ }
  have hneg_eq (v : V) : -v = v := by
    have : (2 : Λ) • v = 0 := by rw [h2, zero_smul]
    rw [two_smul] at this
    exact neg_eq_of_add_eq_zero_left this
  have rp : RigidPair T T :=
    { isMulSubgroup_T := hT
      isMulSubgroup_H := hT
      subset := subset_rfl
      neg_one_mem := ⟨neg_ne_zero.2 one_ne_zero, by rw [toFun_neg Ψ hneg, toFun_one]⟩
      rigid := fun x hx0 hxT ↦ by
        set u := Units.mk0 x hx0
        have hux : toFun Ψ x = Ψ (.ofMul u) := toFun_of_ne_zero Ψ hx0
        have hu0 : Ψ (.ofMul u) ≠ 0 := fun h ↦ hxT ⟨hx0, by rw [hux, h]⟩
        have h1x : 1 + x ≠ 0 := by
          intro h
          apply hxT
          rw [show x = -1 by linear_combination h]
          exact ⟨neg_ne_zero.2 one_ne_zero, by rw [toFun_neg Ψ hneg, toFun_one]⟩
        set y := Units.mk0 (1 + x) h1x
        have hdep := hΨ (-u) y (by simp [u, y])
        have hnu : Ψ (.ofMul (-u)) = Ψ (.ofMul u) := by
          rw [← neg_one_mul, ofMul_mul, map_add, hneg, zero_add]
        rw [hnu, LinearIndependent.pair_iff] at hdep
        push Not at hdep
        obtain ⟨s, t, hst, hne⟩ := hdep
        have hyx : toFun Ψ (1 + x) = Ψ (.ofMul y) := toFun_of_ne_zero Ψ h1x
        rcases eq_zero_or_eq_one_of_two_eq_zero h2 t with rfl | rfl
        · rcases eq_zero_or_eq_one_of_two_eq_zero h2 s with rfl | rfl
          · exact absurd rfl (hne rfl)
          · rw [one_smul, zero_smul, add_zero] at hst
            exact absurd hst hu0
        · rcases eq_zero_or_eq_one_of_two_eq_zero h2 s with rfl | rfl
          · rw [zero_smul, one_smul, zero_add] at hst
            exact Or.inl ⟨h1x, by rw [hyx, hst]⟩
          · rw [one_smul, one_smul] at hst
            have hyu : Ψ (.ofMul y) = Ψ (.ofMul u) := by
              rw [eq_neg_of_add_eq_zero_right hst, hneg_eq]
            right
            have e : 1 + x⁻¹ = (1 + x) / x := by field_simp; ring
            refine ⟨by rw [e]; exact div_ne_zero h1x hx0, ?_⟩
            rw [e, toFun_div Ψ h1x hx0, hyx, hux, hyu, sub_self] }
  obtain ⟨t, ht0, -, R, hRU, hRP⟩ := rp.exists_valuationSubring_of_sq
  refine ⟨R, fun x hx ↦ ?_, toFun Ψ t, fun x hx ↦ ?_⟩
  · have := (hRP x hx).2
    rwa [toFun_coe] at this
  · rcases hRU x hx with h | h
    · rw [← toFun_coe, h.2]
      exact zero_mem _
    · have := h.2
      rw [toFun_mul Ψ x.ne_zero (inv_ne_zero ht0), toFun_inv Ψ ht0, toFun_coe,
        add_neg_eq_zero] at this
      rw [this]
      exact Submodule.mem_span_singleton_self _

/-- **The alternating pair theorem, map form, over every prime field** (Lean 3
`main_theorem_mul`): if `Λ` is a prime field (`ℚ` or `ZMod p`, including `p = 2`) and `Ψ` is
alternating with `Ψ(-1) = 0`, there is a valuation ring `R` such that `Ψ` kills `1 + 𝔪_R` and the
`Λ`-span of `Ψ(Rˣ)` has dimension at most one. -/
theorem exists_valuationSubring_of_isAlternating_of_isPrimeField [IsPrimeField Λ]
    {Ψ : Additive Kˣ →+ V} (hΨ : IsAlternating Λ Ψ) (hneg : Ψ (.ofMul (-1)) = 0) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w := by
  by_cases h2 : (2 : Λ) = 0
  · exact exists_valuationSubring_of_isAlternating_of_two_eq_zero h2 hΨ hneg
  · exact exists_valuationSubring_of_isAlternating h2 keyClaim_of_isPrimeField hΨ

/-- **The alternating pair theorem, pair form, over every prime field** (Lean 3
`main_alternating_theorem_of_prime_field` for `D = ⟨f, g⟩`): if `f, g` are an alternating pair
with values in a prime field and `f(-1) = g(-1) = 0`, there is a valuation ring `R` such that
`f, g` kill `1 + 𝔪_R` and `a f + b g` kills `Rˣ` for some coefficients
`(a, b) ≠ (0, 0)`. -/
theorem IsAlternatingPair.exists_valuationSubring_of_isPrimeField [IsPrimeField Λ]
    {f g : Additive Kˣ →+ Λ} (h : IsAlternatingPair f g) (hf : f (.ofMul (-1)) = 0)
    (hg : g (.ofMul (-1)) = 0) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0 ∧ g (.ofMul x) = 0) ∧
      ∃ a b : Λ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ R.unitGroup, a * f (.ofMul x) + b * g (.ofMul x) = 0 := by
  obtain ⟨R, h1, w, hU⟩ := exists_valuationSubring_of_isAlternating_of_isPrimeField
    ((isAlternating_prod_iff f g).2 h) (by simp [hf, hg])
  refine ⟨R, fun x hx ↦ ?_, exists_linear_combination_eq_zero hU⟩
  have := h1 x hx
  simp only [AddMonoidHom.prod_apply, Prod.mk_eq_zero] at this
  exact this

end MilnorAlgDep.AlternatingPairs
