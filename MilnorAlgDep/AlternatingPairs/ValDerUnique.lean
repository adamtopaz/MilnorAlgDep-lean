module

public import MilnorAlgDep.AlternatingPairs.ValDer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Uniqueness in the valuation-or-derivation theorem

This file belongs to the valuation-or-derivation theorem (generalizing Theorem 3.1 of
A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, and Step B of Blueprint
Theorem A), **not** to the blueprint. It formalizes notes R9, §3.3, case (II).

## Main results

* `ValDer.le_of_forall_principalUnitGroup`: if a logarithmic derivation of a valuation `D` has
  residual rank `≥ 2`, its valuation ring is the least valuation ring whose principal units are
  killed by `D.dlog` (every such ring contains `D.R`).
* `ValDer.ext_of_dlog_eq`: a logarithmic derivation of a valuation of residual rank `≥ 2` is
  determined by its `dlog`: valuation ring, place and derivation are unique.
* `ValDer.τ_div_τ_sub_one_smul`: the place is recovered from the multiplier:
  `dlog (1 - x) = (τ x / (τ x - 1)) • dlog x` whenever `dlog x ≠ 0`.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open Submodule

variable {K E Ω : Type*} [Field K] [Field E] [AddCommGroup Ω] [Module E Ω]

namespace ValDer

variable (D : ValDer K E Ω)

/-- `(1 - τ x) • dlog (1 - x) = -(τ x • dlog x)` for `x ∈ R` (from `δ (1 - x) = -δ x`). -/
lemma one_sub_τ_smul (x : D.R) :
    (1 - D.τ x) • toFun D.dlog (1 - (x : K)) = -(D.τ x • toFun D.dlog x) := by
  have h := D.δ_one_sub x
  rw [D.δ_eq, D.δ_eq, map_sub, map_one, AddSubgroupClass.coe_sub, OneMemClass.coe_one] at h
  exact h

/-- The place is recovered from the multiplier (R9 §3.3 (ii)): if `dlog x ≠ 0` for `x ∈ R`, then
`τ x ≠ 1` and `dlog (1 - x) = (τ x / (τ x - 1)) • dlog x`. -/
theorem τ_div_τ_sub_one_smul (x : D.R) (hx : toFun D.dlog (x : K) ≠ 0) :
    D.τ x ≠ 1 ∧ toFun D.dlog (1 - (x : K)) = (D.τ x / (D.τ x - 1)) • toFun D.dlog x := by
  have h := D.one_sub_τ_smul x
  have h1 : D.τ x ≠ 1 := by
    intro h1
    rw [h1, sub_self, zero_smul, one_smul, eq_comm, neg_eq_zero] at h
    exact hx h
  refine ⟨h1, ?_⟩
  have h1' : D.τ x - 1 ≠ 0 := sub_ne_zero.2 h1
  rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ h1']
  linear_combination (norm := module) -h

/-- Let `D` have residual rank `≥ 2` and `dlog (-1) = 0`, and let `R'` be a valuation ring whose
principal units are killed by `dlog`. If `x ∈ 𝔪_{R'}` and `dlog x ≠ 0`, then `x ∈ 𝔪_R`. -/
lemma mem_nonunits_of_mem_nonunits (hneg : D.dlog (.ofMul (-1)) = 0) (R' : ValuationSubring K)
    (h' : ∀ u ∈ R'.principalUnitGroup, D.dlog (.ofMul u) = 0) {x : Kˣ}
    (hx : (x : K) ∈ R'.nonunits) (hdx : D.dlog (.ofMul x) ≠ 0) : (x : K) ∈ D.R.nonunits := by
  have hx' : R'.valuation (x : K) < 1 := (R'.mem_nonunits_iff).1 hx
  have h1x : (1 : K) - x ≠ 0 := by
    intro h
    rw [show (x : K) = 1 by linear_combination -h, map_one] at hx'
    exact lt_irrefl _ hx'
  set y : Kˣ := Units.mk0 _ h1x
  have hy : y ∈ R'.principalUnitGroup := by
    rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mk0, sub_sub_cancel_left,
      Valuation.map_neg]
    exact hx'
  have hdy := h' y hy
  rw [ValuationSubring.mem_nonunits_iff]
  by_contra hge
  push Not at hge
  rcases hge.lt_or_eq with hgt | heq
  · -- `x⁻¹ ∈ 𝔪_R`, `1 - x = -x (1 - x⁻¹)`
    have hinv : D.R.valuation (x : K)⁻¹ < 1 := by
      rw [map_inv₀]
      exact inv_lt_one_of_one_lt₀ hgt
    have h1x' : (1 : K) - (x : K)⁻¹ ≠ 0 := by
      intro h
      rw [show (x : K)⁻¹ = 1 by linear_combination -h, map_one] at hinv
      exact lt_irrefl _ hinv
    set z : Kˣ := Units.mk0 _ h1x'
    have hz : z ∈ D.R.principalUnitGroup := by
      rw [ValuationSubring.mem_principalUnitGroup_iff, Units.val_mk0, sub_sub_cancel_left,
        Valuation.map_neg]
      exact hinv
    have hyz : y = -1 * x * z := Units.ext (by
      simp only [y, z, Units.val_mul, Units.val_neg, Units.val_one, Units.val_mk0]
      field_simp
      ring)
    have := congrArg (fun u : Kˣ ↦ D.dlog (.ofMul u)) hyz
    simp only [ofMul_mul, map_add, hneg, D.dlog_eq_zero_of_mem_principalUnitGroup hz, hdy,
      zero_add, add_zero] at this
    exact hdx this.symm
  · -- `x` is a unit of `R`
    have hxU : x ∈ D.R.unitGroup := heq.symm
    set x' : D.R := ⟨x, mem_of_mem_unitGroup hxU⟩
    have h := D.one_sub_τ_smul x'
    have hy' : toFun D.dlog (1 - (x : K)) = 0 := by
      rw [toFun_of_ne_zero _ h1x]
      exact hdy
    rw [hy', smul_zero, eq_comm, neg_eq_zero, toFun_coe] at h
    exact (smul_eq_zero.1 h).elim (D.τ_ne_zero_of_mem_unitGroup hxU) hdx

/-- **Uniqueness in the valuation-or-derivation theorem, the valuation ring** (R9 §3.3 (i)): if
`D` has residual rank `≥ 2` (and `dlog (-1) = 0`), then every valuation ring `R'` whose principal
units are killed by `D.dlog` contains `D.R`. So `D.R` is the least such ring. -/
theorem le_of_forall_principalUnitGroup (hneg : D.dlog (.ofMul (-1)) = 0)
    (hD : D.ResidualRankTwo) (R' : ValuationSubring K)
    (h' : ∀ u ∈ R'.principalUnitGroup, D.dlog (.ofMul u) = 0) : D.R ≤ R' := by
  rw [← ValuationSubring.nonunits_le_nonunits]
  intro x hx
  obtain ⟨y, hyU, _, _, hlin⟩ := hD
  have hdy : D.dlog (.ofMul y) ≠ 0 := hlin.ne_zero 0
  have hyR' : y ∈ R'.unitGroup :=
    (D.isNonrigid_of_mem_unitGroup hneg hyU hdy).mem_unitGroup R' h'
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem _
  set xu : Kˣ := Units.mk0 x hx0
  by_cases hdx : D.dlog (.ofMul xu) = 0
  · have hxy : ((xu * y : Kˣ) : K) ∈ R'.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff, Units.val_mul, map_mul,
        (ValuationSubring.mem_unitGroup_iff _ _).1 hyR', mul_one]
      exact (R'.mem_nonunits_iff).1 hx
    have hdxy : D.dlog (.ofMul (xu * y)) ≠ 0 := by
      rwa [ofMul_mul, map_add, hdx, zero_add]
    have := (D.R.mem_nonunits_iff).1 (D.mem_nonunits_of_mem_nonunits hneg R' h' hxy hdxy)
    rw [Units.val_mul, map_mul, (ValuationSubring.mem_unitGroup_iff _ _).1 hyU, mul_one] at this
    exact (D.R.mem_nonunits_iff).2 this
  · exact D.mem_nonunits_of_mem_nonunits hneg R' h' hx hdx

/-- The place is determined by `dlog`: if `D, D'` have the same valuation ring and the same
`dlog`, and `D` has residual rank `≥ 2`, then `τ = τ'`. -/
theorem τ_eq_of_dlog_eq {D' : ValDer K E Ω} (hR : D.R = D'.R) (h : D.dlog = D'.dlog)
    (hD : D.ResidualRankTwo) (x : K) (hx : x ∈ D.R) :
    D.τ ⟨x, hx⟩ = D'.τ ⟨x, hR ▸ hx⟩ := by
  have key (x : K) (hx : x ∈ D.R) (hdx : toFun D.dlog x ≠ 0) :
      D.τ ⟨x, hx⟩ = D'.τ ⟨x, hR ▸ hx⟩ := by
    obtain ⟨h₁, e₁⟩ := D.τ_div_τ_sub_one_smul ⟨x, hx⟩ hdx
    obtain ⟨h₁', e₁'⟩ := D'.τ_div_τ_sub_one_smul ⟨x, hR ▸ hx⟩ (by rwa [← h])
    simp only at e₁ e₁'
    rw [← h, e₁] at e₁'
    have e := (smul_left_inj hdx).1 e₁'
    rw [div_eq_div_iff (sub_ne_zero.2 h₁) (sub_ne_zero.2 h₁')] at e
    linear_combination -e
  by_cases hdx : toFun D.dlog x = 0
  · rcases eq_or_ne x 0 with rfl | hx0
    · have h0 : (⟨0, hx⟩ : D.R) = 0 := rfl
      have h0' : (⟨0, hR ▸ hx⟩ : D'.R) = 0 := rfl
      rw [h0, h0', map_zero, map_zero]
    obtain ⟨y, hyU, _, _, hlin⟩ := hD
    have hdy : D.dlog (.ofMul y) ≠ 0 := hlin.ne_zero 0
    have hyD := mem_of_mem_unitGroup hyU
    have hxy : x * y ∈ D.R := mul_mem hx hyD
    have e := key (x * y) hxy (by rwa [toFun_mul _ hx0 y.ne_zero, hdx, zero_add, toFun_coe])
    have ey := key y hyD (by rwa [toFun_coe])
    have hm : (⟨x * y, hxy⟩ : D.R) = ⟨x, hx⟩ * ⟨y, hyD⟩ := rfl
    have hm' : (⟨x * y, hR ▸ hxy⟩ : D'.R) = ⟨x, hR ▸ hx⟩ * ⟨y, hR ▸ hyD⟩ := rfl
    rw [hm, hm', map_mul, map_mul, ey] at e
    exact mul_right_cancel₀ (ey ▸ D.τ_ne_zero_of_mem_unitGroup hyU) e
  · exact key x hx hdx

/-- **Uniqueness in the valuation-or-derivation theorem** (R9 §3.3 (ii)): a logarithmic
derivation of a valuation of residual rank `≥ 2` (with `dlog (-1) = 0`) is determined by its
`dlog`: two such with the same `dlog` have the same valuation ring, the same place and the same
derivation. -/
theorem ext_of_dlog_eq {D D' : ValDer K E Ω} (hneg : D.dlog (.ofMul (-1)) = 0)
    (h : D.dlog = D'.dlog) (hD : D.ResidualRankTwo) (hD' : D'.ResidualRankTwo) : D = D' := by
  have hneg' : D'.dlog (.ofMul (-1)) = 0 := h ▸ hneg
  have hR : D.R = D'.R := le_antisymm
    (D.le_of_forall_principalUnitGroup hneg hD D'.R fun u hu ↦
      h ▸ D'.dlog_eq_zero_of_mem_principalUnitGroup hu)
    (D'.le_of_forall_principalUnitGroup hneg' hD' D.R fun u hu ↦
      h.symm ▸ D.dlog_eq_zero_of_mem_principalUnitGroup hu)
  have hτ := D.τ_eq_of_dlog_eq hR h hD
  obtain ⟨R, τ, hker, dlog, δ, hδ⟩ := D
  obtain ⟨R', τ', hker', dlog', δ', hδ'⟩ := D'
  simp only at hR h hτ
  subst hR h
  have hτ' : τ = τ' := RingHom.ext fun x ↦ hτ x x.property
  subst hτ'
  have hδ'' : δ = δ' := AddMonoidHom.ext fun x ↦ by rw [hδ, hδ']
  subst hδ''
  rfl

end ValDer

/-- **The valuation-or-derivation theorem, case (II), with uniqueness**: for `2 ≠ 0` in `E`, an
alternating `Δ` with two non-rigid elements with independent images is the `dlog` of a unique
logarithmic derivation of a valuation of residual rank `≥ 2`. -/
theorem existsUnique_valDer_of_isAlternating (h2 : (2 : E) ≠ 0) {Δ : Additive Kˣ →+ Ω}
    (hΔ : IsAlternating E Δ) (hII : TransverseNonrigid E Δ) :
    ∃! D : ValDer K E Ω, D.dlog = Δ ∧ D.ResidualRankTwo := by
  obtain ⟨D, hD, hD2⟩ := exists_valDer_of_isAlternating h2 hΔ hII
  refine ⟨D, ⟨hD, hD2⟩, fun D' ⟨hD', hD'2⟩ ↦ ?_⟩
  exact (ValDer.ext_of_dlog_eq (hD ▸ map_neg_one_eq_zero h2 Δ) (hD.trans hD'.symm) hD2 hD'2).symm

end MilnorAlgDep.AlternatingPairs
