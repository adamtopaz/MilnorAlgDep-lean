module

public import MilnorAlgDep.Milnor.Tame

/-!
# The tame symbol on Milnor rings modulo a subgroup of units

The tame symbol modulo a subgroup used in Blueprint Theorem 11.12. This generalizes the relative
tame symbol of `MilnorAlgDep.Milnor.Tame`
(Blueprint Lemma 7.1 and the proof of Lemma 7.2(a)) from `𝒦_*(L|l) = MilnorKQ (constUnits l L)`
to `MilnorKQ H` for an arbitrary subgroup `H` of the unit group of a valuation ring `A` of `L`; it
is used for the reconstruction theorems modulo an arbitrary subgroup of constants
(`MilnorAlgDep.Milnor.General.TheoremC`).

Let `κ` be the residue field of `A` and `H̄ ≤ κˣ` the image of `H` (`Tame.resSub A H`).

## Main definitions

* `Tame.valSub A hH : VOf H →ₗ[ℚ] Γ_{v,ℚ}`, the valuation, and
  `Tame.unitPartSub A hH : VOf H →ₗ[ℚ] VOf H̄`, the unit part `𝔲` followed by `κ^×_ℚ → VOf H̄`,
  which factors through `VOf H` because `H` consists of units.
* `tameSymbolSub A hH : MilnorKQ H →ₗ[ℚ] Γ_{v,ℚ} ⊗[ℚ] VOf H̄`, with
  `T (ι α * ι β) = v(α) ⊗ 𝔲(β) - v(β) ⊗ 𝔲(α)` (`tameSymbolSub_ι_mul_ι`).

## Main statements

For a subfield `l ⊆ L` on which the valuation is trivial and `H ≤ lˣ`, and `χ ∈ VOf H` whose
image in `V_{L|l}` vanishes (so `N • χ = [c]` with `c` algebraic over `l`):

* `Tame.valSub_eq_zero_of_proj_eq_zero`: `v(χ) = 0`;
* `Tame.eq_zero_of_unitPartSub_eq_zero`: `𝔲(χ) = 0` implies `χ = 0` (the residue map is injective
  on the elements algebraic over `l`, so `c̄ ^ n ∈ H̄` forces `c ^ n ∈ H`).
-/

@[expose] public section

namespace MilnorAlgDep

open TensorProduct IsLocalRing VOf MilnorKQ

variable {L : Type*} [Field L]

namespace Tame

variable (A : ValuationSubring L)

variable (H : Subgroup Lˣ) in
/-- The image `H̄ ≤ κˣ` of `H ∩ A.unitGroup` in the units of the residue field. -/
noncomputable def resSub : Subgroup (ResidueField A)ˣ :=
  (H.subgroupOf A.unitGroup).map A.unitGroupToResidueFieldUnits

variable {H : Subgroup Lˣ}

theorem mem_resSub {h : Lˣ} (hh : h ∈ H) (hu : h ∈ A.unitGroup) :
    A.unitGroupToResidueFieldUnits ⟨h, hu⟩ ∈ resSub A H :=
  Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 hh)

variable (hH : H ≤ A.unitGroup)

/-- The valuation `v : VOf H → Γ_{v,ℚ}`, `[b] ↦ v(b)`, for `H ≤ A.unitGroup`. -/
noncomputable def valSub : VOf H →ₗ[ℚ] VOf A.unitGroup :=
  VOf.proj hH

@[simp]
theorem valSub_cls (b : Lˣ) : valSub A hH (cls H (.ofMul b)) = cls A.unitGroup (.ofMul b) :=
  proj_cls _ b

theorem valSub_proj (α : VOf (⊥ : Subgroup Lˣ)) :
    valSub A hH (VOf.proj bot_le α) = val A α := by
  have h : valSub A hH ∘ₗ VOf.proj bot_le = val A :=
    linearMap_ext fun b ↦ by rw [LinearMap.comp_apply, proj_cls, valSub_cls, val_cls]
  exact LinearMap.congr_fun h α

include hH in
theorem unitPart_cls_mem_ker_resSub {a : Lˣ} (ha : a ∈ H) :
    VOf.proj (bot_le : ⊥ ≤ resSub A H) (unitPart A (cls ⊥ (.ofMul a))) = 0 := by
  rw [unitPart_cls_of_mem A (hH ha), proj_cls]
  exact cls_eq_zero_of_mem (mem_resSub A ha (hH ha))

/-- The unit part on `VOf H`: `𝔲` followed by the projection `κ^×_ℚ → VOf H̄`, which factors
through `VOf H` (`unitPartSub_proj`). -/
noncomputable def unitPartSub : VOf H →ₗ[ℚ] VOf (resSub A H) :=
  VOf.lift ((VOf.proj bot_le ∘ₗ unitPart A).toAddMonoidHom.comp (cls ⊥))
    fun _ ha ↦ unitPart_cls_mem_ker_resSub A hH ha

theorem unitPartSub_cls (a : Lˣ) :
    unitPartSub A hH (cls H (.ofMul a)) = VOf.proj bot_le (unitPart A (cls ⊥ (.ofMul a))) :=
  lift_cls _ _ a

theorem unitPartSub_proj (α : VOf (⊥ : Subgroup Lˣ)) :
    unitPartSub A hH (VOf.proj bot_le α) = VOf.proj bot_le (unitPart A α) := by
  have h : unitPartSub A hH ∘ₗ VOf.proj bot_le = VOf.proj bot_le ∘ₗ unitPart A :=
    linearMap_ext fun a ↦ by
      rw [LinearMap.comp_apply, proj_cls, unitPartSub_cls, LinearMap.comp_apply]
  exact LinearMap.congr_fun h α

/-- `𝔲 [c] = [c̄]` for every unit `c` of `A`. -/
theorem unitPartSub_cls_of_mem {c : Lˣ} (hc : c ∈ A.unitGroup) :
    unitPartSub A hH (cls H (.ofMul c)) =
      cls (resSub A H) (.ofMul (A.unitGroupToResidueFieldUnits ⟨c, hc⟩)) := by
  rw [unitPartSub_cls, unitPart_cls_of_mem A hc, proj_cls]

/-- If `v(s) > 0`, then `v(s) ≠ 0` in `Γ_{v,ℚ}`. -/
theorem valSub_cls_ne_zero_of_valuation_lt_one {s : Lˣ} (hs : A.valuation (s : L) < 1) :
    valSub A hH (cls H (.ofMul s)) ≠ 0 := by
  rw [← proj_cls (bot_le : ⊥ ≤ H), valSub_proj]
  exact val_cls_ne_zero_of_valuation_lt_one A hs

/-- If `v(s) > 0` and `t = 1 - s`, then `v(t) = 0` and `𝔲 [t] = 0`. -/
theorem valSub_unitPartSub_cls_one_sub {s : L} (hs : A.valuation s < 1) {t : Lˣ}
    (ht : (t : L) = 1 - s) :
    valSub A hH (cls H (.ofMul t)) = 0 ∧ unitPartSub A hH (cls H (.ofMul t)) = 0 := by
  obtain ⟨h1, h2⟩ := val_unitPart_cls_one_sub A hs ht
  rw [← proj_cls (bot_le : ⊥ ≤ H), valSub_proj, unitPartSub_proj, h1, h2, map_zero]
  exact ⟨rfl, rfl⟩

/-- The bilinear form `B(α, β) = v(α) ⊗ 𝔲(β) - v(β) ⊗ 𝔲(α)` on `VOf H`. -/
noncomputable def formSub :
    VOf H →ₗ[ℚ] VOf H →ₗ[ℚ] VOf A.unitGroup ⊗[ℚ] VOf (resSub A H) :=
  altTensorForm (valSub A hH) (unitPartSub A hH)

/-- `B` is the image of the absolute form under `id ⊗ proj`. -/
theorem formSub_proj_proj (α β : VOf (⊥ : Subgroup Lˣ)) :
    formSub A hH (VOf.proj bot_le α) (VOf.proj bot_le β) =
      LinearMap.lTensor _ (VOf.proj bot_le) (form A α β) := by
  rw [formSub, altTensorForm_apply, valSub_proj, valSub_proj, unitPartSub_proj, unitPartSub_proj,
    form_apply, map_sub, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]

theorem formSub_cls_cls_eq_zero {a b : Lˣ} (hab : (a : L) + b = 1) :
    formSub A hH (cls H (.ofMul a)) (cls H (.ofMul b)) = 0 := by
  rw [← proj_cls (bot_le : ⊥ ≤ H), ← proj_cls (bot_le : ⊥ ≤ H) b, formSub_proj_proj,
    form_cls_cls_eq_zero A hab, map_zero]

section Constants

/-! ### Constants on which the valuation is trivial -/

variable {l : Subfield L} (hlA : ∀ x : l, (x : L) ∈ A) (hHl : H ≤ constUnits l L)
include hlA hHl

/-- An element `χ` of `VOf H` whose image in `V_{L|l}` vanishes has valuation `0`. -/
theorem valSub_eq_zero_of_proj_eq_zero {χ : VOf H} (hχ : VOf.proj hHl χ = 0) :
    valSub A hH χ = 0 := by
  obtain ⟨N, c, hN, hc⟩ := exists_nsmul_eq_cls χ
  have hc0 : cls (constUnits l L) (.ofMul c) = 0 := by
    rw [← proj_cls hHl, ← hc, map_nsmul, hχ, smul_zero]
  have hcu : c ∈ A.unitGroup :=
    ValuationExt.mem_unitGroup_of_isAlgebraic hlA (V.isAlgebraic_of_cls_eq_zero hc0)
  apply nsmul_left_cancel hN.ne'
  rw [← map_nsmul, hc, valSub_cls, smul_zero]
  exact cls_eq_zero_of_mem hcu

/-- The unit part is injective on the kernel of `VOf H → V_{L|l}`: if `N • χ = [c]` with `c`
algebraic over `l` and `𝔲(χ) = 0`, then `c̄ ^ n = h̄` for some `h ∈ H`, hence `c ^ n = h` (the
residue map is injective on the elements algebraic over `l`), so `χ = 0`. -/
theorem eq_zero_of_unitPartSub_eq_zero {χ : VOf H} (hχ : VOf.proj hHl χ = 0)
    (hu : unitPartSub A hH χ = 0) : χ = 0 := by
  obtain ⟨N, c, hN, hc⟩ := exists_nsmul_eq_cls χ
  have hc0 : cls (constUnits l L) (.ofMul c) = 0 := by
    rw [← proj_cls hHl, ← hc, map_nsmul, hχ, smul_zero]
  have hcalg : IsAlgebraic l (c : L) := V.isAlgebraic_of_cls_eq_zero hc0
  have hcu : c ∈ A.unitGroup := ValuationExt.mem_unitGroup_of_isAlgebraic hlA hcalg
  have h1 : cls (resSub A H) (.ofMul (A.unitGroupToResidueFieldUnits ⟨c, hcu⟩)) = 0 := by
    rw [← unitPartSub_cls_of_mem A hH hcu, ← hc, map_nsmul, hu, smul_zero]
  obtain ⟨n, hn, hmem⟩ := (VOf.cls_eq_zero_iff _).1 h1
  obtain ⟨⟨h, hhu⟩, hh, hres⟩ := Subgroup.mem_map.1 hmem
  have hhH : h ∈ H := Subgroup.mem_subgroupOf.1 hh
  have hhalg : IsAlgebraic l (h : L) :=
    V.isAlgebraic_of_pow_mem one_pos (by rw [pow_one]; exact hHl hhH)
  have hres' := congrArg (fun z : (ResidueField A)ˣ ↦ (z : ResidueField A)) hres
  have hpow : (A.unitGroupToResidueFieldUnits ⟨c, hcu⟩ ^ n : (ResidueField A)ˣ) =
      A.unitGroupToResidueFieldUnits ⟨c ^ n, pow_mem hcu n⟩ := by
    rw [← map_pow]
    rfl
  simp only [hpow, coe_unitGroupToResidueFieldUnits] at hres'
  have heq : (h : L) = ((c ^ n : Lˣ) : L) :=
    ValuationExt.eq_of_residue_eq_of_isAlgebraic hlA hhalg
      (by rw [Units.val_pow_eq_pow_val]; exact hcalg.pow n) hres'
  have hcn : c ^ n ∈ H := by
    rw [← Units.ext heq]
    exact hhH
  have hcls : cls H (.ofMul c) = 0 := (VOf.cls_eq_zero_iff c).2 ⟨n, hn, hcn⟩
  rw [hcls, ← smul_zero N] at hc
  exact nsmul_left_cancel hN.ne' hc

end Constants

end Tame

open Tame

variable (A : ValuationSubring L) {H : Subgroup Lˣ} (hH : H ≤ A.unitGroup)

/-- The tame symbol on `MilnorKQ H` for `H ≤ A.unitGroup` (the generalization of
`tameSymbolRel`, Blueprint Lemma 7.1, to a subgroup of units; used in Blueprint Theorem 11.12):
`T : MilnorKQ H → Γ_{v,ℚ} ⊗[ℚ] VOf H̄` with `T (ι α * ι β) = v(α) ⊗ 𝔲(β) - v(β) ⊗ 𝔲(α)`
(`tameSymbolSub_ι_mul_ι`). -/
noncomputable def tameSymbolSub :
    MilnorKQ H →ₗ[ℚ] VOf A.unitGroup ⊗[ℚ] VOf (resSub A H) :=
  ofBilin (formSub A hH) fun _ _ hab ↦ formSub_cls_cls_eq_zero A hH hab

theorem tameSymbolSub_ι_mul_ι (α β : VOf H) :
    tameSymbolSub A hH (ι H α * ι H β) =
      valSub A hH α ⊗ₜ unitPartSub A hH β - valSub A hH β ⊗ₜ unitPartSub A hH α :=
  ofBilin_ι_mul_ι _ _ α β

end MilnorAlgDep
