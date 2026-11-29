module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import MilnorAlgDep.Kronecker.Rational.General.Residue
public import MilnorAlgDep.Milnor.General.Tame

/-!
# Relative residue exact sequence

The local quotient and residue term from Part B1 of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalRelative

open RationalGeneral (Point κ G Over value)

variable {k l L : Type*} [Field k] [Field l] [Field L]

/-- The rational unit space modulo the denominator and the principal units at a
horizontal point. This is the middle term of the local exact sequence in Part B1 of
`notes/relative-general.md`. -/
abbrev localW {k K : Type*} [Field k] [Field K] [Algebra k K]
    (H : Subgroup Kˣ) (Q : Point k K) := VOf (H ⊔ Q.val.principalUnitGroup)

/-- The projection from the rational relative unit space to the quotient that also
kills principal units. See Part B1 of `notes/relative-general.md`. -/
abbrev angular {k K : Type*} [Field k] [Field K] [Algebra k K]
    (H : Subgroup Kˣ) (Q : Point k K) : VOf H →ₗ[ℚ] localW H Q :=
  VOf.proj le_sup_left

/-- The rational class of a nonzero field element, extended by zero at zero. Used for
residue and unit formulas in Parts B1–B11 of `notes/relative-general.md`. -/
def cl {F : Type*} [Field F] (J : Subgroup Fˣ) (x : F) : VOf J := by
  classical
  exact if h : x = 0 then 0 else VOf.cls J (.ofMul (Units.mk0 x h))

/-- The linear map on rational relative unit spaces induced by the embedding of a base
field, with its denominator mapped along that embedding. See Part B1 of
`notes/relative-general.md`. -/
abbrev basePush (J : Subgroup kˣ) (F : Type*) [Field F] [Algebra k F] :
    VOf J →ₗ[ℚ] VOf (inField F J) :=
  VOf.mapRingHom (algebraMap k F) (Subgroup.le_comap_map _ _)

/-- The class of a field unit agrees with the rational class of its underlying element. -/
theorem cl_unit {F : Type*} [Field F] (H : Subgroup Fˣ) (x : Fˣ) :
    cl H (x : F) = VOf.cls H (.ofMul x) := by
  rw [cl, dite_eq_right x.ne_zero, Units.mk0_val]

/-- The relative class of a product of two nonzero elements is the sum of their classes. -/
theorem cl_mul {F : Type*} [Field F] (H : Subgroup Fˣ) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    cl H (x * y) = cl H x + cl H y := by
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  change cl H (↑(u * v : Fˣ) : F) = cl H (u : F) + cl H (v : F)
  simp only [cl_unit, VOf.cls_mul]

/-- Class formation commutes with a field embedding and a compatible denominator. -/
theorem map_cl {F E : Type*} [Field F] [Field E] {H : Subgroup Fˣ} {H' : Subgroup Eˣ}
    (j : F →+* E) (hj : H ≤ H'.comap (Units.map j.toMonoidHom)) (x : F) :
    VOf.mapRingHom j hj (cl H x) = cl H' (j x) := by
  obtain rfl | hx := eq_or_ne x 0
  · simp [cl]
  · let u := Units.mk0 x hx
    change VOf.mapRingHom j hj (cl H (u : F)) = cl H' (j (u : F))
    rw [cl_unit, VOf.mapRingHom_cls]
    exact (cl_unit H' (Units.map j.toMonoidHom u)).symm

/-- The rational map on units induced by an embedding is injective when the target
denominator is the image of the source denominator. -/
theorem basePush_injective {F : Type*} [Field F] [Algebra k F] (J : Subgroup kˣ) :
    Function.Injective (basePush J F) := by
  apply (injective_iff_map_eq_zero _).2
  intro w hw
  obtain ⟨n, x, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
  rw [map_smul, VOf.mapRingHom_cls, smul_eq_zero,
    or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')), VOf.cls_eq_zero_iff] at hw
  obtain ⟨m, hm, y, hy, he⟩ := hw
  have hinj := Units.map_injective (f := (algebraMap k F : k →* F)) (algebraMap k F).injective
  rw [← map_pow] at he
  rw [(VOf.cls_eq_zero_iff x).2 ⟨m, hm, hinj he ▸ hy⟩, smul_zero]

/-- Clear a single positive denominator for two relative classes. -/
theorem exists_units_with_common_denominator {F : Type*} [Field F] {H : Subgroup Fˣ} (v w : VOf H) :
    ∃ (N : ℕ) (g h : Fˣ), 0 < N ∧ cl H (g : F) = N • v ∧ cl H (h : F) = N • w := by
  obtain ⟨m, g, hm, hg⟩ := VOf.exists_nsmul_eq_cls v
  obtain ⟨n, h, hn, hh⟩ := VOf.exists_nsmul_eq_cls w
  refine ⟨m * n, g ^ n, h ^ m, Nat.mul_pos hm hn, ?_, ?_⟩
  · rw [cl_unit, VOf.cls_pow, ← hg, smul_smul, Nat.mul_comm n m]
  · rw [cl_unit, VOf.cls_pow, ← hh, smul_smul]

namespace Residue

variable [Algebra l L]

/-- Horizontal reduction on units agrees with evaluation. -/
theorem value_unit (p : Point l L) (u : p.val.unitGroup) :
    value p (u : Lˣ) = (p.val.unitGroupToResidueFieldUnits u : κ p) := by
  rw [Tame.coe_unitGroupToResidueFieldUnits, (RationalGeneral.value_spec p).1]

/-- The ambient image of the denominator consists of horizontal valuation units. -/
theorem base_le_units (J : Subgroup lˣ) (p : Point l L) :
    inField L J ≤ p.val.unitGroup := by
  rintro _ ⟨a, -, rfl⟩
  exact (p.val.mem_unitGroup_iff _).2 (Valuation.IsTrivialOn.eq_one _ a.ne_zero)

/-- Reduction of the embedded base units is the embedding into the residue field. -/
theorem reduce_base (p : Point l L) (a : lˣ) :
    p.val.unitGroupToResidueFieldUnits
      ⟨Units.map (algebraMap l L : l →* L) a,
        (p.val.mem_unitGroup_iff _).2 (Valuation.IsTrivialOn.eq_one _ a.ne_zero)⟩ =
      Units.map (algebraMap l (κ p) : l →* κ p) a := by
  apply Units.ext
  rw [← value_unit, Units.coe_map]
  exact (RationalGeneral.value_spec p).2 a

/-- On a horizontal ring the reduction of the denominator is its image from the base. -/
theorem resSub_eq (J : Subgroup lˣ) (p : Point l L) :
    Tame.resSub p.val (inField L J) = inField (κ p) J := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨a, ha, hea⟩ := Subgroup.mem_subgroupOf.mp hu
    have he : u = ⟨_, (p.val.mem_unitGroup_iff _).2
        (Valuation.IsTrivialOn.eq_one _ a.ne_zero)⟩ := Subtype.ext hea.symm
    exact ⟨a, ha, (reduce_base p a).symm.trans (congrArg _ he.symm)⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨_, _⟩, ⟨a, ha, rfl⟩, reduce_base p a⟩

/-- The valuation of a relative unit class is zero precisely for valuation units. -/
theorem val_cl_eq_zero (J : Subgroup lˣ) (p : Point l L) (x : Lˣ) :
    Tame.valSub p.val (base_le_units J p) (cl (inField L J) (x : L)) = 0 ↔
      p.val.valuation (x : L) = 1 := by
  rw [cl_unit, Tame.valSub_cls, ← Tame.val_cls, Tame.val_cls_eq_zero_iff,
    ValuationSubring.mem_unitGroup_iff]

/-- The absolute residue injection takes the reduction of a unit to its class modulo principal
units. -/
private theorem absolute_residue_unit (p : Point l L) (u : p.val.unitGroup) :
    RationalGeneral.residueIn p
      (VOf.cls ⊥ (.ofMul (p.val.unitGroupToResidueFieldUnits u))) =
        VOf.cls p.val.principalUnitGroup (.ofMul (u : Lˣ)) := by
  have h := (RationalGeneral.residue_exact p).2.2 u.val
    ((p.val.mem_unitGroup_iff _).1 u.property)
  rw [value_unit p u, ratCls_units, ratCls_units,
    VOf.proj_cls] at h
  exact h

/-- A unit reduces to one exactly when it is principal. -/
private theorem reduce_eq_one (p : Point l L) (u : p.val.unitGroup) :
    p.val.unitGroupToResidueFieldUnits u = 1 ↔ (u : Lˣ) ∈ p.val.principalUnitGroup := by
  rw [← MonoidHom.mem_ker, p.val.ker_unitGroupToResidueFieldUnits]
  rfl

/-- The inverse of reduction on the valuation-unit part, descended from the absolute
residue map. -/
def relativeResidueIn (J : Subgroup lˣ) (p : Point l L) :
    VOf (inField (κ p) J) →ₗ[ℚ] localW (inField L J) p :=
  let j := VOf.proj (le_sup_right : p.val.principalUnitGroup ≤
    inField L J ⊔ p.val.principalUnitGroup) ∘ₗ RationalGeneral.residueIn p
  VOf.lift (j.toAddMonoidHom.comp (VOf.cls ⊥)) fun a ha ↦ by
    rw [← resSub_eq J p] at ha
    obtain ⟨u, hu, rfl⟩ := ha
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, j,
      LinearMap.comp_apply, absolute_residue_unit, VOf.proj_cls]
    exact VOf.cls_eq_zero_of_mem (Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.mp hu))

/-- The descended residue map takes a reduced unit to its local class. -/
theorem relativeResidueIn_unit (J : Subgroup lˣ) (p : Point l L) (u : p.val.unitGroup) :
    relativeResidueIn J p
      (VOf.cls (inField (κ p) J) (.ofMul (p.val.unitGroupToResidueFieldUnits u))) =
      VOf.cls (inField L J ⊔ p.val.principalUnitGroup) (.ofMul (u : Lˣ)) := by
  rw [relativeResidueIn, VOf.lift_cls]
  simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
    absolute_residue_unit, VOf.proj_cls]

/-- On actual valuation units the descended map agrees with angular projection. -/
theorem relativeResidueIn_cl (J : Subgroup lˣ) (p : Point l L) (x : Lˣ)
    (hx : p.val.valuation (x : L) = 1) :
    relativeResidueIn J p (cl (inField (κ p) J) (value p (x : L))) =
      angular (inField L J) p (cl (inField L J) (x : L)) := by
  let u : p.val.unitGroup := ⟨x, (p.val.mem_unitGroup_iff x).2 hx⟩
  rw [value_unit p u, cl_unit, relativeResidueIn_unit, cl_unit, VOf.proj_cls]

open TensorProduct

/-- The rational value projection for a horizontal point. -/
abbrev valMap (J : Subgroup lˣ) (p : Point l L) : VOf (inField L J) →ₗ[ℚ] G p :=
  Tame.valSub p.val (base_le_units J p)

/-- In the relative value kernel, the tame unit part gives the local class. -/
private theorem unitPart_eq (J : Subgroup lˣ) (p : Point l L)
    (w : VOf (inField L J)) (hw : valMap J p w = 0) :
    ((relativeResidueIn J p).comp (VOf.proj (resSub_eq J p).le))
      (Tame.unitPartSub p.val (base_le_units J p) w) = angular (inField L J) p w := by
  obtain ⟨n, x, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
  rw [map_smul, smul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')),
    ← cl_unit, val_cl_eq_zero] at hw
  have hx := (p.val.mem_unitGroup_iff x).2 hw
  simp only [map_smul, Tame.unitPartSub_cls_of_mem _ _ hx, LinearMap.comp_apply,
    VOf.proj_cls, relativeResidueIn_unit]

-- TODO(move): relative form of the determinant in RationalGeneral.tame_symbol.
/-- The local determinant factors through Milnor multiplication by contracting the
relative tame symbol and applying the residue inclusion. -/
theorem determinant (J : Subgroup lˣ) (p : Point l L) (d : RationalGeneral.Coordinate p) :
    ∃ f : MilnorKQ (inField L J) →ₗ[ℚ] localW (inField L J) p,
      ∀ a b : VOf (inField L J),
        f (MilnorKQ.ι _ a * MilnorKQ.ι _ b) =
          d.line (valMap J p b) • angular (inField L J) p a -
          d.line (valMap J p a) • angular (inField L J) p b := by
  let i := (relativeResidueIn J p).comp (VOf.proj (resSub_eq J p).le)
  let u := Tame.unitPartSub p.val (base_le_units J p)
  let m := d.line.toLinearMap ∘ₗ valMap J p
  let q := angular (inField L J) p
  obtain ⟨t, ht⟩ := VOf.proj_surjective (base_le_units J p) (d.line.symm 1)
  have ht1 : m t = 1 := by
    change d.line (valMap J p t) = 1
    rw [show valMap J p t = d.line.symm 1 from ht, d.line.apply_symm_apply]
  let δ := q - i.comp u
  have hδ (w : VOf (inField L J)) : δ w = m w • δ t := by
    have hz : m (w - m w • t) = 0 := by
      rw [map_sub, map_smul, ht1, smul_eq_mul, mul_one, sub_self]
    have hv : valMap J p (w - m w • t) = 0 := d.line.map_eq_zero_iff.mp hz
    have hδz : δ (w - m w • t) = 0 := by
      exact sub_eq_zero.mpr (unitPart_eq J p _ hv).symm
    rwa [map_sub, map_smul, sub_eq_zero] at hδz
  refine ⟨-(i ∘ₗ (TensorProduct.lid ℚ _).toLinearMap ∘ₗ
    TensorProduct.map d.line.toLinearMap LinearMap.id ∘ₗ
      tameSymbolSub p.val (base_le_units J p)), fun a b ↦ ?_⟩
  simp only [LinearMap.neg_apply, LinearMap.comp_apply, tameSymbolSub_ι_mul_ι, map_sub,
    TensorProduct.map_tmul, LinearEquiv.coe_coe, LinearMap.id_apply, TensorProduct.lid_tmul,
    map_smul, neg_sub]
  change m b • i (u a) - m a • i (u b) = m b • q a - m a • q b
  have hq (w : VOf (inField L J)) : q w = i (u w) + m w • δ t := by
    have he : q w - i (u w) = m w • δ t := hδ w
    exact sub_eq_iff_eq_add'.mp he
  rw [hq a, hq b, smul_add, smul_add, smul_comm (m b) (m a) (δ t), add_sub_add_right_eq_sub]

/-- The inclusion of constants into the local quotient factors through the residue
embedding of the base. -/
theorem angular_base (J : Subgroup lˣ) (p : Point l L) (w : VOf J) :
    angular (inField L J) p (basePush J L w) = relativeResidueIn J p (basePush J (κ p) w) := by
  have he : (angular (inField L J) p).comp (basePush J L) =
      (relativeResidueIn J p).comp (basePush J (κ p)) := by
    apply VOf.linearMap_ext
    intro x
    simp only [LinearMap.comp_apply, VOf.mapRingHom_cls, VOf.proj_cls]
    rw [← reduce_base p x, relativeResidueIn_unit]
  exact LinearMap.congr_fun he w

/-- The inverse of reduction embeds the relative residue space in the local quotient. -/
theorem relativeResidueIn_injective (J : Subgroup lˣ) (p : Point l L) :
    Function.Injective (relativeResidueIn J p) := by
  apply (injective_iff_map_eq_zero _).2
  intro w hw
  obtain ⟨n, a, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
  obtain ⟨u, rfl⟩ := p.val.surjective_unitGroupToResidueFieldUnits a
  rw [map_smul, relativeResidueIn_unit, smul_eq_zero,
    or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')), VOf.cls_eq_zero_iff] at hw
  obtain ⟨m, hm, hmem⟩ := hw
  obtain ⟨y, hy, z, hz, he⟩ := Subgroup.mem_sup.1 hmem
  let yu : p.val.unitGroup := ⟨y, base_le_units J p hy⟩
  let zu : p.val.unitGroup := ⟨z, p.val.principal_units_le_units hz⟩
  have he' : yu * zu = u ^ m := Subtype.ext he
  have hzu : p.val.unitGroupToResidueFieldUnits zu = 1 := (reduce_eq_one p zu).2 hz
  have hyu := Tame.mem_resSub p.val hy (base_le_units J p hy)
  rw [resSub_eq J p] at hyu
  have hr := congrArg p.val.unitGroupToResidueFieldUnits he'
  rw [map_mul, hzu, mul_one, map_pow] at hr
  rw [(VOf.cls_eq_zero_iff _).2 ⟨m, hm, hr ▸ hyu⟩, smul_zero]

/-- The image of the relative base embeds into each local quotient. -/
theorem angular_base_injective (J : Subgroup lˣ) (p : Point l L) :
    Function.Injective ((angular (inField L J) p).comp (basePush J L)) := by
  intro a b h
  simp only [LinearMap.comp_apply, angular_base] at h
  exact basePush_injective J (relativeResidueIn_injective J p h)

end Residue

open Residue

variable [Algebra l L] (J : Subgroup lˣ)

/-- Embed the rational relative residue space as the kernel of the local map to
values, sending the class of a unit's reduction to its class modulo principal units.
See Part B1 of `notes/relative-general.md`. Proof package L. -/
theorem relative_residue_exact (p : Point l L) :
    ∃ i : VOf (inField (κ p) J) →ₗ[ℚ] localW (inField L J) p,
      Function.Injective i ∧ LinearMap.range i =
        LinearMap.ker (VOf.proj (sup_le (base_le_units J p) p.val.principal_units_le_units)) ∧
      ∀ x : Lˣ, p.val.valuation (x : L) = 1 →
        i (cl (inField (κ p) J) (value p (x : L))) =
          angular (inField L J) p (cl (inField L J) (x : L)) := by
  refine ⟨relativeResidueIn J p, relativeResidueIn_injective J p, ?_, relativeResidueIn_cl J p⟩
  apply le_antisymm
  · rintro _ ⟨w, rfl⟩
    obtain ⟨n, a, -, rfl⟩ := VOf.exists_eq_inv_smul_cls w
    obtain ⟨u, rfl⟩ := p.val.surjective_unitGroupToResidueFieldUnits a
    rw [LinearMap.mem_ker, map_smul, relativeResidueIn_unit, map_smul, VOf.proj_cls,
      VOf.cls_eq_zero_of_mem u.property, smul_zero]
  · intro w hw
    obtain ⟨n, a, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
    rw [LinearMap.mem_ker, map_smul, VOf.proj_cls, smul_eq_zero,
      or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')),
      ← Tame.val_cls, Tame.val_cls_eq_zero_iff] at hw
    let u : p.val.unitGroup := ⟨a, hw⟩
    exact ⟨(n : ℚ)⁻¹ • VOf.cls _ (.ofMul (p.val.unitGroupToResidueFieldUnits u)),
      by rw [map_smul, relativeResidueIn_unit]⟩

end MilnorAlgDep.Kronecker.RationalRelative
