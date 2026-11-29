module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces

/-!
# Rational residues and tame symbols

The quotient sequence and tame determinant in Blueprint Lemma 12.2 and Proposition 12.3.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The inclusion of rational residue classes into the rational multiplicative group modulo
principal units. It is induced by inverse reduction on units modulo principal units. Used in
Blueprint Lemma 12.2 and Proposition 12.3. -/
def residueIn (P : Point k K) : VQ (κ P) →ₗ[ℚ] W P :=
  let A := P.val
  let includeUnits :=
    QuotientGroup.map (A.principalUnitGroup.comap A.unitGroup.subtype)
      A.principalUnitGroup A.unitGroup.subtype le_rfl
  let fromResidue := includeUnits.comp
    A.unitsModPrincipalUnitsEquivResidueFieldUnits.symm.toMonoidHom
  LinearMap.baseChange ℚ (QuotientGroup.lift ⊥ fromResidue bot_le).toAdditive.toIntLinearMap

/-- The residue class of a valuation unit maps to its class modulo principal units. -/
private theorem residue_in_unit (P : Point k K) (x : P.val.unitGroup) :
    residueIn P (VOf.cls ⊥ (.ofMul (P.val.unitGroupToResidueFieldUnits x))) =
      VOf.cls P.val.principalUnitGroup (.ofMul (x : Kˣ)) := by
  simp only [VOf.cls_apply, residueIn]
  have h := P.val.unitsModPrincipalUnitsEquivResidueFieldUnits_comp_quotientGroup_mk_apply x
  rw [← h]
  change (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul
    (QuotientGroup.map _ _ P.val.unitGroup.subtype le_rfl
      (P.val.unitsModPrincipalUnitsEquivResidueFieldUnits.symm
        (P.val.unitsModPrincipalUnitsEquivResidueFieldUnits (QuotientGroup.mk x)))) = _
  rw [MulEquiv.symm_apply_apply, QuotientGroup.map_mk]
  rfl

/-- Evaluation on a valuation unit agrees with the reduction map on units. -/
private theorem residue_value_unit (P : Point k K) (x : P.val.unitGroup) :
    value P (x : Kˣ) = (P.val.unitGroupToResidueFieldUnits x : κ P) := by
  rw [MilnorAlgDep.Tame.coe_unitGroupToResidueFieldUnits, (value_spec P).1]

/-- The value projection factors through the quotient by principal units. -/
private theorem residue_wv_uq (P : Point k K) (w : VQ K) :
    wv P (uq P w) = vq P w :=
  LinearMap.congr_fun (VOf.proj_comp_proj bot_le P.val.principal_units_le_units) w

/-- Blueprint Lemma 12.2 and Proposition 12.3. Rational residue classes identify with the kernel of
the projection to values, compatibly with reduction of valuation units. -/
theorem residue_exact (P : Point k K) :
    Function.Injective (residueIn P) ∧
    LinearMap.range (residueIn P) = LinearMap.ker (wv P) ∧
    ∀ x : Kˣ, P.val.valuation x = 1 →
      residueIn P (ratCls (value P x)) = uq P (ratCls (x : K)) := by
  have reduce (x : Kˣ) (hx : P.val.valuation x = 1) :
      residueIn P (ratCls (value P x)) = uq P (ratCls (x : K)) := by
    let u : P.val.unitGroup := ⟨x, (P.val.mem_unitGroup_iff x).mpr hx⟩
    rw [residue_value_unit P u, ratCls_units, residue_in_unit, ratCls_units, VOf.proj_cls]
  refine ⟨?_, ?_, reduce⟩
  · apply (injective_iff_map_eq_zero (residueIn P)).mpr
    intro w hw
    obtain ⟨n, a, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
    obtain ⟨u, rfl⟩ := P.val.surjective_unitGroupToResidueFieldUnits a
    have hnq : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
    rw [map_smul, residue_in_unit, smul_eq_zero] at hw
    obtain ⟨m, hm, hu⟩ := (VOf.cls_eq_zero_iff _).mp (hw.resolve_left hnq)
    have hres : P.val.unitGroupToResidueFieldUnits (u ^ m) = 1 := by
      rw [← MonoidHom.mem_ker, P.val.ker_unitGroupToResidueFieldUnits]
      exact hu
    have hcls : VOf.cls ⊥ (.ofMul (P.val.unitGroupToResidueFieldUnits u)) = 0 :=
      (VOf.cls_eq_zero_iff _).2 ⟨m, hm, Subgroup.mem_bot.mpr (by rwa [map_pow] at hres)⟩
    rw [hcls, smul_zero]
  · apply le_antisymm
    · rintro _ ⟨w, rfl⟩
      obtain ⟨n, a, -, rfl⟩ := VOf.exists_eq_inv_smul_cls w
      obtain ⟨u, rfl⟩ := P.val.surjective_unitGroupToResidueFieldUnits a
      rw [LinearMap.mem_ker, map_smul, residue_in_unit, map_smul, VOf.proj_cls,
        VOf.cls_eq_zero_of_mem u.property, smul_zero]
    · intro w hw
      obtain ⟨z, rfl⟩ := VOf.proj_surjective bot_le w
      rw [LinearMap.mem_ker, residue_wv_uq] at hw
      obtain ⟨n, a, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls z
      have hnq : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
      rw [map_smul, smul_eq_zero, ← ratCls_units] at hw
      have ha := (vq_eq_zero P a).mp (hw.resolve_left hnq)
      refine ⟨(n : ℚ)⁻¹ • ratCls (value P a), ?_⟩
      rw [map_smul, reduce a ha, map_smul, ratCls_units]

/-- The tame symbol contracted with a positive coordinate and oriented to give the positive sign
for a valuation unit in the first slot. Used in Blueprint Lemma 12.2 and Proposition 12.3. -/
def tameSymbol (P : Point k K) (d : Coordinate P) :
    MilnorKQ (⊥ : Subgroup Kˣ) →ₗ[ℚ] VQ (κ P) :=
  -((TensorProduct.lid ℚ _).toLinearMap ∘ₗ
    TensorProduct.map d.line.toLinearMap LinearMap.id ∘ₗ MilnorAlgDep.tameSymbol P.val)

/-- The contracted tame symbol on a product pairs the value and unit components. -/
private theorem residue_tame_product (P : Point k K) (d : Coordinate P) (a b : VQ K) :
    tameSymbol P d (MilnorKQ.ι ⊥ a * MilnorKQ.ι ⊥ b) =
      d.line (vq P b) • MilnorAlgDep.Tame.unitPart P.val a -
        d.line (vq P a) • MilnorAlgDep.Tame.unitPart P.val b := by
  simp only [tameSymbol, LinearMap.neg_apply, LinearMap.comp_apply,
    tameSymbol_ι_mul_ι, map_sub, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.lid_tmul, neg_sub]

/-- On the value kernel, the unit component gives the class modulo principal units. -/
private theorem residue_unitPart_eq (P : Point k K) (w : VQ K) (hw : vq P w = 0) :
    residueIn P (MilnorAlgDep.Tame.unitPart P.val w) = uq P w := by
  obtain ⟨n, x, hn, rfl⟩ := VOf.exists_eq_inv_smul_cls w
  have hnq : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne')
  rw [map_smul, smul_eq_zero, MilnorAlgDep.Tame.val_cls_eq_zero_iff] at hw
  have hx := hw.resolve_left hnq
  rw [map_smul, MilnorAlgDep.Tame.unitPart_cls_of_mem _ hx, map_smul, residue_in_unit,
    map_smul, VOf.proj_cls]

/-- Blueprint Lemma 12.2 and Proposition 12.3. The tame symbol is onto and acts on degree-two
products by the local determinant. -/
theorem tame_symbol (P : Point k K) (d : Coordinate P) :
    Function.Surjective (tameSymbol P d) ∧
      ∀ a b : VQ K, residueIn P (tameSymbol P d (MilnorKQ.ι ⊥ a * MilnorKQ.ι ⊥ b)) =
        d.line (vq P b) • uq P a - d.line (vq P a) • uq P b := by
  obtain ⟨t, ht⟩ := VOf.proj_surjective (bot_le : ⊥ ≤ P.val.unitGroup) (d.line.symm 1)
  change vq P t = d.line.symm 1 at ht
  let m := d.line.toLinearMap ∘ₗ vq P
  have ht1 : m t = 1 := by
    change d.line (vq P t) = 1
    rw [ht, d.line.apply_symm_apply]
  refine ⟨?_, ?_⟩
  · intro w
    obtain ⟨n, a, -, rfl⟩ := VOf.exists_eq_inv_smul_cls w
    obtain ⟨u, rfl⟩ := P.val.surjective_unitGroupToResidueFieldUnits a
    let z : VQ K := VOf.cls ⊥ (.ofMul (u : Kˣ))
    have hzu : vq P z = 0 := MilnorAlgDep.Tame.val_cls_of_mem _ u.property
    refine ⟨(n : ℚ)⁻¹ • (MilnorKQ.ι ⊥ z * MilnorKQ.ι ⊥ t), ?_⟩
    rw [map_smul, residue_tame_product, show d.line (vq P t) = 1 from ht1,
      hzu, map_zero, zero_smul, sub_zero, one_smul, MilnorAlgDep.Tame.unitPart_cls_of_mem
        _ u.property]
  · intro a b
    let δ := uq P - (residueIn P).comp (MilnorAlgDep.Tame.unitPart P.val)
    have hδ (w : VQ K) : δ w = m w • δ t := by
      have hz : m (w - m w • t) = 0 := by
        rw [map_sub, map_smul, ht1, smul_eq_mul, mul_one, sub_self]
      have hv : vq P (w - m w • t) = 0 :=
        d.line.injective (hz.trans d.line.map_zero.symm)
      have hδz : δ (w - m w • t) = 0 :=
        sub_eq_zero.mpr (residue_unitPart_eq P _ hv).symm
      rwa [map_sub, map_smul, sub_eq_zero] at hδz
    have hq (w : VQ K) :
        uq P w = residueIn P (MilnorAlgDep.Tame.unitPart P.val w) + m w • δ t := by
      exact (sub_eq_iff_eq_add.mp (hδ w)).trans (add_comm _ _)
    rw [residue_tame_product, map_sub, map_smul, map_smul, hq a, hq b]
    change _ = m b • (_ + m a • δ t) - m a • (_ + m b • δ t)
    rw [smul_add, smul_add, smul_smul, smul_smul, mul_comm (m b) (m a),
      add_sub_add_right_eq_sub]
    rfl

/-- The determinant of transported classes modulo principal units vanishes on all Steinberg
pairs. Used in Blueprint Lemma 12.2 and Proposition 12.3. -/
def Tame (ψ : VQ K →ₗ[ℚ] VQ L) (P : Point l L) (d : Coordinate P) : Prop :=
  ∀ a b : Kˣ, (a : K) + b = 1 →
    d.line (vq P (ψ (ratCls (b : K)))) • uq P (ψ (ratCls (a : K))) =
      d.line (vq P (ψ (ratCls (a : K)))) • uq P (ψ (ratCls (b : K)))

/-- Blueprint Lemma 12.2 and Proposition 12.3. The degree-one part of a graded map satisfies the
local tame relation. -/
theorem tame_degOne (φ : MilnorKQ (⊥ : Subgroup Kˣ) →ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ) (P : Point l L) (d : Coordinate P) :
    Tame (MilnorKQ.degOne φ) P d := by
  intro a b hab
  have hzero : MilnorKQ.ι ⊥ (MilnorKQ.degOne φ (ratCls (a : K))) *
      MilnorKQ.ι ⊥ (MilnorKQ.degOne φ (ratCls (b : K))) = 0 := by
    rw [← hφ.apply_ι, ← hφ.apply_ι, ← map_mul, ratCls_units, ratCls_units,
      MilnorKQ.ι_mul_ι_eq_zero _ hab, map_zero]
  have h := (tame_symbol P d).2 (MilnorKQ.degOne φ (ratCls (a : K)))
    (MilnorKQ.degOne φ (ratCls (b : K)))
  rw [hzero, map_zero, map_zero, eq_comm, sub_eq_zero] at h
  exact h

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- Constant classes modulo principal units can be computed by reduction in the residue field. -/
private theorem residue_const_comm (P : Point k K) :
    (residueIn P).comp (push (algebraMap k (κ P))) =
      (uq P).comp (push (algebraMap k K)) := by
  apply VOf.linearMap_ext
  intro x
  let y : Kˣ := Units.map (algebraMap k K).toMonoidHom x
  have hy : P.val.valuation y = 1 :=
    Valuation.IsTrivialOn.eq_one (v := P.val.valuation) (x : k) x.ne_zero
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← ratCls_units,
    push_ratCls, push_ratCls, ← (value_spec P).2 (x : k)]
  exact (residue_exact P).2.2 y hy

/-- Blueprint Lemma 12.2 and Proposition 12.3. Constant classes inject into classes modulo
principal units at each point. -/
theorem constants_in_quotient (P : Point l L) :
    Function.Injective ((uq P).comp (push (algebraMap l L))) := by
  rw [← residue_const_comm]
  exact (residue_exact P).1.comp (push_injective (algebraMap l (κ P)))

/-- Blueprint Proposition 12.3 and Theorem 12.1. The value equivalence in the two coordinates
is multiplication by a unique nonzero rational number. -/
theorem signed_value {Q : Point k K} {P : Point l L} (A : AtPair ψ Q P)
    (a : Coordinate Q) (b : Coordinate P) :
    ∃! r : ℚ, r ≠ 0 ∧ ∀ w, b.line (A.onValue w) = r * a.line w := by
  let F := (a.line.symm.trans A.onValue).trans b.line
  have heval (q : ℚ) : F q = q * F 1 := by
    simpa only [smul_eq_mul, mul_one] using F.map_smul q (1 : ℚ)
  have hnonzero : F 1 ≠ 0 := fun h ↦ one_ne_zero (F.injective (h.trans (F.map_zero.symm)))
  refine ⟨F 1, ⟨hnonzero, fun w ↦ ?_⟩, fun r hr ↦ ?_⟩
  · simpa [F, mul_comm] using heval (a.line w)
  · simpa [F] using (hr.2 (a.line.symm 1)).symm

/-- Blueprint Lemma 12.2 and Proposition 12.3. The principal-unit quotient equivalence induces the
residue equivalence on the value kernels. -/
theorem residue_equiv {Q : Point k K} {P : Point l L} (A : AtPair ψ Q P) :
    ∃! ρ : VQ (κ Q) ≃ₗ[ℚ] VQ (κ P),
      ∀ w, residueIn P (ρ w) = A.onModPrincipal (residueIn Q w) := by
  have hcomm (w : W Q) : wv P (A.onModPrincipal w) = A.onValue (wv Q w) := by
    obtain ⟨v, rfl⟩ := VOf.proj_surjective bot_le w
    rw [A.unit_comm, residue_wv_uq, residue_wv_uq, A.val_comm]
  have hmap : (LinearMap.ker (wv Q)).map A.onModPrincipal.toLinearMap =
      LinearMap.ker (wv P) := by
    ext w
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      rw [LinearMap.mem_ker] at hv ⊢
      rw [LinearEquiv.coe_coe, hcomm, hv, map_zero]
    · intro hw
      obtain ⟨v, rfl⟩ := A.onModPrincipal.surjective w
      rw [LinearMap.mem_ker, hcomm] at hw
      exact ⟨v, A.onValue.injective (hw.trans A.onValue.map_zero.symm), rfl⟩
  let fromQ := (LinearEquiv.ofInjective _ (residue_exact Q).1).trans
    (LinearEquiv.ofEq _ _ (residue_exact Q).2.1)
  let fromP := (LinearEquiv.ofInjective _ (residue_exact P).1).trans
    (LinearEquiv.ofEq _ _ (residue_exact P).2.1)
  let transport := A.onModPrincipal.ofSubmodules _ _ hmap
  let ρ := (fromQ.trans transport).trans fromP.symm
  have hρ (w : VQ (κ Q)) : residueIn P (ρ w) = A.onModPrincipal (residueIn Q w) :=
    congrArg Subtype.val (fromP.apply_symm_apply (transport (fromQ w)))
  refine ⟨ρ, hρ, fun ρ' hρ' ↦ ?_⟩
  ext w
  exact (residue_exact P).1 ((hρ' w).trans (hρ w).symm)

/-- Blueprint Lemma 12.2 and Proposition 12.3. The local quotient squares transport rational
residues over nonzero constant fibres. -/
theorem fibre_rule (C : Horizontal k l ψ) (P : Point l L) :
    FibreRule ψ C.α (C.π P) P := by
  intro f e g N hg he
  let Q := C.π P
  let y : Kˣ := Units.map (algebraMap k K).toMonoidHom e
  have hy : Q.val.valuation y = 1 :=
    Valuation.IsTrivialOn.eq_one (v := Q.val.valuation) (e : k) e.ne_zero
  change Q.val.valuation (f - (y : K)) < 1 at he
  have hf1 : Q.val.valuation f = 1 :=
    (Q.val.valuation.map_eq_of_sub_lt (by simpa only [hy] using he)).trans hy
  have hf0 : f ≠ 0 := by
    intro h
    simp [h] at hf1
  let x : Kˣ := Units.mk0 f hf0
  have hratio : x / y ∈ Q.val.principalUnitGroup := by
    have hsub : ((x / y : Kˣ) : K) - 1 = (f - (y : K)) / (y : K) := by
      rw [Units.val_div_eq_div_val, sub_div, div_self y.ne_zero]
      rfl
    rw [Q.val.mem_principalUnitGroup_iff, hsub, map_div₀, hy, div_one]
    exact he
  have hsource : uq Q (ratCls f) = uq Q (push (algebraMap k K) (ratCls (e : k))) := by
    rw [push_ratCls]
    change uq Q (ratCls (x : K)) = uq Q (ratCls (y : K))
    rw [ratCls_units, ratCls_units, VOf.proj_cls, VOf.proj_cls, ← sub_eq_zero, ← VOf.cls_div]
    exact VOf.cls_eq_zero_of_mem hratio
  have hfq : vq Q (ratCls f) = 0 := (vq_eq_zero Q x).mpr hf1
  have hg1 : P.val.valuation g = 1 := by
    apply (vq_eq_zero P g).mp
    rw [hg, map_nsmul, ← (C.atPair P).val_comm, hfq, map_zero, nsmul_zero]
  have htarget : uq P (ψ (ratCls f)) =
      uq P (push (algebraMap l L) (C.α (ratCls (e : k)))) := by
    rw [← C.commutes, ← (C.atPair P).unit_comm, ← (C.atPair P).unit_comm, hsource]
  refine ⟨hg1, (residue_exact P).1 ?_⟩
  rw [(residue_exact P).2.2 g hg1, hg, map_nsmul, htarget,
    ← map_nsmul (uq P), ← map_nsmul (push (algebraMap l L))]
  exact (LinearMap.congr_fun (residue_const_comm P) _).symm

end MilnorAlgDep.Kronecker.RationalGeneral
