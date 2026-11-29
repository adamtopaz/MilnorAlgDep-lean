module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces

/-!
# Rational residues and tame symbols

The quotient sequence and tame determinant in §1 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The inclusion of rational residue classes into the rational multiplicative group modulo
principal units. It is induced by inverse reduction on units modulo principal units. Used in
§1 of `notes/rational-general.md`. -/
def residueIn (P : Point k K) : VQ (κ P) →ₗ[ℚ] W P :=
  let A := P.val
  let includeUnits :=
    QuotientGroup.map (A.principalUnitGroup.comap A.unitGroup.subtype)
      A.principalUnitGroup A.unitGroup.subtype le_rfl
  let fromResidue := includeUnits.comp
    A.unitsModPrincipalUnitsEquivResidueFieldUnits.symm.toMonoidHom
  LinearMap.baseChange ℚ (QuotientGroup.lift ⊥ fromResidue bot_le).toAdditive.toIntLinearMap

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

private theorem residue_value_unit (P : Point k K) (x : P.val.unitGroup) :
    value P (x : Kˣ) = (P.val.unitGroupToResidueFieldUnits x : κ P) := by
  rw [MilnorAlgDep.Tame.coe_unitGroupToResidueFieldUnits, (value_spec P).1]

private theorem residue_wv_uq (P : Point k K) (w : VQ K) :
    wv P (uq P w) = vq P w :=
  LinearMap.congr_fun (VOf.proj_comp_proj bot_le P.val.principal_units_le_units) w

/-- §1 of `notes/rational-general.md` (WP2). Rational residue classes identify with the kernel of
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
for a valuation unit in the first slot. Used in §1 of `notes/rational-general.md`. -/
def tameSymbol (P : Point k K) (d : Coordinate P) :
    MilnorKQ (⊥ : Subgroup Kˣ) →ₗ[ℚ] VQ (κ P) :=
  -((TensorProduct.lid ℚ _).toLinearMap ∘ₗ
    TensorProduct.map d.line.toLinearMap LinearMap.id ∘ₗ MilnorAlgDep.tameSymbol P.val)

/-- §1 of `notes/rational-general.md` (WP2). The tame symbol is onto and acts on degree-two
products by the local determinant. -/
theorem tame_symbol (P : Point k K) (d : Coordinate P) :
    Function.Surjective (tameSymbol P d) ∧
      ∀ a b : VQ K, residueIn P (tameSymbol P d (MilnorKQ.ι ⊥ a * MilnorKQ.ι ⊥ b)) =
        d.line (vq P b) • uq P a - d.line (vq P a) • uq P b := by sorry

/-- The determinant of transported classes modulo principal units vanishes on all Steinberg
pairs. Used in §1 of `notes/rational-general.md`. -/
def Tame (ψ : VQ K →ₗ[ℚ] VQ L) (P : Point l L) (d : Coordinate P) : Prop :=
  ∀ a b : Kˣ, (a : K) + b = 1 →
    d.line (vq P (ψ (ratCls (b : K)))) • uq P (ψ (ratCls (a : K))) =
      d.line (vq P (ψ (ratCls (a : K)))) • uq P (ψ (ratCls (b : K)))

/-- §1 of `notes/rational-general.md` (WP2). The degree-one part of a graded map satisfies the
local tame relation. -/
theorem tame_degOne (φ : MilnorKQ (⊥ : Subgroup Kˣ) →ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ) (P : Point l L) (d : Coordinate P) :
    Tame (MilnorKQ.degOne φ) P d := by sorry

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

/-- §1 of `notes/rational-general.md` (WP2). Constant classes inject into classes modulo
principal units at each point. -/
theorem constants_in_quotient (P : Point l L) :
    Function.Injective ((uq P).comp (push (algebraMap l L))) := by sorry

/-- §§1 and 11 of `notes/rational-general.md` (WP2). The value equivalence in the two coordinates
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

/-- §1 of `notes/rational-general.md` (WP2). The principal-unit quotient equivalence induces the
residue equivalence on the value kernels. -/
theorem residue_equiv {Q : Point k K} {P : Point l L} (A : AtPair ψ Q P) :
    ∃! ρ : VQ (κ Q) ≃ₗ[ℚ] VQ (κ P),
      ∀ w, residueIn P (ρ w) = A.onModPrincipal (residueIn Q w) := by sorry

/-- §1 of `notes/rational-general.md` (WP2). The local quotient squares transport rational
residues over nonzero constant fibres. -/
theorem fibre_rule (C : Horizontal k l ψ) (P : Point l L) :
    FibreRule ψ C.α (C.π P) P := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral
