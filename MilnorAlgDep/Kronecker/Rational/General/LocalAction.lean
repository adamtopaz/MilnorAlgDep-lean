module

public import MilnorAlgDep.Kronecker.Rational.General.Residue

/-!
# Local action of reconstruction

The signs and local maps of §11 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

namespace LocalAction

private theorem valuation_unit_iff (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) (x : Kˣ) :
    (C.π P).val.valuation x = 1 ↔ P.val.valuation (τ (x : K)) = 1 := by
  let y := Units.map (τ : K →+* L).toMonoidHom x
  change _ ↔ P.val.valuation (y : L) = 1
  rw [← vq_eq_zero (C.π P) x, ← vq_eq_zero P y]
  have h : (C.atPair P).onValue (vq (C.π P) (ratCls (x : K))) = r • vq P (ratCls (y : L)) := by
    rw [(C.atPair P).val_comm, hτ, map_smul]
    rfl
  rw [← (C.atPair P).onValue.map_eq_zero_iff, h, smul_eq_zero]
  simp [hr]

private theorem pullback (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) :
    (C.π P).val = P.val.comap (τ : K →+* L) := by
  have unit_iff (R : ValuationSubring K) (x : Kˣ) :
      x ∈ R.unitGroup ↔ (x : K) ∈ R ∧ (x : K)⁻¹ ∈ R := by
    rw [R.mem_unitGroup_iff, le_antisymm_iff, R.valuation.one_le_val_iff x.ne_zero,
      R.valuation_le_one_iff, R.valuation_le_one_iff]
  apply ValuationSubring.unitGroup_injective
  ext x
  rw [unit_iff (P.val.comap (τ : K →+* L)), ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, map_inv₀,
    ← P.val.valuation_le_one_iff, ← P.val.valuation_le_one_iff,
    ← P.val.valuation.one_le_val_iff ((map_ne_zero τ).2 x.ne_zero), ← le_antisymm_iff,
    (C.π P).val.mem_unitGroup_iff]
  exact valuation_unit_iff C τ hr hτ P x

end LocalAction

/-- §11 of `notes/rational-general.md` (WP7). The field isomorphism pulls back the valuation
rings and gives the common sign of all value scales. -/
theorem common_sign (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L)
    (a : Coordinate (C.π P)) (b : Coordinate P) :
    (C.π P).val = P.val.comap (τ : K →+* L) ∧
      ∀ c : ℚ, (∀ w, b.line ((C.atPair P).onValue w) = c * a.line w) →
        0 < c / r := by
  have hR := LocalAction.pullback C τ hr hτ P
  refine ⟨hR, fun c hc ↦ ?_⟩
  have hNontrivial : (C.π P).val.valuation.IsNontrivial := by
    simpa [ValuationSubring.eq_top_iff] using (C.π P).property.1
  obtain ⟨z, hz0, hz⟩ := hNontrivial.exists_lt_one
  let x : Kˣ := Units.mk0 z hz0
  let y := Units.map (τ : K →+* L).toMonoidHom x
  have hx : (C.π P).val.valuation (x : K) < 1 := hz
  have hy : P.val.valuation (y : L) < 1 := by
    rw [← P.val.mem_nonunits_iff, P.val.mem_nonunits_iff_or]
    right
    change (τ (x : K))⁻¹ ∉ P.val
    rw [← (C.π P).val.mem_nonunits_iff, (C.π P).val.mem_nonunits_iff_or] at hx
    have hxinv := hx.resolve_left x.ne_zero
    simpa only [hR, ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, map_inv₀] using hxinv
  have he := hc (vq (C.π P) (ratCls (x : K)))
  rw [(C.atPair P).val_comm, hτ, map_smul, map_smul, smul_eq_mul] at he
  have hmul : (c / r) * a.line (vq (C.π P) (ratCls (x : K))) =
      b.line (vq P (ratCls (y : L))) := by
    rw [div_mul_eq_mul_div, div_eq_iff hr]
    exact he.symm.trans (mul_comm _ _)
  apply pos_of_mul_pos_left _ ((a.positive x).2 hx).le
  rw [hmul]
  exact (b.positive y).2 hy

/-- §11 of `notes/rational-general.md` (WP7). The value equivalence is the rationalized action of
the field isomorphism multiplied by the common scale. -/
theorem value_action (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) :
    ∃! γ : G (C.π P) ≃ₗ[ℚ] G P,
      (∀ x : Kˣ, γ (vq (C.π P) (ratCls (x : K))) = vq P (ratCls (τ (x : K)))) ∧
      ∀ w, (C.atPair P).onValue w = r • γ w := by
  let γ := (C.atPair P).onValue.trans (LinearEquiv.smulOfNeZero ℚ (G P) r⁻¹ (inv_ne_zero hr))
  have hγ (w : G (C.π P)) : (C.atPair P).onValue w = r • γ w := by
    change (C.atPair P).onValue w = r • (r⁻¹ • (C.atPair P).onValue w)
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul]
  refine ⟨γ, ⟨fun x ↦ ?_, hγ⟩, fun γ' hγ' ↦ ?_⟩
  · apply smul_right_injective _ hr
    change r • _ = r • _
    rw [← hγ, (C.atPair P).val_comm, hτ, map_smul]
  · ext w
    exact smul_right_injective _ hr ((hγ'.2 w).symm.trans (hγ w))

/-- §11 of `notes/rational-general.md` (WP7). The residue field isomorphism commutes with
reduction of regular elements. Both evaluations are zero at corresponding poles, and the
action on rational residue classes includes the common scale. -/
theorem residue_action (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) :
    ∃ e : κ (C.π P) ≃+* κ P, (∀ x : K, e (value (C.π P) x) = value P (τ x)) ∧
      ∀ w, (C.atPair P).onModPrincipal (residueIn (C.π P) w) =
        residueIn P (r • push (e : κ (C.π P) →+* κ P) w) := by
  let Q := C.π P
  have hR := LocalAction.pullback C τ hr hτ P
  have hmem (x : K) : x ∈ Q.val ↔ τ x ∈ P.val := by
    change x ∈ (C.π P).val ↔ _
    rw [hR]
    rfl
  let f : Q.val ≃+* P.val := τ.restrict Q.val P.val hmem
  let e : κ Q ≃+* κ P := IsLocalRing.ResidueField.mapEquiv f
  have he (x : K) : e (value Q x) = value P (τ x) := by
    by_cases hx : x ∈ Q.val
    · rw [(value_spec Q).1 x hx, (value_spec P).1 (τ x) ((hmem x).1 hx)]
      rfl
    · have hy := mt (hmem x).2 hx
      rw [value, dite_eq_right hx, map_zero, value, dite_eq_right hy]
  refine ⟨e, he, fun w ↦ ?_⟩
  have hlinear : (C.atPair P).onModPrincipal.toLinearMap.comp (residueIn Q) =
      (residueIn P).comp (r • push (e : κ Q →+* κ P)) := by
    apply VOf.linearMap_ext
    intro a
    obtain ⟨u, hu⟩ := Q.val.surjective_unitGroupToResidueFieldUnits a
    let x : Kˣ := u.val
    let y := Units.map (τ : K →+* L).toMonoidHom x
    have hx : Q.val.valuation (x : K) = 1 := u.property
    have hy : P.val.valuation (y : L) = 1 := (LocalAction.valuation_unit_iff C τ hr hτ P x).1 hx
    have hxa : value Q (x : K) = (a : κ Q) := by
      have hxmem := (Q.val.valuation_le_one_iff (x : K)).1 hx.le
      rw [(value_spec Q).1 _ hxmem, ← hu]
      rfl
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.smul_apply]
    rw [← ratCls_units, ← hxa, (residue_exact Q).2.2 x hx, (C.atPair P).unit_comm, hτ,
      map_smul, push_ratCls]
    change r • uq P (ratCls (y : L)) = residueIn P (r • ratCls (e (value Q (x : K))))
    have hey : e (value Q (x : K)) = value P (y : L) := he _
    rw [hey, map_smul, (residue_exact P).2.2 y hy]
  exact LinearMap.congr_fun hlinear w

end MilnorAlgDep.Kronecker.RationalGeneral
