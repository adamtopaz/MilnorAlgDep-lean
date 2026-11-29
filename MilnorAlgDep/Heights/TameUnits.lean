module

public import MilnorAlgDep.Heights.IntegralDefs
public import MilnorAlgDep.Kronecker.Integral.Relative.Tame

/-!
# The relative tame test for principal units

The integral principal-unit test for relative Milnor rings (Lemma 9 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open WithZero
open MilnorKRel

variable {F E : Type*} [Field F] [Field E] {B : Subgroup Fˣ} {C : Subgroup Eˣ}

namespace TameUnits

/-- For a vanishing symbol with orders `±1` and `0`, the second entry can be
represented by a principal unit modulo `C`. -/
private theorem mem_image_of_symbol_eq_zero (w : Valuation E ℤᵐ⁰)
    (hC : C ≤ w.valuationSubring.unitGroup) (s : ℤˣ) {a b : Eˣ}
    (ha : w.ord (a : E) = (s : ℤ)) (hb : w.ord (b : E) = 0)
    (hab : symbol C a b = 0) : (b : Eˣ ⧸ C) ∈ U1image w C := by
  have hlog : log (w (b : E)) = 0 := by
    simpa only [Valuation.ord_def, neg_eq_zero] using hb
  have hval : w (b : E) = 1 := by
    rw [← exp_log (w.ne_zero_iff.mpr b.ne_zero), hlog, exp_zero]
  let u : w.valuationSubring.unitGroup := ⟨b, (Valuation.mem_unitGroup_iff E w b).2 hval⟩
  have htame := tameSymbol_mem_of_symbol_eq_zero w C hC hab
  change w.tameSymbol a u ∈ residueSubgroup w C at htame
  rw [w.tameSymbol_coe_right, ha] at htame
  have hmem : w.valuationSubring.unitGroupToResidueFieldUnits u ∈ residueSubgroup w C := by
    rcases Int.units_eq_one_or s with rfl | rfl
    · simpa using (residueSubgroup w C).inv_mem htame
    · simpa using htame
  obtain ⟨c, hc, hres⟩ := hmem
  have hquot : w.valuationSubring.unitGroupToResidueFieldUnits (u / c) = 1 := by
    rw [map_div, hres, div_self']
  refine ⟨b / (c : Eˣ), MilnorK.mem_principalUnits.2
    (MilnorK.v_sub_one_lt_one_of_unitGroupToResidueFieldUnits_eq_one w hquot), ?_⟩
  change ((b / (c : Eˣ) : Eˣ) : Eˣ ⧸ C) = (b : Eˣ ⧸ C)
  rw [QuotientGroup.mk_div, (QuotientGroup.eq_one_iff (c : Eˣ)).2 hc, div_one]

/-- The relative tame test gives the forward inclusion on principal-unit images. -/
private theorem map_le (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (hv : Function.Surjective v) (hC : C ≤ w.valuationSubring.unitGroup)
    (φ : MilnorKRel B ≃+* MilnorKRel C) (hφ : IsGraded φ.toRingHom) (s : ℤˣ)
    (ho : ∀ (x : Fˣ) (y : Eˣ), degOneEquiv φ hφ (x : Fˣ ⧸ B) = (y : Eˣ ⧸ C) →
      w.ord (y : E) = (s : ℤ) * v.ord (x : F)) :
    (U1image v B).map (degOneEquiv φ hφ).toMonoidHom ≤ U1image w C := by
  have hsmall : exp (-1 : ℤ) < 1 := exp_lt_one_iff.2 (by decide)
  have map_depth_one {u : Fˣ} (hu : v ((u : F) - 1) = exp (-1)) :
      degOneEquiv φ hφ (u : Fˣ ⧸ B) ∈ U1image w C := by
    have ht : v (1 - (u : F)) = exp (-1) := by
      rw [← neg_sub, Valuation.map_neg, hu]
    let t : Fˣ := Units.mk0 (1 - (u : F)) (v.ne_zero_iff.mp (ht ▸ exp_ne_zero))
    have htu : (t : F) + u = 1 := by rw [Units.val_mk0, sub_add_cancel]
    have htv : v.ord (t : F) = 1 := by
      rw [Valuation.ord_def, Units.val_mk0, ht]
      simp
    have huv : v (u : F) = 1 := by
      rw [← v.map_one]
      exact v.map_eq_of_sub_lt (by rwa [hu, v.map_one])
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := C) (degOneEquiv φ hφ t)
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (s := C) (degOneEquiv φ hφ u)
    have hab : symbol C a b = 0 := by
      have h := congrArg φ (symbol_eq_zero B htu)
      simpa only [symbol, map_mul, map_zero, apply_ι_ofMul φ hφ, ← ha, ← hb] using h
    have haord : w.ord (a : E) = (s : ℤ) := by
      rw [ho t a ha.symm, htv, mul_one]
    have hbord : w.ord (b : E) = 0 := by
      rw [ho u b hb.symm, Valuation.ord_def, huv, log_one, neg_zero, mul_zero]
    rw [← hb]
    exact mem_image_of_symbol_eq_zero w hC s haord hbord hab
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, rfl⟩ := hx
  change degOneEquiv φ hφ (u : Fˣ ⧸ B) ∈ U1image w C
  rcases eq_or_lt_of_le (MilnorK.le_exp_neg_one_of_lt_one (MilnorK.mem_principalUnits.1 hu)) with
    h | h
  · exact map_depth_one h
  -- Multiply a deeper unit by `1 + π` to obtain a unit of depth one.
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  have hval : v (1 + π) = 1 := v.map_one_add_of_lt (hπ ▸ hsmall)
  let q : Fˣ := Units.mk0 (1 + π) (v.ne_zero_iff.mp (hval ▸ one_ne_zero))
  have hq : v ((q : F) - 1) = exp (-1) := by rw [Units.val_mk0, add_sub_cancel_left, hπ]
  have huv : v (u : F) = 1 := (Valuation.mem_unitGroup_iff F v u).1
    (v.valuationSubring.principal_units_le_units hu)
  have hprod : v (((u * q : Fˣ) : F) - 1) = exp (-1) := by
    have hπu : v ((u : F) * π) = exp (-1) := by rw [map_mul, huv, one_mul, hπ]
    rw [Units.val_mul, Units.val_mk0,
      show (u : F) * (1 + π) - 1 = ((u : F) - 1) + (u : F) * π by ring,
      v.map_add_eq_of_lt_right (by rwa [hπu]), hπu]
  have hdiv := (U1image w C).div_mem (map_depth_one hprod) (map_depth_one hq)
  simpa only [QuotientGroup.mk_mul, map_mul, mul_div_cancel_right] using hdiv

end TameUnits

/-- For surjective discrete valuations and subgroups of their valuation units, a graded integral
isomorphism matching primitive orders up to sign transports the quotient image of the
principal units onto its counterpart. Part of Lemma 9 of `notes/heights.md` (package W6). -/
theorem tame_first_units (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (hB : B ≤ v.valuationSubring.unitGroup) (hC : C ≤ w.valuationSubring.unitGroup)
    (φ : MilnorKRel B ≃+* MilnorKRel C) (hφ : IsGraded φ.toRingHom) (s : ℤˣ)
    (ho : ∀ (x : Fˣ) (y : Eˣ), degOneEquiv φ hφ (x : Fˣ ⧸ B) = (y : Eˣ ⧸ C) →
      w.ord (y : E) = (s : ℤ) * v.ord (x : F)) :
    (U1image v B).map (degOneEquiv φ hφ).toMonoidHom = U1image w C := by
  refine le_antisymm (TameUnits.map_le v w hv hC φ hφ s ho) ?_
  rw [Subgroup.map_equiv_eq_comap_symm', ← Subgroup.map_le_iff_le_comap,
    ← degOneEquiv_symm φ hφ]
  apply TameUnits.map_le w v hw hB φ.symm hφ.symm s⁻¹
  intro y x hxy
  rw [degOneEquiv_symm φ hφ] at hxy
  have hyx := ((degOneEquiv φ hφ).symm_apply_eq.mp hxy).symm
  rw [ho x y hyx, s.inv_mul_cancel_left]

end MilnorAlgDep.Heights
