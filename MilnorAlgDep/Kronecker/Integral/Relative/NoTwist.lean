module

public import MilnorAlgDep.Kronecker.Integral.Relative.Tame
public import MilnorAlgDep.Kronecker.Integral.FunctionField.General

/-!
# Vanishing of twists modulo a torsion subgroup

This is the relative version of `MilnorK.eq_id_functionField`, used in Blueprint Theorem 11.18.
The relative tame symbol at a place shows that a torsion twist fixes principal units modulo
`H`, since reduction is injective on roots of unity. Two places then suffice by weak
approximation.
-/

@[expose] public section

namespace MilnorAlgDep.MilnorKRel

open WithZero TauCeti

section Local

variable {L : Type*} [Field L] {H : Subgroup Lˣ} {ψ : Lˣ →* Lˣ ⧸ H}

/-- A homomorphism to field units modulo `H` is Steinberg-compatible if the images of a pair
`a + b = 1` have zero product in the relative Milnor ring. -/
def IsSteinberg (ψ : Lˣ →* Lˣ ⧸ H) : Prop :=
  ∀ a b : Lˣ, (a : L) + b = 1 → ι H (.ofMul (ψ a)) * ι H (.ofMul (ψ b)) = 0

variable {v : Valuation L ℤᵐ⁰} (hH : H ≤ CommGroup.torsion Lˣ)
  (hμ : ∀ η : Lˣ, IsOfFinOrder η → v ((η : L) - 1) < 1 → η = 1)
  (hψ : ∀ x y : Lˣ, (y : Lˣ ⧸ H) = ψ x → IsOfFinOrder (y / x)) (hst : IsSteinberg ψ)

include hH hμ hψ hst

private theorem map_eq_mk_of_valuation_eq {w : Lˣ}
    (hw : v ((w : L) - 1) = exp (-1)) : ψ w = (w : Lˣ ⧸ H) := by
  have hlt : v ((w : L) - 1) < 1 := by rw [hw, exp_lt_one_iff]; decide
  have hwU := MilnorK.mem_principalUnits.2 hlt
  have hvw : v (w : L) = 1 := by
    convert Valuation.map_one_add_of_lt v hlt using 2
    ring
  have hx : v (1 - (w : L)) = exp (-1) := by
    rw [← neg_sub, Valuation.map_neg, hw]
  have hx0 : 1 - (w : L) ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact exp_ne_zero hx.symm
  let x : Lˣ := Units.mk0 (1 - (w : L)) hx0
  have hwx : (w : L) + x = 1 := by rw [Units.val_mk0]; ring
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := H) (ψ x)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (s := H) (ψ w)
  have val_eq {y z : Lˣ} (hz : (z : Lˣ ⧸ H) = ψ y) : v (z : L) = v (y : L) := by
    rw [← div_mul_cancel z y, Units.val_mul, map_mul,
      MilnorK.valuation_eq_one_of_isOfFinOrder v (hψ y z hz), one_mul]
  have haord : v.ord (a : L) = 1 := by
    rw [Valuation.ord_def, val_eq ha, Units.val_mk0, hx]
    simp
  let u : v.valuationSubring.unitGroup := ⟨b, (Valuation.mem_unitGroup_iff L v b).2
    ((val_eq hb).trans hvw)⟩
  have hvH : H ≤ v.valuationSubring.unitGroup := fun c hc ↦ (Valuation.mem_unitGroup_iff L v c).2
    (MilnorK.valuation_eq_one_of_isOfFinOrder v (hH hc))
  have hab : symbol H b a = 0 := by
    simpa only [symbol, hb, ha] using hst w x hwx
  have hm := tameSymbol_mem_of_symbol_eq_zero v H hvH hab
  change v.tameSymbol u a ∈ residueSubgroup v H at hm
  rw [v.tameSymbol_coe_left_of_ord_eq_one u haord] at hm
  obtain ⟨c, hc, he⟩ := hm
  have hres : v.valuationSubring.unitGroupToResidueFieldUnits (u / c) = 1 := by
    rw [map_div, he, div_self']
  have hpu : b / (c : Lˣ) ∈ MilnorK.principalUnits v :=
    MilnorK.mem_principalUnits.2
      (MilnorK.v_sub_one_lt_one_of_unitGroupToResidueFieldUnits_eq_one v hres)
  have hratio : (b / w) / (c : Lˣ) ∈ MilnorK.principalUnits v := by
    rw [div_right_comm]
    exact (MilnorK.principalUnits v).div_mem hpu hwU
  have hfin : IsOfFinOrder ((b / w) / (c : Lˣ)) :=
    (CommGroup.torsion Lˣ).div_mem (hψ w b hb) (hH hc)
  have heq := hμ _ hfin (MilnorK.mem_principalUnits.1 hratio)
  rw [div_eq_one] at heq
  rw [← hb, QuotientGroup.eq_iff_div_mem, heq]
  exact hc

private theorem map_eq_mk_of_mem_principalUnits (hv : Function.Surjective v) {u : Lˣ}
    (hu : u ∈ MilnorK.principalUnits v) : ψ u = (u : Lˣ ⧸ H) := by
  have hy := MilnorK.mem_principalUnits.1 hu
  rcases eq_or_lt_of_le (MilnorK.le_exp_neg_one_of_lt_one hy) with hy' | hy'
  · exact map_eq_mk_of_valuation_eq hH hμ hψ hst hy'
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  have hvπ : v (1 + π) = 1 :=
    Valuation.map_one_add_of_lt v (by rw [hπ, exp_lt_one_iff]; decide)
  have hπ0 : 1 + π ≠ 0 := fun h ↦ by rw [h, map_zero] at hvπ; exact zero_ne_one hvπ
  let w : Lˣ := Units.mk0 (1 + π) hπ0
  have hw : v ((w : L) - 1) = exp (-1) := by
    rw [Units.val_mk0, add_sub_cancel_left, hπ]
  have hu' : v ((↑(u / w) : L) - 1) = exp (-1) := by
    have he : (↑(u / w) : L) - 1 = ((u : L) - 1 - π) / (1 + π) := by
      rw [Units.val_div_eq_div_val, Units.val_mk0]
      field_simp
      ring
    rw [he, map_div₀, hvπ, div_one, v.map_sub_eq_of_lt_right (by rwa [hπ]), hπ]
  calc
    ψ u = ψ (w * (u / w)) := by rw [mul_div_cancel]
    _ = (u : Lˣ ⧸ H) := by
      rw [map_mul, map_eq_mk_of_valuation_eq hH hμ hψ hst hw,
        map_eq_mk_of_valuation_eq hH hμ hψ hst hu', ← QuotientGroup.mk_mul, mul_div_cancel]

end Local

/-- A Steinberg-compatible homomorphism `Lˣ → Lˣ/H` that agrees with the quotient map modulo
torsion is the quotient map when `L` is a one-variable function field and `H` is torsion.
The zero and pole of a transcendental element give two discrete valuations whose principal
units generate `Lˣ`. At both places reduction is injective on roots of unity. -/
theorem eq_mk_of_isSteinberg_functionField {l L : Type*} [Field l] [Field L] [Algebra l L]
    (hL : IsFunctionField l L) {H : Subgroup Lˣ} (hH : H ≤ CommGroup.torsion Lˣ)
    {ψ : Lˣ →* Lˣ ⧸ H} (hψ : ∀ x y : Lˣ, (y : Lˣ ⧸ H) = ψ x → IsOfFinOrder (y / x))
    (hst : IsSteinberg ψ) : ψ = QuotientGroup.mk' H := by
  obtain ⟨s, hs⟩ := hL.exists_transcendental
  obtain ⟨P, hP⟩ := Place.exists_ord_pos hL hs
  obtain ⟨Q, hQ⟩ := Place.exists_ord_neg hL hs
  have h₁ : P.valuation s < 1 := (P.valuation_lt_one_iff_ord_pos hs.ne_zero).2 hP
  have h₂ : 1 < Q.valuation s := by
    rw [Q.valuation_eq_exp_neg_ord hs.ne_zero, ← exp_zero, exp_lt_exp]
    omega
  ext x
  obtain ⟨y, hy₁, hy₂⟩ := MilnorK.exists_mem_principalUnits_div_mem h₁ h₂ x
  have e₁ := map_eq_mk_of_mem_principalUnits hH
    (fun _ hη h ↦ Kronecker.FunctionFieldCurve.eq_one_of_isOfFinOrder P hη h) hψ hst
    P.valuation_surjective hy₁
  have e₂ := map_eq_mk_of_mem_principalUnits hH
    (fun _ hη h ↦ Kronecker.FunctionFieldCurve.eq_one_of_isOfFinOrder Q hη h) hψ hst
    Q.valuation_surjective hy₂
  rw [← mul_div_cancel y x, map_mul, map_mul, e₁, e₂]
  rfl

end MilnorAlgDep.MilnorKRel
