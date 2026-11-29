module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import MilnorAlgDep.Kronecker.Integral.Relative.NoTwist
public import MilnorAlgDep.Milnor.Integral.Relative.Lattice

/-!
# Integral lifting from two horizontal places

The local sign and twist-vanishing interfaces for Part C of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.MilnorKRel

open WithZero TauCeti VOf

variable {K L : Type*} [Field K] [Field L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- Two valuations with different valuation rings, both trivial on the base `l` and
surjective onto `ℤᵐ⁰`. On nonzero elements the latter gives integer orders and a
uniformizer at each place. This is the hypothesis of Part C of
`notes/relative-general.md`. -/
def TwoPlaces (l : Type*) [Field l] (L : Type*) [Field L] [Algebra l L] : Prop :=
  ∃ v w : Valuation L ℤᵐ⁰, Function.Surjective v ∧ Function.Surjective w ∧
    v.IsTrivialOn l ∧ w.IsTrivialOn l ∧ v.valuationSubring ≠ w.valuationSubring

/-- Two normalized places trivial on the rationals imply positive absolute transcendence
degree. A single such place already suffices. -/
theorem nonalgebraic_of_places [CharZero L] (h : TwoPlaces ℚ L) :
    ¬ Algebra.IsAlgebraic ℚ L := by
  intro halg
  obtain ⟨v, _, hv, _, htriv, _, _⟩ := h
  obtain ⟨x, hx⟩ := hv (exp (-1))
  have hx0 : x ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hx
    exact exp_ne_zero hx.symm
  have hrat (q : ℚ) : algebraMap ℚ L q ∈ v.valuationSubring :=
    (v.mem_valuationSubring_iff _).2 (Valuation.IsTrivialOn.valuation_algebraMap_le_one v q)
  have hone := v.isEquiv_valuation_valuationSubring.eq_one_iff_eq_one.mpr
    (ValuationExt.valuation_eq_one_of_isAlgebraic hrat (halg.isAlgebraic x) hx0)
  have hlt : v x < 1 := by rw [hx, exp_lt_one_iff]; decide
  exact hlt.ne hone

/-- For a graded integral equivalence satisfying the rational unit formula for `τ` and `r`, a
surjective discrete target valuation trivial on `H'` forces `r = 1 ∨ r = -1`.
See Part C (The scale) of `notes/relative-general.md`. -/
theorem one_place_sign (v : Valuation L ℤᵐ⁰) (hv : Function.Surjective v)
    (hH : H' ≤ v.valuationSubring.unitGroup) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) (τ : K ≃+* L) (r : ℚˣ)
    (h : ∀ x : Kˣ, VOf.ofQuot H' (.ofMul (MilnorKRel.degOneEquiv φ hφ x)) =
      (r : ℚ) • VOf.cls H' (.ofMul (onUnits τ x))) :
    r = 1 ∨ r = -1 := by
  let order : Additive Lˣ →+ ℤ :=
    AddMonoidHom.mk' (fun x ↦ v.ord (x.toMul : L)) (fun x y ↦
      v.ord_units_mul x.toMul y.toMul)
  have horder : Function.Surjective order := by
    intro n
    obtain ⟨x, hx⟩ := hv (exp (-n))
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact exp_ne_zero hx.symm
    exact ⟨.ofMul (Units.mk0 x hx0), by simp [order, Valuation.ord_def, hx]⟩
  have hzero (c : Lˣ) (hc : c ∈ H') : order (.ofMul c) = 0 := by
    have hc' := (Valuation.mem_unitGroup_iff L v c).1 (hH hc)
    simp [order, Valuation.ord_def, hc']
  have hr := eq_one_or_eq_neg_one_of_ofQuot_eq_smul (degOneEquiv φ hφ).surjective τ.surjective h
    (fun _ hp ↦ exists_forall_cls_ne_nsmul_of_surjective order horder hzero hp.two_le)
  exact hr.imp Units.ext Units.ext

namespace TwoPlaces

/-- A valuation trivial on the base takes value one on all constant units. -/
private theorem valuation_eq_one_of_mem_constUnits {l : Subfield L} {v : Valuation L ℤᵐ⁰}
    (htriv : v.IsTrivialOn l) {c : Lˣ} (hc : c ∈ constUnits l L) : v (c : L) = 1 :=
  htriv.eq_one ⟨c, mem_constUnits_subfield.1 hc⟩ (fun h ↦ c.ne_zero (congrArg Subtype.val h))

section Local

variable {l : Subfield L} {v : Valuation L ℤᵐ⁰} {f : Lˣ →* Lˣ ⧸ H'}
    (htriv : v.IsTrivialOn l) (hH : Subgroup.sat H' ≤ constUnits l L) (hf : IsSteinberg f)
    (herr : ∀ x y : Lˣ, (y : Lˣ ⧸ H') = f x → y / x ∈ Subgroup.sat H')

include htriv hH hf herr

-- TODO(move): generalizes the order-one step in `Integral/Relative/NoTwist.lean`.
/-- A Steinberg-compatible map with constant saturation error agrees with the quotient on
principal units at depth one. -/
private theorem map_eq_mk_of_valuation_eq {w : Lˣ}
    (hw : v ((w : L) - 1) = exp (-1)) : f w = (w : Lˣ ⧸ H') := by
  have hlt : v ((w : L) - 1) < 1 := by rw [hw, exp_lt_one_iff]; decide
  have hvw : v (w : L) = 1 := by
    convert v.map_one_add_of_lt hlt using 2
    ring
  have hx : v (1 - (w : L)) = exp (-1) := by
    rw [← neg_sub, Valuation.map_neg, hw]
  have hx0 : 1 - (w : L) ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact exp_ne_zero hx.symm
  let x : Lˣ := Units.mk0 (1 - (w : L)) hx0
  have hwx : (w : L) + x = 1 := by rw [Units.val_mk0]; ring
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (s := H') (f x)
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (s := H') (f w)
  have val_eq {y z : Lˣ} (hz : (z : Lˣ ⧸ H') = f y) : v (z : L) = v (y : L) := by
    rw [← div_mul_cancel z y, Units.val_mul, map_mul,
      valuation_eq_one_of_mem_constUnits htriv (hH (herr y z hz)), one_mul]
  have haord : v.ord (a : L) = 1 := by
    rw [Valuation.ord_def, val_eq ha, Units.val_mk0, hx]
    simp
  let u : v.valuationSubring.unitGroup :=
    ⟨b, (Valuation.mem_unitGroup_iff L v b).2 ((val_eq hb).trans hvw)⟩
  have hvH : H' ≤ v.valuationSubring.unitGroup := fun c hc ↦
    (Valuation.mem_unitGroup_iff L v c).2
      (valuation_eq_one_of_mem_constUnits htriv (hH (Subgroup.le_sat H' hc)))
  have hab : symbol H' b a = 0 := by
    simpa only [symbol, hb, ha] using hf w x hwx
  have hm := tameSymbol_mem_of_symbol_eq_zero v H' hvH hab
  change v.tameSymbol u a ∈ residueSubgroup v H' at hm
  rw [v.tameSymbol_coe_left_of_ord_eq_one u haord] at hm
  obtain ⟨c, hc, he⟩ := hm
  have hres : v.valuationSubring.unitGroupToResidueFieldUnits (u / c) = 1 := by
    rw [map_div, he, div_self']
  have hpu : b / (c : Lˣ) ∈ MilnorK.principalUnits v :=
    MilnorK.mem_principalUnits.2
      (MilnorK.v_sub_one_lt_one_of_unitGroupToResidueFieldUnits_eq_one v hres)
  have hratio : (b / w) / (c : Lˣ) ∈ MilnorK.principalUnits v := by
    rw [div_right_comm]
    exact (MilnorK.principalUnits v).div_mem hpu (MilnorK.mem_principalUnits.2 hlt)
  have hratioConst := hH ((Subgroup.sat H').div_mem (herr w b hb) (Subgroup.le_sat H' hc))
  have hconst := l.sub_mem (mem_constUnits_subfield.1 hratioConst) l.one_mem
  have hsub : ((↑((b / w) / (c : Lˣ)) : L) - 1) = 0 := by
    by_contra hne
    have hone := htriv.eq_one ⟨_, hconst⟩ (fun h ↦ hne (congrArg Subtype.val h))
    exact (MilnorK.mem_principalUnits.1 hratio).ne hone
  have heq : (b / w) / (c : Lˣ) = 1 := Units.ext (sub_eq_zero.1 hsub)
  rw [div_eq_one] at heq
  rw [← hb, QuotientGroup.eq_iff_div_mem, heq]
  exact hc

-- TODO(move): generalizes the principal-unit step in `Integral/Relative/NoTwist.lean`.
/-- Agreement at depth one implies agreement on the entire principal unit group. -/
private theorem map_eq_mk_of_mem_principalUnits (hv : Function.Surjective v) {u : Lˣ}
    (hu : u ∈ MilnorK.principalUnits v) : f u = (u : Lˣ ⧸ H') := by
  have hy := MilnorK.mem_principalUnits.1 hu
  rcases eq_or_lt_of_le (MilnorK.le_exp_neg_one_of_lt_one hy) with hy' | hy'
  · exact map_eq_mk_of_valuation_eq htriv hH hf herr hy'
  obtain ⟨π, hπ⟩ := hv (exp (-1))
  have hvπ : v (1 + π) = 1 :=
    v.map_one_add_of_lt (by rw [hπ, exp_lt_one_iff]; decide)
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
    f u = f (w * (u / w)) := by rw [mul_div_cancel]
    _ = (u : Lˣ ⧸ H') := by
      rw [map_mul, map_eq_mk_of_valuation_eq htriv hH hf herr hw,
        map_eq_mk_of_valuation_eq htriv hH hf herr hu', ← QuotientGroup.mk_mul, mul_div_cancel]

end Local

end TwoPlaces

/-- A Steinberg map with error in the saturation is the canonical quotient map
when the saturation is constant at two distinct discrete places.
See Part C (The residual error and two principal-unit groups) of `notes/relative-general.md`.
Proof package U. -/
theorem kill_twist (l : Subfield L) (hH : Subgroup.sat H' ≤ constUnits l L)
    (places : TwoPlaces l L) (f : Lˣ →* Lˣ ⧸ H') (hf : MilnorKRel.IsSteinberg f)
    (herr : ∀ x y : Lˣ, (y : Lˣ ⧸ H') = f x → y / x ∈ Subgroup.sat H') :
    f = QuotientGroup.mk' H' := by
  obtain ⟨v, w, hv, hw, hvtriv, hwtriv, hne⟩ := places
  obtain ⟨a, hav, haw⟩ := MilnorK.exists_valuation_lt_one_lt hv hw hne
  ext x
  obtain ⟨y, hyv, hyw⟩ := MilnorK.exists_mem_principalUnits_div_mem hav haw x
  have e₁ := TwoPlaces.map_eq_mk_of_mem_principalUnits hvtriv hH hf herr hv hyv
  have e₂ := TwoPlaces.map_eq_mk_of_mem_principalUnits hwtriv hH hf herr hw hyw
  rw [← mul_div_cancel y x, map_mul, map_mul, e₁, e₂]
  rfl

namespace TwoPlaces

-- TODO(move): generalizes the scalar-one assembly in `Integral/Relative/Main.lean`.
/-- An integral isomorphism with scalar-one rational formula is the induced field map, with exact
denominator transport. -/
private theorem eq_mapEquiv_of_ofQuot_eq (l : Subfield L)
    (hH : Subgroup.sat H' ≤ constUnits l L) (places : TwoPlaces l L)
    {φ : MilnorKRel H ≃+* MilnorKRel H'} (hφ : IsGraded φ.toRingHom) (τ : K ≃+* L)
    (h : ∀ x : Kˣ, ofQuot H' (.ofMul (degOneEquiv φ hφ x)) =
      cls H' (.ofMul (onUnits τ x))) :
    ∃ hτ : H'.comap (onUnits τ) = H, φ = mapEquiv τ hτ := by
  let e : Kˣ ≃* Lˣ := Units.mapEquiv τ.toMulEquiv
  let f : Lˣ →* Lˣ ⧸ H' :=
    (degOneEquiv φ hφ).toMonoidHom.comp ((QuotientGroup.mk' H).comp e.symm.toMonoidHom)
  have hf (x : Kˣ) : f (e x) = degOneEquiv φ hφ x := by
    change degOneEquiv φ hφ (e.symm (e x) : Kˣ ⧸ H) = _
    rw [e.symm_apply_apply]
  have hst : IsSteinberg f := by
    intro a b hab
    obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    change τ (x : K) + τ (y : K) = 1 at hab
    have hxy : (x : K) + y = 1 := τ.injective (by
      simpa only [map_add, map_one] using hab)
    rw [hf, hf, ← apply_ι_ofMul φ hφ, ← apply_ι_ofMul φ hφ, ← map_mul,
      ι_mul_ι_eq_zero H hxy, map_zero]
  have herr (a b : Lˣ) (hb : (b : Lˣ ⧸ H') = f a) : b / a ∈ Subgroup.sat H' := by
    obtain ⟨x, rfl⟩ := e.surjective a
    rw [hf] at hb
    have hcls := h x
    rw [← hb, ofQuot_mk] at hcls
    rw [← cls_eq_zero_iff_mem_sat, cls_div, sub_eq_zero]
    exact hcls
  have heq := kill_twist l hH places f hst herr
  have hdeg (x : Kˣ) : degOneEquiv φ hφ x = (e x : Lˣ ⧸ H') := by
    rw [← hf, heq]
    rfl
  have hcomap : H'.comap (onUnits τ) = H := by
    ext x
    change e x ∈ H' ↔ x ∈ H
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.eq_one_iff, ← hdeg,
      map_eq_one_iff _ (degOneEquiv φ hφ).injective]
  exact ⟨hcomap, eq_mapEquiv_of_apply_ι hcomap fun x ↦ by
    rw [apply_ι_ofMul φ hφ, hdeg]
    rfl⟩

end TwoPlaces

/-- Suppose a graded integral isomorphism satisfies a rational formula on actual units for a
field isomorphism and a nonzero rational scalar. If the target saturation is contained in the
base units and there are two distinct normalized target valuations trivial on that base, the
field isomorphism transports the actual denominators and the integral map is the field map with
degree sign given by the scalar. See Part C of `notes/relative-general.md`. This result is
outside the blueprint. -/
theorem twoPlaceUpgrade (l : Subfield L) (hH : Subgroup.sat H' ≤ constUnits l L)
    (places : TwoPlaces l L) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) (τ : K ≃+* L) (r : ℚˣ)
    (h : ∀ x : Kˣ, VOf.ofQuot H' (.ofMul (MilnorKRel.degOneEquiv φ hφ x)) =
      (r : ℚ) • VOf.cls H' (.ofMul (onUnits τ x))) :
    ∃ hτ : H'.comap (onUnits τ) = H,
      (r = 1 ∧ φ = MilnorKRel.mapEquiv τ hτ) ∨
      (r = -1 ∧ φ = (MilnorKRel.mapEquiv τ hτ).trans (MilnorKRel.negDeg H')) := by
  have hsign : r = 1 ∨ r = -1 := by
    obtain ⟨v, _, hv, _, htriv, _, _⟩ := places
    have hvH : H' ≤ v.valuationSubring.unitGroup := fun c hc ↦
      (Valuation.mem_unitGroup_iff L v c).2
        (TwoPlaces.valuation_eq_one_of_mem_constUnits htriv (hH (Subgroup.le_sat H' hc)))
    exact one_place_sign v hv hvH φ hφ τ r h
  rcases hsign with rfl | rfl
  · obtain ⟨hτ, heq⟩ := TwoPlaces.eq_mapEquiv_of_ofQuot_eq l hH places hφ τ
      (by simpa only [Units.val_one, one_smul] using h)
    exact ⟨hτ, Or.inl ⟨rfl, heq⟩⟩
  · let φ' := φ.trans (negDeg H')
    have hφ' : IsGraded φ'.toRingHom := isGraded_trans_negDeg hφ
    have hdeg (x : Kˣ) : degOneEquiv φ' hφ' x = (degOneEquiv φ hφ x)⁻¹ := by
      apply degOneEquiv_eq_of_apply_ι φ' hφ'
      rw [RingEquiv.trans_apply, apply_ι_ofMul φ hφ, negDeg_ι, ofMul_inv, map_neg]
    have hcls (x : Kˣ) : ofQuot H' (.ofMul (degOneEquiv φ' hφ' x)) =
        cls H' (.ofMul (onUnits τ x)) := by
      rw [hdeg, ofMul_inv, map_neg, h]
      change -((-1 : ℚ) • cls H' (.ofMul (onUnits τ x))) = _
      rw [neg_one_smul, neg_neg]
    obtain ⟨hτ, heq⟩ := TwoPlaces.eq_mapEquiv_of_ofQuot_eq l hH places hφ' τ hcls
    refine ⟨hτ, Or.inr ⟨rfl, ?_⟩⟩
    calc
      φ = φ'.trans (negDeg H') := by
        ext x
        exact (RingHom.congr_fun (negDegHom_comp_negDegHom (H := H')) (φ x)).symm
      _ = (mapEquiv τ hτ).trans (negDeg H') := by rw [heq]

end MilnorAlgDep.MilnorKRel
