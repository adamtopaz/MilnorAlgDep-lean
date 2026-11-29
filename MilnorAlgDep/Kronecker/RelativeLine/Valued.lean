module

public import MilnorAlgDep.Kronecker.RelativeLine.Permutation
public import MilnorAlgDep.Char0.DLog
public import MilnorAlgDep.Kronecker.Rational.General.Interfaces

/-!
# The rational line modulo valuation units

The nongeometric automorphism and horizontal visibility in Part A of
`notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RelativeLine

open MilnorKQ (UnitFormula)

variable {k : Type*} [Field k]

namespace Valued

-- TODO(move): Generalize RationalGeneral.Point.exists_small_unit to proper valuation subrings.
/-- A proper valuation subring admits a nonzero element with value strictly less than one. -/
private theorem exists_small_unit (O : ValuationSubring k) (hO : O ≠ ⊤) :
    ∃ u : kˣ, O.valuation u < 1 := by
  rw [Ne, ValuationSubring.eq_top_iff, not_not, Valuation.isNontrivial_iff_exists_lt_one] at hO
  obtain ⟨u, hu₀, hu⟩ := hO
  exact ⟨Units.mk0 u hu₀, hu⟩

/-- Translation on twice the maximal ideal preserves the valuation of all differences, fixes one
and two, and moves zero. -/
private theorem ballTranslation [CharZero k] (O : ValuationSubring k) (hO : O ≠ ⊤) :
    ∃ j : k ≃ k, j 0 ≠ 0 ∧ j 1 = 1 ∧ j 2 = 2 ∧
      ∀ a b : k, a ≠ b → ∃ u ∈ O.unitGroup, j a - j b = (u : k) * (a - b) := by
  classical
  obtain ⟨u, hu⟩ := exists_small_unit O hO
  let v := O.valuation
  -- The ball is the maximal ideal scaled by 2.
  let B (x : k) := v x < v 2
  let δ : k := 2 * (u : k)
  have hv₂ : 0 < v (2 : k) :=
    pos_iff_ne_zero.2 ((map_ne_zero v).2 two_ne_zero)
  have hδ : B δ := by
    change v (2 * (u : k)) < v 2
    simpa only [map_mul, mul_one] using mul_lt_mul_of_pos_left hu hv₂
  let j : k ≃ k :=
    { toFun x := if B x then x + δ else x
      invFun x := if B x then x - δ else x
      left_inv x := by
        by_cases hx : B x
        · have ha : B (x + δ) := v.map_add_lt hx hδ
          simp only [ite_eq_left hx, ite_eq_left ha, add_sub_cancel_right]
        · simp only [ite_eq_right hx]
      right_inv x := by
        by_cases hx : B x
        · have hs : B (x - δ) := v.map_sub_lt hx hδ
          simp only [ite_eq_left hx, ite_eq_left hs, sub_add_cancel]
        · simp only [ite_eq_right hx] }
  have hzero : B 0 := by
    change v 0 < v 2
    rw [map_zero]
    exact hv₂
  have hone : ¬ B 1 := by
    have htwo : v (2 : k) ≤ v 1 := by
      simpa only [one_add_one_eq_two, max_self] using v.map_add 1 1
    exact not_lt_of_ge htwo
  have htwo : ¬ B 2 := lt_irrefl _
  refine ⟨j, ?_, ?_, ?_, fun a b hab ↦ ?_⟩
  · change (if B 0 then 0 + δ else 0) ≠ 0
    rw [ite_eq_left hzero, zero_add]
    exact mul_ne_zero two_ne_zero u.ne_zero
  · exact ite_eq_right hone
  · exact ite_eq_right htwo
  · have hval : v (j a - j b) = v (a - b) := by
      change v ((if B a then a + δ else a) - (if B b then b + δ else b)) = _
      by_cases ha : B a <;> by_cases hb : B b
      · rw [ite_eq_left ha, ite_eq_left hb, add_sub_add_right_eq_sub]
      · rw [ite_eq_left ha, ite_eq_right hb]
        apply v.map_eq_of_sub_lt
        rw [show a + δ - b - (a - b) = δ by ring,
          v.map_sub_eq_of_lt_right (ha.trans_le (le_of_not_gt hb))]
        exact hδ.trans_le (le_of_not_gt hb)
      · rw [ite_eq_right ha, ite_eq_left hb]
        apply v.map_eq_of_sub_lt
        rw [show a - (b + δ) - (a - b) = -δ by ring, Valuation.map_neg,
          v.map_sub_eq_of_lt_left (hb.trans_le (le_of_not_gt ha))]
        exact hδ.trans_le (le_of_not_gt ha)
      · rw [ite_eq_right ha, ite_eq_right hb]
    let q := Units.mk0 ((j a - j b) / (a - b))
      (div_ne_zero (sub_ne_zero.2 (j.injective.ne hab)) (sub_ne_zero.2 hab))
    refine ⟨q, (O.mem_unitGroup_iff q).2 ?_, ?_⟩
    · change v ((j a - j b) / (a - b)) = 1
      rw [v.map_div, hval, div_self ((map_ne_zero v).2 (sub_ne_zero.2 hab))]
    · exact (div_mul_cancel₀ (j a - j b) (sub_ne_zero.2 hab)).symm

/-- An equality on integral generators gives the corresponding equality after rationalizing degree
one. -/
private theorem ratAction {F : Type*} [Field F] {H : Subgroup Fˣ}
    {φ : MilnorKRel H ≃+* MilnorKRel H} (hφ : MilnorKRel.IsGraded φ.toRingHom)
    {x y : Fˣ}
    (h : φ (MilnorKRel.ι H (.ofMul (x : Fˣ ⧸ H))) =
      MilnorKRel.ι H (.ofMul (y : Fˣ ⧸ H))) :
    MilnorKQ.degOne (MilnorKRel.ratAlgEquiv φ).toAlgHom (VOf.cls H (.ofMul x)) =
      VOf.cls H (.ofMul y) := by
  rw [MilnorKRel.degOne_ratAlgEquiv_cls hφ,
    MilnorKRel.degOneEquiv_eq_of_apply_ι φ hφ h, VOf.ofQuot_mk]

open KaehlerDifferential in
/-- Logarithmic differentials at the two fixed labels and the moved zero rule out the scaled field
formula. -/
private theorem noFormula [CharZero k] (J : Subgroup kˣ) (j : k ≃ k)
    (hzero : j 0 ≠ 0) (hone : j 1 = 1) (htwo : j 2 = 2)
    {φ : MilnorKRel (lineGroup J) ≃+* MilnorKRel (lineGroup J)}
    (hφ : MilnorKRel.IsGraded φ.toRingHom)
    (hf : ∀ a, φ (MilnorKRel.ι (lineGroup J) (.ofMul (factor a : (RatFunc k)ˣ ⧸ _))) =
      MilnorKRel.ι (lineGroup J) (.ofMul (factor (j a) : (RatFunc k)ˣ ⧸ _)))
    (τ : RatFunc k ≃+* RatFunc k) (r : ℚ) :
    ¬ UnitFormula (MilnorKRel.ratAlgEquiv φ) τ r := by
  intro h
  have hle : lineGroup J ≤ constUnits k (RatFunc k) := by
    rintro _ ⟨c, -, rfl⟩
    exact ⟨c, rfl⟩
  have hlog (a : k) :
      dlogL k (RatFunc.X - RatFunc.C (j a)) =
        (r : RatFunc k) • dlogL k (τ (RatFunc.X - RatFunc.C a)) := by
    have e := h (factor a)
    rw [ratAction hφ (hf a)] at e
    have e' := congrArg (fun z ↦ dlog k (RatFunc k) (VOf.proj hle z)) e
    have hτ : (onUnits τ (factor a) : RatFunc k) = τ (RatFunc.X - RatFunc.C a) := rfl
    simp only [VOf.proj_cls, map_smul, dlog_smul, dlog_cls, hτ] at e'
    exact e'
  let X : RatFunc k := RatFunc.X
  let Y := τ X
  let d := D k (RatFunc k)
  let ω := (r : RatFunc k) • d Y
  have hdC (a : k) : d (RatFunc.C a) = 0 := d.map_algebraMap a
  have hcross (a : k) (ha : τ (RatFunc.C a) = RatFunc.C a) :
      (Y - RatFunc.C a) • d X = (X - RatFunc.C (j a)) • ω := by
    have hx : X - RatFunc.C (j a) ≠ 0 := (factor (j a)).ne_zero
    have hy : Y - RatFunc.C a ≠ 0 := by
      have hx' : X - RatFunc.C a ≠ 0 := (factor a).ne_zero
      rw [← ha, ← map_sub, ← map_zero τ]
      exact τ.injective.ne hx'
    have e := hlog a
    change dlogL k (X - RatFunc.C (j a)) = (r : RatFunc k) •
      dlogL k (τ (X - RatFunc.C a)) at e
    rw [map_sub, ha] at e
    have e' := congrArg (fun z ↦ ((X - RatFunc.C (j a)) * (Y - RatFunc.C a)) • z) e
    simp only [dlogL_def, smul_smul] at e'
    have hleft : (X - RatFunc.C (j a)) * (Y - RatFunc.C a) *
        (X - RatFunc.C (j a))⁻¹ = Y - RatFunc.C a := by field_simp
    have hright : (X - RatFunc.C (j a)) * (Y - RatFunc.C a) *
        ((r : RatFunc k) * (Y - RatFunc.C a)⁻¹) = (X - RatFunc.C (j a)) * (r : RatFunc k) := by
      field_simp
    rw [hleft, hright, ← smul_smul, map_sub, hdC, sub_zero, map_sub, hdC, sub_zero] at e'
    exact e'
  -- The two fixed labels determine the common differential and then the image of X.
  have h₁ : (Y - 1) • d X = (X - 1) • ω := by
    simpa only [hone, map_one] using hcross 1 (by simp)
  have h₂ : (Y - 2) • d X = (X - 2) • ω := by
    simpa only [htwo, map_ofNat] using hcross 2 (by simp only [map_ofNat])
  have hd : d X = ω := by
    have e := congrArg₂ (· - ·) h₁ h₂
    have diff (z : RatFunc k) : z - 1 - (z - 2) = 1 := by ring
    rwa [← sub_smul, ← sub_smul, diff, diff, one_smul, one_smul] at e
  have hdne : d X ≠ 0 := fun hz ↦ RatFunc.transcendental_X
    (kaehler_D_eq_zero_iff_isAlgebraic.mp hz)
  rw [← hd] at h₁
  have hYX : Y = X := sub_left_inj.mp (smul_left_injective (RatFunc k) hdne h₁)
  have h₀ := hcross 0 (by simp)
  rw [hYX, ← hd, map_zero, sub_zero] at h₀
  have he := smul_left_injective (RatFunc k) hdne h₀
  have hc : RatFunc.C (j 0) = RatFunc.C (0 : k) := by
    rw [map_zero RatFunc.C]
    exact sub_eq_self.mp he.symm
  exact hzero (RatFunc.C_injective hc)

end Valued

/-- Quotient the rational-function field over an algebraically closed characteristic-zero field
by the image of the units of a proper valuation subring of the base. There is a graded integral
automorphism differing from every signed field automorphism transporting the denominator. Its
graded rationalization has no unit formula for any field automorphism and nonzero rational
degree scale. See Part A of `notes/relative-general.md`. This result is outside the blueprint. -/
theorem valuedLine [IsAlgClosed k] [CharZero k] (O : ValuationSubring k) (hO : O ≠ ⊤) :
    let J := lineGroup O.unitGroup
    ∃ φ : MilnorKRel J ≃+* MilnorKRel J, MilnorKRel.IsGraded φ.toRingHom ∧
      (∀ (τ : RatFunc k ≃+* RatFunc k) (h : J.comap (onUnits τ) = J),
        φ ≠ MilnorKRel.mapEquiv τ h ∧ φ ≠ (MilnorKRel.mapEquiv τ h).trans (MilnorKRel.negDeg J)) ∧
      MilnorKQ.IsGraded (MilnorKRel.ratAlgEquiv φ).toAlgHom ∧
      ∀ (τ : RatFunc k ≃+* RatFunc k) (r : ℚˣ), ¬ UnitFormula (MilnorKRel.ratAlgEquiv φ) τ r := by
  obtain ⟨j, hzero, hone, htwo, hj⟩ := Valued.ballTranslation O hO
  have hsign : (-1 : kˣ) ∈ O.unitGroup := by
    rw [ValuationSubring.mem_unitGroup_iff, Units.val_neg, Valuation.map_neg, Units.val_one,
      map_one]
  obtain ⟨φ, hφ, hf, -⟩ := permute_factors O.unitGroup hsign j hj
  have hno := Valued.noFormula O.unitGroup j hzero hone htwo hφ hf
  refine ⟨φ, hφ, ?_, MilnorKRel.isGraded_ratAlgEquiv hφ, fun τ r ↦ hno τ r⟩
  intro τ h
  constructor
  · intro he
    apply hno τ 1
    intro x
    simpa only [one_smul] using
      Valued.ratAction hφ (he.symm ▸ MilnorKRel.mapEquiv_ι τ h x)
  · intro he
    apply hno τ (-1)
    intro x
    have e := Valued.ratAction hφ (he.symm ▸ MilnorKRel.trans_negDeg_mapEquiv_ι τ h x)
    rw [VOf.cls_inv] at e
    simpa only [neg_one_smul] using e

/-- Every horizontal point on the valued line has a nonzero rational relative
residue space.
See Part A (The valued-line counterexample) of `notes/relative-general.md`. Proof package J. -/
theorem visible_line (O : ValuationSubring k) (hO : O ≠ ⊤)
    (p : Kronecker.RationalGeneral.Point k (RatFunc k)) :
    Nontrivial (VOf (inField (Kronecker.RationalGeneral.κ p) O.unitGroup)) := by
  let F := Kronecker.RationalGeneral.κ p
  let i : kˣ →* Fˣ := Units.map (algebraMap k F : k →* F)
  obtain ⟨u, hu⟩ := Valued.exists_small_unit O hO
  refine ⟨⟨VOf.cls (inField F O.unitGroup) (.ofMul (i u)), 0, fun h ↦ ?_⟩⟩
  obtain ⟨n, hn, v, hv, he⟩ := (VOf.cls_eq_zero_iff (i u)).mp h
  change i v = i u ^ n at he
  rw [← map_pow] at he
  have hvinj := Units.map_injective (algebraMap k F).injective he
  have hv' := (O.mem_unitGroup_iff (u ^ n)).1 (hvinj ▸ hv)
  rw [Units.val_pow_eq_pow_val, map_pow] at hv'
  exact (pow_lt_one₀ zero_le hu hn.ne').ne hv'

-- The ball 2𝔪 omits both labels even if 2 itself has valuation less than one.
example [CharZero k] (O : ValuationSubring k) {z : k} (hz : O.valuation z < 1) :
    2 * z ≠ 1 ∧ 2 * z ≠ 2 := by
  have htwo : O.valuation (2 : k) ≤ 1 := by
    simpa only [one_add_one_eq_two, map_one, max_self] using O.valuation.map_add 1 1
  constructor
  · have hsmall : O.valuation ((2 : k) * z) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le htwo).trans_lt hz
    intro h
    simp only [h, map_one, lt_self_iff_false] at hsmall
  · intro h
    have hzOne : z = 1 := mul_left_cancel₀ two_ne_zero (h.trans (mul_one _).symm)
    simp only [hzOne, map_one, lt_self_iff_false] at hz

end MilnorAlgDep.Kronecker.RelativeLine
