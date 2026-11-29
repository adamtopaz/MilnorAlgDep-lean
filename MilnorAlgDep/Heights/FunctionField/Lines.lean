module

public import MilnorAlgDep.Heights.FunctionField.Evaluation
public import MilnorAlgDep.Heights.FunctionField.IntegralDefs
public import MilnorAlgDep.Heights.TameUnits

/-!
# Principal units, translates and projective lines

Stage II, Lemmas 7–11 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti AlgebraicGeometry MilnorKRel Kronecker.RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

private theorem Lines.constUnits_le_unitGroup (P : Place k K) :
    constUnits k K ≤ P.valuation.valuationSubring.unitGroup := by
  intro x hx
  rw [← P.integers_def, P.mem_unitGroup_iff_ord_eq_zero]
  obtain ⟨a, ha⟩ := mem_constUnits.mp hx
  rw [← ha, P.ord_algebraMap]

/-- A graded integral map matching primitive orders with either sign transports first-unit images.
Stage II, Lemma 7 of `notes/heights-function-fields.md` (FF5). -/
theorem firstUnits_of_orders
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) (a : Action k K l L) (ha : Orders (degOneEquiv φ hφ) a) :
    FirstUnits (degOneEquiv φ hφ) a.1 := by
  intro P
  refine tame_first_units P.valuation (a.1 P).valuation P.valuation_surjective
    (a.1 P).valuation_surjective (Lines.constUnits_le_unitGroup P)
    (Lines.constUnits_le_unitGroup (a.1 P)) φ hφ a.2 ?_
  intro x y hxy
  simpa only [hxy, ordClass_mk, Place.ord_valuation] using ha P (x : PG k K)

private theorem Lines.ord_eq {u : PG k K ≃* PG l L} {π : Place k K ≃ Place l L}
    (ho : Orders u (π, 1)) (P : Place k K) {x : Kˣ} {y : Lˣ}
    (hxy : u (x : PG k K) = (y : PG l L)) :
    (π P).ord (y : L) = P.ord (x : K) := by
  simpa only [hxy, ordClass_mk, Units.val_one, one_mul] using ho P (x : PG k K)

private theorem Lines.firstUnit_factor {u : PG k K ≃* PG l L} {π : Place k K ≃ Place l L}
    (hu : FirstUnits u π) (P : Place k K) {x : Kˣ} {y : Lˣ}
    (hx : x ∈ MilnorK.principalUnits P.valuation)
    (hxy : u (x : PG k K) = (y : PG l L)) :
    ∃ (a : lˣ) (r : Lˣ), r ∈ MilnorK.principalUnits (π P).valuation ∧
      (y : L) = algebraMap l L (a : l) * (r : L) := by
  have hy : (y : PG l L) ∈ U1image (π P).valuation (constUnits l L) := by
    rw [← hu P, ← hxy]
    exact ⟨(x : PG k K), ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨r, hr, hry⟩ := hy
  have hyr := QuotientGroup.eq_iff_div_mem.mp hry.symm
  obtain ⟨a, ha⟩ := (show _ ∈ constUnits l L from hyr)
  refine ⟨a, r, hr, ?_⟩
  have hmul := congrArg (fun z : Lˣ ↦ z * r) ha
  have h := congrArg (fun z : Lˣ ↦ (z : L)) hmul.symm
  simp only [div_mul_cancel, Units.val_mul, Units.coe_map] at h
  exact h

private theorem Lines.value_sub (P : Place k K) {x z : K}
    (hx : x ∈ P.integers) (hz : z ∈ P.integers) :
    value P (x - z) = value P x - value P z := by
  apply eq_sub_of_add_eq
  rw [← value_add P (sub_mem hx hz) hz, sub_add_cancel]

private theorem Lines.principalUnit_value (P : Place k K) {r : Kˣ}
    (hr : r ∈ MilnorK.principalUnits P.valuation) :
    (r : K) ∈ P.integers ∧ value P (r : K) = 1 := by
  have hlt := MilnorK.mem_principalUnits.mp hr
  have hmem := P.mem_integers_iff.mpr hlt.le
  have hreg : (r : K) ∈ P.integers := by
    simpa only [sub_add_cancel] using add_mem hmem (one_mem P.integers)
  refine ⟨hreg, ?_⟩
  exact sub_eq_zero.mp ((Lines.value_sub P hreg (one_mem P.integers)).symm.trans
    ((value_eq_zero_iff P hmem).mpr hlt)) |>.trans (value_one P)

/-- Equal source residues of local units give target residues proportional by a nonzero constant.
Stage II, Lemma 7 of `notes/heights-function-fields.md` (FF5). -/
theorem matching_residues (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L)
    (ho : Orders u (π, 1)) (hu : FirstUnits u π) (W : Place k K)
    (x z : Kˣ) (y b : Lˣ) (hx : W.ord (x : K) = 0) (hz : W.ord (z : K) = 0)
    (hv : Kronecker.RationalCurve.value W (x : K) = Kronecker.RationalCurve.value W (z : K))
    (hy : u (x : PG k K) = (y : PG l L)) (hb : u (z : PG k K) = (b : PG l L)) :
    ∃ a : lˣ, Kronecker.RationalCurve.value (π W) (y : L) =
      algebraMap l (π W).ResidueField (a : l) * Kronecker.RationalCurve.value (π W) (b : L) := by
  have hxreg := W.mem_integers_iff_ord_nonneg.mpr hx.ge
  have hzreg := W.mem_integers_iff_ord_nonneg.mpr hz.ge
  have hlt : W.valuation ((x : K) - (z : K)) < 1 :=
    (value_eq_zero_iff W (sub_mem hxreg hzreg)).mp (by
      rw [Lines.value_sub W hxreg hzreg, hv, sub_self])
  have hval : W.valuation (z : K) = 1 := by
    rw [W.valuation_eq_exp_neg_ord z.ne_zero, hz, neg_zero, WithZero.exp_zero]
  have hunit : x / z ∈ MilnorK.principalUnits W.valuation := by
    rw [MilnorK.mem_principalUnits, Units.val_div_eq_div_val,
      div_sub_one z.ne_zero, map_div₀, hval, div_one]
    exact hlt
  have huv : u (↑(x / z) : PG k K) = (↑(y / b) : PG l L) := by
    rw [QuotientGroup.mk_div, map_div, hy, hb, QuotientGroup.mk_div]
  obtain ⟨a, r, hr, hfac⟩ := Lines.firstUnit_factor hu W hunit huv
  have hbreg := (π W).mem_integers_iff_ord_nonneg.mpr ((Lines.ord_eq ho W hb).trans hz).ge
  obtain ⟨hrreg, hrval⟩ := Lines.principalUnit_value (π W) hr
  have hreg := (π W).algebraMap_mem_integers (a : l)
  have hyfac : (y : L) = (algebraMap l L (a : l) * (r : L)) * (b : L) :=
    (div_eq_iff b.ne_zero).mp (by simpa only [Units.val_div_eq_div_val] using hfac)
  refine ⟨a, ?_⟩
  rw [hyfac, value_mul _ (mul_mem hreg hrreg) hbreg, value_mul _ hreg hrreg,
    value_algebraMap, hrval, mul_one]

/-- The second function is an affine translate of the first with both coefficients
nonzero constants.
Stage II, Lemmas 8 and 10 of `notes/heights-function-fields.md`. -/
def AffinePair (y b : Lˣ) (l : Type*) [Field l] [Algebra l L] : Prop :=
  ∃ A B : lˣ, (b : L) = algebraMap l L (A : l) * (y : L) + algebraMap l L (B : l)

/-- Images of nonconstant functions and their translates by one form affine pairs
on representatives.
Stage II, Lemma 10 of `notes/heights-function-fields.md`. -/
def Translates (u : PG k K ≃* PG l L) : Prop :=
  ∀ (x z : Kˣ) (y b : Lˣ), x ∉ constUnits k K → (z : K) = 1 + (x : K) →
    u (x : PG k K) = (y : PG l L) → u (z : PG k K) = (b : PG l L) → AffinePair y b l

/-- A function with just one simple pole and its translate by one give an affine pair in the target.
Stage II, Lemma 8 of `notes/heights-function-fields.md` (FF5). -/
theorem simple_pole (hL : IsFunctionField l L) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) (P : Place k K) (x z : Kˣ) (y b : Lˣ)
    (hx : P.ord (x : K) = -1) (hr : (x : K) ∈ riemannRochSpace (WeilDivisor.ofPoint P))
    (hz : (z : K) = 1 + (x : K)) (hy : u (x : PG k K) = (y : PG l L))
    (hb : u (z : PG k K) = (b : PG l L)) : AffinePair y b l := by sorry

/-- Residue sampling extends the simple-pole affine identity to all nonconstant inputs.
Stage II, Lemma 10 of `notes/heights-function-fields.md` (FF5). -/
theorem sampled_translates [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) : Translates u := by sorry

/-- The translate property in both directions identifies all lines in the projective spaces.
Stage II, Lemma 11 of `notes/heights-function-fields.md` (FF5). -/
theorem lines_of_translates (u : PG k K ≃* PG l L) (h : Translates u)
    (hi : Translates u.symm) : Lines u := by sorry

end MilnorAlgDep.Heights.FunctionField
