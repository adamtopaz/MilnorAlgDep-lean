module

public import MilnorAlgDep.Kronecker.Rational.Coordinate
public import MilnorAlgDep.Kronecker.Integral.RatFunc
public import MilnorAlgDep.Kronecker.Kaplansky
public import Mathlib.FieldTheory.RatFunc.IntermediateField

/-!
# Rational function fields: places, residues, weights and rational points

Steps 3 and 4 of the proof of the theorem for rational function fields in the working notes, for
the curve data `ratFuncCurveData k` of `k(t)` (`Kronecker/Integral/RatFunc.lean`; points are Tau
Ceti's places of `k(t)` over `k`).

* `Kronecker.ratFuncCurveData_allPlaces`: every valuation ring of `k(t)` containing `k` is the
  ring of a place (Ostrowski's theorem), the hypothesis `AllPlaces` of the rational local theory.
* `Kronecker.RatFuncCurve.hasConstResidues_of_degree_eq_one`: at a place of degree one every
  unit is congruent to a constant; `Kronecker.RatFuncCurve.degree_eq_one_of_hasConstPowResidues`:
  if every unit has a power congruent to a constant, the place has degree one (Kaplansky's
  theorem, `Kronecker/Kaplansky.lean`, applied to the residue field).
* `Kronecker.RatLocalCorrespondence.deg_mul_r_eq` (step 3 of the notes, weights): for a
  correspondence from the points of any curve to those of `k(t)`,
  `deg P · r_P = c · deg π(P)` with `c = deg P_∞ · r_{P_∞}`, `P_∞ = π⁻¹(∞)`: the weight identity
  for an irreducible polynomial.
* `Kronecker.RatLocalCorrespondence.degree_π_eq_one_iff` (step 4 of the notes): for `k(t)` and
  `l(s)`, `π` maps the points of degree one onto the points of degree one.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep

namespace Kronecker

open Polynomial TauCeti WithZero Function VOf CurveData RatFuncCurve

variable {k : Type*} [Field k]

variable (k) in
/-- Every valuation subring `O ≠ k(t)` containing `k` is the ring of a place of `k(t)` over `k`
(Ostrowski's theorem): the hypothesis `AllPlaces` of the rational local theory, for
`ratFuncCurveData`. -/
theorem ratFuncCurveData_allPlaces [CharZero k] : (ratFuncCurveData k).AllPlaces := by
  intro O hO hk
  obtain ⟨P, hP⟩ := exists_integers_eq O hO fun c ↦ hk _ (mem_constants.mpr ⟨c, rfl⟩)
  exact ⟨P, by rwa [Place.integers_def] at hP⟩

namespace RatFuncCurve

/-- `f ≡ c` at `P` if and only if the residue of `f` is the image of `c`. -/
theorem valuation_sub_lt_one_iff_residue_eq (P : Place k (RatFunc k)) {f : RatFunc k}
    (hf : f ∈ P.integers) (c : k) :
    P.valuation (f - algebraMap k (RatFunc k) c) < 1 ↔
      IsLocalRing.residue P.integers ⟨f, hf⟩ = algebraMap k P.ResidueField c := by
  have hsub : ((⟨f, hf⟩ - algebraMap k P.integers c : P.integers) : RatFunc k) =
      f - algebraMap k (RatFunc k) c := by
    rw [← ValuationSubring.algebraMap_apply P.integers (⟨f, hf⟩ - algebraMap k P.integers c),
      _root_.map_sub, ← IsScalarTower.algebraMap_apply k P.integers (RatFunc k),
      ValuationSubring.algebraMap_apply]
  rw [← hsub, ← P.residue_eq_zero_iff_valuation_lt_one, _root_.map_sub, sub_eq_zero,
    IsScalarTower.algebraMap_apply k P.integers P.ResidueField,
    IsLocalRing.ResidueField.algebraMap_eq]

variable [CharZero k]

/-- At a place of degree one every unit is congruent to a constant. -/
theorem hasConstResidues_of_degree_eq_one {P : Place k (RatFunc k)} (h : P.degree = 1) :
    (ratFuncCurveData k).HasConstResidues P := by
  intro w hw
  rw [ratFuncCurveData_v] at hw
  obtain ⟨c, hc⟩ := (Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one P).1 h w
    (by rw [Place.mem_integers_iff, hw])
  have hc0 : algebraMap k (RatFunc k) c ≠ 0 := by
    intro h0
    rw [h0, sub_zero, hw] at hc
    exact lt_irrefl 1 hc
  exact ⟨Units.mk0 _ hc0, mem_constants.mpr ⟨c, rfl⟩, hc⟩

/-- **Kaplansky's theorem at a place** (step 4 of the notes): if every unit at `P` has a positive
power congruent to a constant, every element of the residue field `κ(P)` has a power in `k`, so
`κ(P) = k` (`MilnorAlgDep.surjective_algebraMap_of_pow_mem`) and `P` has degree one. -/
theorem degree_eq_one_of_hasConstPowResidues {P : Place k (RatFunc k)}
    (h : (ratFuncCurveData k).HasConstPowResidues P) : P.degree = 1 := by
  rw [Place.degree_eq_one_iff_algebraMap_surjective]
  refine surjective_algebraMap_of_pow_mem fun x hx ↦ ?_
  obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective x
  have hf1 : P.valuation (f : RatFunc k) = 1 := by
    refine le_antisymm ((Place.mem_integers_iff P).1 f.property) (not_lt.1 fun hlt ↦ hx ?_)
    exact (P.residue_eq_zero_iff_valuation_lt_one).2 hlt
  have hf0 : (f : RatFunc k) ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hf1
    exact zero_ne_one hf1
  obtain ⟨n, hn, c, hc, hfc⟩ := h (Units.mk0 _ hf0) hf1
  obtain ⟨c₀, hc₀⟩ := mem_constants.mp hc
  refine ⟨n, hn.ne', c₀, ?_⟩
  have hfn : ((f : RatFunc k) ^ n) ∈ P.integers := pow_mem f.property n
  have key := (valuation_sub_lt_one_iff_residue_eq P hfn c₀).1 (by
    rw [ratFuncCurveData_v, Units.val_mk0, ← hc₀] at hfc
    exact hfc)
  rw [← key, ← map_pow]
  rfl

end RatFuncCurve

/-! ### A coordinate with prescribed zero and pole -/

namespace RatFuncCurve

theorem intDegree_X_sub_C (b : k) : (RatFunc.X - RatFunc.C b : RatFunc k).intDegree = 1 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub, RatFunc.intDegree_polynomial,
    natDegree_X_sub_C, Nat.cast_one]

theorem ord_infty_X_sub_C (b : k) : (Place.infty k).ord (RatFunc.X - RatFunc.C b) = -1 := by
  rw [Place.ord_infty, intDegree_X_sub_C]

/-- An element of `k(t)` generates `k(t)` over `k` as soon as `t` lies in the field it generates. -/
theorem adjoin_eq_top_of_X_mem {y : RatFunc k}
    (h : (RatFunc.X : RatFunc k) ∈ IntermediateField.adjoin k {y}) :
    IntermediateField.adjoin k {y} = ⊤ :=
  top_le_iff.mp (by
    rw [← RatFunc.adjoin_X]
    exact IntermediateField.adjoin_simple_le_iff.mpr h)

theorem C_mem_adjoin (y : RatFunc k) (b : k) :
    RatFunc.C b ∈ IntermediateField.adjoin k {y} := by
  rw [← RatFunc.algebraMap_eq_C]
  exact IntermediateField.algebraMap_mem _ b

/-- **A coordinate with prescribed zero and pole**: for distinct places `P₀ ≠ P₁` of degree one of
`k(t)` there is a linear fractional transformation `y` of `t` with divisor `P₀ - P₁`; it generates
`k(t)` over `k`. -/
theorem exists_coordinate {P₀ P₁ : Place k (RatFunc k)} (h₀ : P₀.degree = 1) (h₁ : P₁.degree = 1)
    (hne : P₀ ≠ P₁) :
    ∃ y : RatFunc k, y ≠ 0 ∧ P₀.ord y = 1 ∧ P₁.ord y = -1 ∧
      (∀ P, P ≠ P₀ → P ≠ P₁ → P.ord y = 0) ∧ IntermediateField.adjoin k {y} = ⊤ := by
  have hX (y : RatFunc k) := IntermediateField.mem_adjoin_simple_self k y
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C h₁ with rfl | ⟨b₁, rfl⟩
  · rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C h₀ with rfl | ⟨b₀, rfl⟩
    · exact absurd rfl hne
    · refine ⟨RatFunc.X - RatFunc.C b₀, RatFunc.X_sub_C_ne_zero b₀,
        Place.ord_adicOfIrreducible_X_sub_C_self b₀, ord_infty_X_sub_C b₀,
        fun P hP0 hP1 ↦ Place.ord_X_sub_C_eq_zero_of_ne b₀ hP0 hP1,
        adjoin_eq_top_of_X_mem ?_⟩
      have := add_mem (hX (RatFunc.X - RatFunc.C b₀)) (C_mem_adjoin (RatFunc.X - RatFunc.C b₀) b₀)
      rwa [sub_add_cancel] at this
  · have hP₁inf : Place.adicOfIrreducible (irreducible_X_sub_C b₁) ≠ Place.infty k :=
      Place.adicOfIrreducible_ne_infty _
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C h₀ with rfl | ⟨b₀, rfl⟩
    · refine ⟨(RatFunc.X - RatFunc.C b₁)⁻¹, inv_ne_zero (RatFunc.X_sub_C_ne_zero b₁), ?_, ?_,
        fun P hP0 hP1 ↦ ?_, adjoin_eq_top_of_X_mem ?_⟩
      · rw [Place.ord_inv, ord_infty_X_sub_C, neg_neg]
      · rw [Place.ord_inv, Place.ord_adicOfIrreducible_X_sub_C_self]
      · rw [Place.ord_inv, Place.ord_X_sub_C_eq_zero_of_ne b₁ hP1 hP0, neg_zero]
      · have := add_mem (inv_mem (hX (RatFunc.X - RatFunc.C b₁)⁻¹))
          (C_mem_adjoin (RatFunc.X - RatFunc.C b₁)⁻¹ b₁)
        rwa [inv_inv, sub_add_cancel] at this
    · have hb : b₀ ≠ b₁ := fun h ↦ hne (by rw [h])
      have hP₀inf : Place.adicOfIrreducible (irreducible_X_sub_C b₀) ≠ Place.infty k :=
        Place.adicOfIrreducible_ne_infty _
      have h0 := RatFunc.X_sub_C_ne_zero b₀
      have h1 := RatFunc.X_sub_C_ne_zero b₁
      refine ⟨(RatFunc.X - RatFunc.C b₀) / (RatFunc.X - RatFunc.C b₁), div_ne_zero h0 h1, ?_, ?_,
        fun P hP0 hP1 ↦ ?_, adjoin_eq_top_of_X_mem ?_⟩
      · rw [Place.ord_div _ h0 h1, Place.ord_adicOfIrreducible_X_sub_C_self,
          Place.ord_X_sub_C_eq_zero_of_ne b₁ hne hP₀inf, sub_zero]
      · rw [Place.ord_div _ h0 h1, Place.ord_adicOfIrreducible_X_sub_C_self,
          Place.ord_X_sub_C_eq_zero_of_ne b₀ (Ne.symm hne) hP₁inf, zero_sub]
      · by_cases hPinf : P = Place.infty k
        · rw [hPinf, Place.ord_div _ h0 h1, ord_infty_X_sub_C, ord_infty_X_sub_C, sub_self]
        · rw [Place.ord_div _ h0 h1, Place.ord_X_sub_C_eq_zero_of_ne b₀ hP0 hPinf,
            Place.ord_X_sub_C_eq_zero_of_ne b₁ hP1 hPinf, sub_self]
      · set y := (RatFunc.X - RatFunc.C b₀) / (RatFunc.X - RatFunc.C b₁)
        have hb' : RatFunc.C b₁ - RatFunc.C b₀ ≠ (0 : RatFunc k) := by
          rw [← map_sub, Ne, map_eq_zero_iff _ RatFunc.C_injective, sub_eq_zero]
          exact Ne.symm hb
        have hy1 : y - 1 = (RatFunc.C b₁ - RatFunc.C b₀) / (RatFunc.X - RatFunc.C b₁) := by
          simp only [y]
          field_simp
          ring
        have hy10 : y - 1 ≠ 0 := by
          rw [hy1]
          exact div_ne_zero hb' h1
        have hXy : (RatFunc.X : RatFunc k) =
            RatFunc.C b₁ + (RatFunc.C b₁ - RatFunc.C b₀) / (y - 1) := by
          rw [hy1]
          field_simp
          ring
        rw [hXy]
        exact add_mem (C_mem_adjoin y b₁) (div_mem (sub_mem (C_mem_adjoin y b₁)
          (C_mem_adjoin y b₀)) (sub_mem (hX y) (one_mem _)))

end RatFuncCurve

/-! ### Weights -/

namespace RatLocalCorrespondence

variable {L : Type*} [Field L] {l : Subfield L} {Y : Type*} {DL : CurveData L l Y}
  {ψ : VOf (⊥ : Subgroup (RatFunc k)ˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}
  [CharZero k] (C : RatLocalCorrespondence (ratFuncCurveData k) DL ψ)

/-- The point of `L` over the place at infinity of `k(t)`. -/
def pointInfty : Y := C.equiv.symm (Place.infty k)

@[simp]
theorem π_pointInfty : C.π C.pointInfty = Place.infty k := C.π_equiv_symm _

/-- The constant `c = deg P_∞ · r_{P_∞}` of the weights. -/
def weight : ℚ := DL.deg C.pointInfty * C.r C.pointInfty

theorem weight_ne_zero : C.weight ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (DL.deg_pos _).ne') (C.r_ne_zero _)

/-- **The weights** (step 3 of the notes): for a correspondence from the points of `L` to the
places of `k(t)`, `deg P · r_P = c · deg π(P)` with `c = deg P_∞ · r_{P_∞}`. This is the weight
identity `∑_P deg P · r_P · ord_{π P} x = 0` for `x` the irreducible polynomial of `π(P)`, whose
divisor is `π(P) - deg π(P) · ∞`. -/
theorem deg_mul_r_eq (P : Y) :
    (DL.deg P : ℚ) * C.r P = C.weight * (ratFuncCurveData k).deg (C.π P) := by
  classical
  rcases place_cases (C.π P) with h | ⟨q, hq, h⟩
  · have hP : P = C.pointInfty := by rw [pointInfty, ← h, equiv_symm_π]
    rw [h, ratFuncCurveData_deg_infty, hP, weight, Nat.cast_one, mul_one]
  · have hq0 : algebraMap k[X] (RatFunc k) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 hq.ne_zero
    set x : (RatFunc k)ˣ := Units.mk0 _ hq0
    have hPinf : P ≠ C.pointInfty := by
      intro hP
      rw [hP, π_pointInfty] at h
      exact Place.adicOfIrreducible_ne_infty hq h.symm
    -- orders of `q`
    have hordP : (ratFuncCurveData k).ord (C.π P) x = 1 := by
      rw [ratFuncCurveData_ord, h, Units.val_mk0, ord_adicOfIrreducible_irreducible hq hq,
        ite_eq_left (rfl : Place.adicOfIrreducible hq = Place.adicOfIrreducible hq)]
    have hordInf : (ratFuncCurveData k).ord (C.π C.pointInfty) x = -(q.natDegree : ℤ) := by
      rw [ratFuncCurveData_ord, π_pointInfty, Units.val_mk0, ord_infty_algebraMap]
    have hord0 (P' : Y) (h1 : P' ≠ P) (h2 : P' ≠ C.pointInfty) :
        (ratFuncCurveData k).ord (C.π P') x = 0 := by
      rw [ratFuncCurveData_ord, Units.val_mk0]
      rcases place_cases (C.π P') with h' | ⟨q', hq', h'⟩
      · exact absurd (by rw [pointInfty, ← h', equiv_symm_π]) h2
      · rw [h', ord_adicOfIrreducible_irreducible hq' hq, ite_eq_right]
        intro he
        apply h1
        apply C.bijective.injective
        rw [h, h', he]
    have hsum := C.finsum_deg_mul_r_mul_ord x
    rw [finsum_eq_sum_of_support_subset _ (s := {P, C.pointInfty}) (fun P' hP' ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      by_contra hne
      push Not at hne
      exact hP' (by
        change (DL.deg P' : ℚ) * (C.r P' * ((ratFuncCurveData k).ord (C.π P') x : ℚ)) = 0
        rw [hord0 P' hne.1 hne.2, Int.cast_zero, mul_zero, mul_zero])),
      Finset.sum_pair hPinf, hordP, hordInf] at hsum
    rw [h, ratFuncCurveData_deg_adicOfIrreducible hq, weight]
    push_cast at hsum
    linarith

end RatLocalCorrespondence

/-! ### Rational points -/

namespace RatLocalCorrespondence

variable {l : Type*} [Field l] [CharZero k] [CharZero l]
  {ψ : VOf (⊥ : Subgroup (RatFunc k)ˣ) ≃ₗ[ℚ] VOf (⊥ : Subgroup (RatFunc l)ˣ)}
  (C : RatLocalCorrespondence (ratFuncCurveData k) (ratFuncCurveData l) ψ.toLinearMap)
  (hconst : ∀ v, ψ v ∈ constSubmodule (constants l) ↔ v ∈ constSubmodule (constants k))

include hconst

/-- **Rational points correspond** (step 4 of the notes): `π` maps the places of degree one of
`l(s)` onto those of `k(t)`. If `deg P = 1`, every unit at `π P` has a power congruent to a
constant (`hasConstPowResidues_π`), so `deg π P = 1` by Kaplansky's theorem; and symmetrically
with `ψ⁻¹`. -/
theorem degree_π_eq_one_iff (P : Place l (RatFunc l)) : (C.π P).degree = 1 ↔ P.degree = 1 := by
  constructor
  · intro h
    have hconst' : ∀ w, ψ.symm w ∈ constSubmodule (constants k) ↔
        w ∈ constSubmodule (constants l) := fun w ↦ by
      rw [← hconst, LinearEquiv.apply_symm_apply]
    have := C.symm.hasConstPowResidues_π (ψ := ψ.symm) hconst'
      (RatFuncCurve.hasConstResidues_of_degree_eq_one h)
    rw [symm_π, equiv_symm_π] at this
    exact RatFuncCurve.degree_eq_one_of_hasConstPowResidues this
  · intro h
    exact RatFuncCurve.degree_eq_one_of_hasConstPowResidues
      (C.hasConstPowResidues_π hconst (RatFuncCurve.hasConstResidues_of_degree_eq_one h))

end RatLocalCorrespondence

end Kronecker

end MilnorAlgDep
