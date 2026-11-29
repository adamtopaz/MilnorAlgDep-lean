module

public import MilnorAlgDep.Kronecker.RelativeLine.Factors
public import MilnorAlgDep.Kronecker.Integral.Relative.Tame
public import MilnorAlgDep.Milnor.Integral.Twist

/-!
# Degree two on the relative rational line

The integral direct sum decomposition in Part A of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RelativeLine

variable {k : Type*} [Field k]

/-- The additive group of the degree-two component of the integral relative Milnor ring.
See the product calculation in Part A of `notes/relative-general.md`. -/
abbrev M₂ {F : Type*} [Field F] (J : Subgroup Fˣ) : Type _ := ↥(MilnorKRel.grade J 2)

/-- A direct sum of copies of an additive group indexed by `ι`. Part A of
`notes/relative-general.md` uses one copy of the constant quotient per affine point. -/
abbrev copies (ι A : Type*) [AddCommGroup A] := ι →₀ A

/-- Insert an element into one summand of the direct sum in the degree-two calculation
of Part A of `notes/relative-general.md`. -/
def singleCopy {ι A : Type*} [AddCommGroup A] (i : ι) (a : A) : copies ι A :=
  Finsupp.single i a

namespace DegreeTwo

open Factors MilnorKRel TauCeti

variable (J : Subgroup kˣ)

/-- The additive quotient of constant units by the base denominator. -/
private abbrev CQuot := Additive (kˣ ⧸ J)

/-- The additive quotient of rational-function units by the image of the base denominator. -/
private abbrev LQuot := Additive ((RatFunc k)ˣ ⧸ lineGroup J)

/-- The additive class of a rational-function unit. -/
private abbrev cls (f : (RatFunc k)ˣ) : LQuot J :=
  .ofMul (f : (RatFunc k)ˣ ⧸ lineGroup J)

/-- The relative Milnor ring map induced by the inclusion of constants. -/
private abbrev includeConstants : MilnorKRel J →+* MilnorKRel (lineGroup J) :=
  MilnorKRel.map (algebraMap k (RatFunc k)) (Subgroup.le_comap_map _ _)

/-- The leading coefficient on unit classes. -/
private def leadingQuot : LQuot J →+ CQuot J :=
  (QuotientGroup.map (lineGroup J) J leading (by
    rintro _ ⟨c, hc, rfl⟩
    change leading (constant c) ∈ J
    rwa [leading_constant])).toAdditive

/-- The leading-coefficient map sends the class of a function to the class of its leading
coefficient. -/
private theorem leadingQuot_cls (f : (RatFunc k)ˣ) :
    leadingQuot J (cls J f) = .ofMul (leading f : kˣ ⧸ J) :=
  rfl

-- TODO(move): Specialization at infinity via the coefficients of a common denominator.
open Polynomial in
/-- For a sum-one pair the leading coefficients include one, sum to one, or are negatives of each
other. -/
private theorem leading_sum_one (a b : (RatFunc k)ˣ) (hab : (a : RatFunc k) + b = 1) :
    leading a = 1 ∨ leading b = 1 ∨ (leading a : k) + leading b = 1 ∨
      leading b = -(leading a) := by
  let f := (a : RatFunc k)
  let g := (b : RatFunc k)
  let p := f.num * g.denom
  let q := g.num * f.denom
  let d := f.denom * g.denom
  have hp : p.leadingCoeff = (leading a : k) := by
    rw [leading_apply, leadingCoeff_mul, (RatFunc.monic_denom g).leadingCoeff, mul_one]
  have hq : q.leadingCoeff = (leading b : k) := by
    rw [leading_apply, leadingCoeff_mul, (RatFunc.monic_denom f).leadingCoeff, mul_one]
  have hd : d.leadingCoeff = 1 :=
    ((RatFunc.monic_denom f).mul (RatFunc.monic_denom g)).leadingCoeff
  have he : p + q = d := by
    let ϕ := algebraMap k[X] (RatFunc k)
    apply RatFunc.algebraMap_injective (K := k)
    change ϕ (f.num * g.denom + g.num * f.denom) = ϕ (f.denom * g.denom)
    simp only [map_add, map_mul]
    rw [show ϕ f.num = f * ϕ f.denom from (RatFuncCurve.mul_algebraMap_denom f).symm,
      show ϕ g.num = g * ϕ g.denom from (RatFuncCurve.mul_algebraMap_denom g).symm]
    change f + g = 1 at hab
    linear_combination (ϕ f.denom * ϕ g.denom) * hab
  rcases lt_trichotomy p.degree q.degree with h | h | h
  · right; left
    apply Units.ext
    rw [← hq, ← leadingCoeff_add_of_degree_lt h, he, hd]
    rfl
  · by_cases hsum : p.leadingCoeff + q.leadingCoeff = 0
    · right; right; right
      apply Units.ext
      exact eq_neg_of_add_eq_zero_right (by simpa only [hp, hq] using hsum)
    · right; right; left
      rw [← hp, ← hq, ← leadingCoeff_add_of_degree_eq h hsum, he, hd]
  · left
    apply Units.ext
    rw [← hp, ← leadingCoeff_add_of_degree_lt' h, he, hd]
    rfl

/-- The leading-coefficient specialization on the relative Milnor ring. -/
private def specialize : MilnorKRel (lineGroup J) →+* MilnorKRel J :=
  lift ((ι J).comp (leadingQuot J)) fun a b hab ↦ by
    simp only [AddMonoidHom.comp_apply, leadingQuot_cls]
    rcases leading_sum_one a b hab with ha | hb | hab' | hb
    · simp [ha]
    · simp [hb]
    · exact ι_mul_ι_eq_zero J hab'
    · rw [hb]
      simpa only [map_mul, toRel_ι, map_zero] using
        congrArg (toRel J) (MilnorK.ι_mul_ι_neg (leading a))

/-- Specialization on a degree-one generator applies the leading-coefficient map. -/
private theorem specialize_ι (f : (RatFunc k)ˣ) :
    specialize J (ι (lineGroup J) (cls J f)) = ι J (.ofMul (leading f : kˣ ⧸ J)) :=
  lift_ι _ _ _

/-- Specialization retracts the inclusion of the constant Milnor ring. -/
private theorem specialize_includeConstants (z : MilnorKRel J) :
    specialize J (includeConstants J z) = z := by
  have h : (specialize J).comp (includeConstants J) = RingHom.id _ :=
    ringHom_ext fun c ↦ by
      simp only [RingHom.comp_apply, includeConstants, map_ι, specialize_ι, leading_constant,
        RingHom.id_apply]
  exact RingHom.congr_fun h z

/-- Regard a constant unit as a unit of the valuation ring at an affine point. -/
private abbrev constAt (b : k) (c : kˣ) :
    (Factors.affinePoint b).valuation.valuationSubring.unitGroup :=
  ⟨constant c, ((Factors.affinePoint b).valuation.mem_unitGroup_iff_ord_eq_zero _).2 (by
    rw [Place.ord_valuation]
    exact (Factors.affinePoint b).ord_algebraMap (c : k))⟩

/-- Affine valuations are trivial on the entire constant denominator. -/
private theorem lineGroup_le_units (b : k) :
    lineGroup J ≤ (Factors.affinePoint b).valuation.valuationSubring.unitGroup := by
  rintro _ ⟨c, _, rfl⟩
  exact (constAt b c).property

/-- Every affine point with coordinate in the base field has degree one. -/
private theorem point_degree (b : k) : (Factors.affinePoint b).degree = 1 :=
  Place.degree_adicOfIrreducible_X_sub_C b

/-- The residue field at an affine point with base-field coordinate is the base field. -/
private def residueEquiv (b : k) :
    k ≃+* IsLocalRing.ResidueField (Factors.affinePoint b).valuation.valuationSubring :=
  ((Factors.affinePoint b).residueFieldEquivOfDegreeEqOne
    (point_degree b)).toRingEquiv.trans
      (Factors.affinePoint b).residueFieldEquivValuationSubring

/-- The residue-field equivalence sends a constant unit to its reduction. -/
private theorem residueEquiv_units (b : k) (c : kˣ) :
    Units.mapEquiv (residueEquiv b).toMulEquiv c =
      (Factors.affinePoint b).valuation.valuationSubring.unitGroupToResidueFieldUnits
        (constAt b c) := by
  apply Units.ext
  change residueEquiv b (c : k) =
    IsLocalRing.residue (Factors.affinePoint b).valuation.valuationSubring
      ⟨algebraMap k (RatFunc k) c, _⟩
  rw [residueEquiv, RingEquiv.trans_apply]
  change (Factors.affinePoint b).residueFieldEquivValuationSubring
    ((Factors.affinePoint b).residueFieldEquivOfDegreeEqOne
      (point_degree b) (c : k)) = _
  rw [Place.residueFieldEquivOfDegreeEqOne_apply, Place.algebraMap_residueField,
    Place.residueFieldEquivValuationSubring_residue]
  congr 1

/-- The residue denominator is the image of the base denominator under the residue-field
equivalence. -/
private theorem residueSubgroup_eq (b : k) :
    residueSubgroup (Factors.affinePoint b).valuation (lineGroup J) =
      J.map (Units.mapEquiv (residueEquiv b).toMulEquiv).toMonoidHom := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨c, hc, hcu⟩ := hu
    refine ⟨c, hc, ?_⟩
    change Units.mapEquiv (residueEquiv b).toMulEquiv c = _
    rw [residueEquiv_units]
    congr 1
    exact Subtype.ext hcu
  · rintro ⟨c, hc, rfl⟩
    refine ⟨constAt b c, Subgroup.mem_map_of_mem _ hc, ?_⟩
    exact (residueEquiv_units b c).symm

/-- Transporting a reduced constant unit back to the base recovers the original unit. -/
private theorem residueEquiv_units_inverse (b : k) (c : kˣ) :
    Units.mapEquiv (residueEquiv b).symm.toMulEquiv
      (Units.mapEquiv (residueEquiv b).toMulEquiv c) = c :=
  Units.ext ((residueEquiv b).symm_apply_apply (c : k))

/-- The affine coordinate is the negative of the relative tame symbol in additive notation. -/
private def residueCoordinate (b : k) : MilnorKRel (lineGroup J) →+ CQuot J :=
  -((QuotientGroup.map _ _ (Units.mapEquiv (residueEquiv b).symm.toMulEquiv).toMonoidHom (by
    rw [residueSubgroup_eq J b]
    rintro _ ⟨c, hc, rfl⟩
    change Units.mapEquiv (residueEquiv b).symm.toMulEquiv
      (Units.mapEquiv (residueEquiv b).toMulEquiv c) ∈ J
    rwa [residueEquiv_units_inverse])).toAdditive.comp
      (MilnorKRel.tameSymbol (Factors.affinePoint b).valuation _ (lineGroup_le_units J b)))

/-- The coordinate of a factor-constant symbol is the class of the constant at its own point and
zero elsewhere. -/
private theorem residueCoordinate_mixed (a b : k) (c : kˣ) [Decidable (a = b)] :
    residueCoordinate J b (symbol (lineGroup J) (factor a) (constant c)) =
      if a = b then .ofMul (c : kˣ ⧸ J) else 0 := by
  have h := (Factors.affinePoint b).valuation.tameSymbol_coe_right (factor a) (constAt b c)
  rw [Place.ord_valuation, ord_factor a b] at h
  change (Factors.affinePoint b).valuation.tameSymbol (factor a) (constant c) = _ at h
  unfold residueCoordinate
  rw [AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, tameSymbol_symbol, h]
  split_ifs with hab
  · simp only [zpow_neg_one, ← residueEquiv_units]
    change -(Additive.ofMul (Units.mapEquiv (residueEquiv b).symm.toMulEquiv
      ((Units.mapEquiv (residueEquiv b).toMulEquiv c)⁻¹) : kˣ ⧸ J)) = _
    rw [map_inv, residueEquiv_units_inverse, QuotientGroup.mk_inv, ofMul_inv, neg_neg]
  · simp

/-- Each affine residue coordinate kills symbols of two constants. -/
private theorem residueCoordinate_constantSymbol (b : k) (c d : kˣ) :
    residueCoordinate J b (includeConstants J (symbol J c d)) = 0 := by
  unfold residueCoordinate
  rw [map_symbol, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, tameSymbol_symbol,
    (Factors.affinePoint b).valuation.tameSymbol_of_ord_eq_zero
      (by rw [Place.ord_valuation]; exact (Factors.affinePoint b).ord_algebraMap (c : k))
      (by rw [Place.ord_valuation]; exact (Factors.affinePoint b).ord_algebraMap (d : k))]
  simp

-- TODO(move): A degree-two element is a sum of symbols of two units.
/-- To prove an additive property throughout degree two it suffices to check it on products of
unit classes. -/
private theorem grade_induction {F : Type*} [Field F] {H : Subgroup Fˣ}
    {z : MilnorKRel H} (hz : z ∈ grade H 2) {P : MilnorKRel H → Prop}
    (hs : ∀ a b : Fˣ, P (symbol H a b))
    (ha : ∀ x y, P x → P y → P (x + y)) : P z := by
  rw [grade_eq_pow, pow_two] at hz
  refine Submodule.mul_induction_on hz (fun x hx y hy ↦ ?_) ha
  obtain ⟨u, rfl⟩ := mem_grade_one_iff.mp hx
  obtain ⟨v, rfl⟩ := mem_grade_one_iff.mp hy
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective u.toMul
  obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective v.toMul
  have hu : u = .ofMul (a : Fˣ ⧸ H) := ha.symm
  have hv : v = .ofMul (b : Fˣ ⧸ H) := hb.symm
  rw [hu, hv]
  exact hs a b

/-- Every affine coordinate vanishes on the entire constant summand of degree two. -/
private theorem residueCoordinate_constants (b : k) (z : M₂ J) :
    residueCoordinate J b (includeConstants J z) = 0 := by
  refine grade_induction z.property
    (P := fun x ↦ residueCoordinate J b (includeConstants J x) = 0)
    (residueCoordinate_constantSymbol J b) ?_
  intro x y hx hy
  rw [map_add, map_add, hx, hy, add_zero]

/-- The additive map taking a constant class to its product with the chosen factor class. -/
private def mixed (a : k) : CQuot J →+ M₂ (lineGroup J) :=
  (((AddMonoidHom.mulLeft (ι (lineGroup J) (cls J (factor a)))).comp
    (ι (lineGroup J))).comp (constantQuot J)).codRestrict
      (grade (lineGroup J) 2).toAddSubmonoid fun q ↦ by
        obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective q.toMul
        have hq : q = .ofMul (c : kˣ ⧸ J) := hc.symm
        rw [hq]
        exact symbol_mem_grade_two _ _

/-- The constant-ring inclusion restricted to degree two. -/
private def constantGrade : M₂ J →+ M₂ (lineGroup J) :=
  ((includeConstants J).toAddMonoidHom.comp (grade J 2).subtype.toAddMonoidHom).codRestrict
    (grade (lineGroup J) 2).toAddSubmonoid fun z ↦
      isGraded_map _ _ 2 _ z.property

/-- Assemble the constant and finitely supported mixed summands in degree two. -/
private def fromCoordinates : M₂ J × copies k (CQuot J) →+ M₂ (lineGroup J) :=
  (constantGrade J).coprod (Finsupp.liftAddHom (mixed J))

/-- A constant coordinate is included as a constant class. -/
private theorem fromCoordinates_constant (z : M₂ J) :
    (fromCoordinates J (z, 0) : MilnorKRel (lineGroup J)) = includeConstants J z := by
  simp [fromCoordinates, AddMonoidHom.coprod_apply, constantGrade]

/-- A singleton mixed coordinate maps to the corresponding factor-constant product. -/
private theorem fromCoordinates_mixed (a : k) (q : CQuot J) :
    fromCoordinates J (0, singleCopy a q) = mixed J a q := by
  simp [fromCoordinates, AddMonoidHom.coprod_apply, singleCopy]

/-- Leading-coefficient specialization kills mixed products. -/
private theorem specialize_mixed (a : k) (q : CQuot J) :
    specialize J (mixed J a q) = 0 := by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective q.toMul
  have hq : q = .ofMul (c : kˣ ⧸ J) := hc.symm
  rw [hq]
  change specialize J (ι _ (cls J (factor a)) * ι _ (cls J (constant c))) = 0
  simp [specialize_ι, leading_factor]

/-- Specialization extracts the constant coordinate of the assembled class. -/
private theorem specialize_fromCoordinates (z : M₂ J) (f : copies k (CQuot J)) :
    specialize J (fromCoordinates J (z, f)) = z := by
  let s := (specialize J).toAddMonoidHom.comp
    ((grade (lineGroup J) 2).subtype.toAddMonoidHom.comp (fromCoordinates J))
  have hf : s (0, f) = 0 := by
    induction f using Finsupp.induction with
    | zero => exact map_zero s
    | single_add a c f _ _ ih =>
      have hc : s (0, Finsupp.single a c) = 0 := by
        change specialize J (fromCoordinates J (0, singleCopy a c)) = 0
        rw [fromCoordinates_mixed, specialize_mixed]
      simpa only [Prod.mk_add_mk, zero_add, hc, ih] using
        s.map_add (0, Finsupp.single a c) (0, f)
  have hz : s (z, 0) = z := by
    change specialize J (fromCoordinates J (z, 0)) = z
    rw [fromCoordinates_constant, specialize_includeConstants]
  change s (z, f) = z
  simpa only [Prod.mk_add_mk, add_zero, zero_add, hf, hz] using s.map_add (z, 0) (0, f)

/-- The relative tame residue extracts the mixed coordinate at the given point. -/
private theorem residueCoordinate_fromCoordinates (b : k) (z : M₂ J) (f : copies k (CQuot J)) :
    residueCoordinate J b (fromCoordinates J (z, f)) = f b := by
  classical
  let r := (residueCoordinate J b).comp
    ((grade (lineGroup J) 2).subtype.toAddMonoidHom.comp (fromCoordinates J))
  have hf : r (0, f) = f b := by
    induction f using Finsupp.induction with
    | zero => exact map_zero r
    | single_add a q f _ _ ih =>
      have hq : r (0, Finsupp.single a q) = Finsupp.single a q b := by
        change residueCoordinate J b (fromCoordinates J (0, singleCopy a q)) = _
        rw [fromCoordinates_mixed]
        obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective q.toMul
        have hqc : q = .ofMul (c : kˣ ⧸ J) := hc.symm
        rw [hqc]
        rw [Finsupp.single_apply]
        exact residueCoordinate_mixed J a b c
      simpa only [Prod.mk_add_mk, zero_add, hq, ih, Finsupp.add_apply] using
        r.map_add (0, Finsupp.single a q) (0, f)
  have hz : r (z, 0) = 0 := by
    change residueCoordinate J b (fromCoordinates J (z, 0)) = 0
    rw [fromCoordinates_constant, residueCoordinate_constants]
  change r (z, f) = f b
  simpa only [Prod.mk_add_mk, add_zero, zero_add, hf, hz] using r.map_add (z, 0) (0, f)

/-- Specialization and affine residues jointly determine the input to the assembly map. -/
private theorem fromCoordinates_injective : Function.Injective (fromCoordinates J) := by
  rintro ⟨x, f⟩ ⟨y, g⟩ h
  apply Prod.ext
  · apply Subtype.ext
    simpa only [specialize_fromCoordinates] using
      congrArg (fun z : M₂ (lineGroup J) ↦ specialize J z) h
  · apply Finsupp.ext
    intro b
    simpa only [residueCoordinate_fromCoordinates] using
      congrArg (fun z : M₂ (lineGroup J) ↦ residueCoordinate J b z) h

/-- Swapping the two unit entries of a symbol negates it. -/
private theorem reverse_symbol (f g : (RatFunc k)ˣ) :
    symbol (lineGroup J) f g = -symbol (lineGroup J) g f := by
  simpa only [map_mul, map_neg, toRel_ι, symbol] using
    congrArg (toRel (lineGroup J)) (MilnorK.ι_mul_ι_comm f g)

/-- The class of minus one vanishes when minus one belongs to the denominator. -/
private theorem cls_neg_one (hsign : (-1 : kˣ) ∈ J) :
    cls J (-1) = 0 := by
  have h : constant (-1 : kˣ) = -1 := by
    apply Units.ext
    change algebraMap k (RatFunc k) (-1) = -1
    rw [map_neg, map_one]
  exact congrArg Additive.ofMul ((QuotientGroup.eq_one_iff _).2
    (h ▸ Subgroup.mem_map_of_mem constant hsign))

/-- Negating a function preserves its class when minus one belongs to the denominator. -/
private theorem cls_neg (hsign : (-1 : kˣ) ∈ J) (f : (RatFunc k)ˣ) :
    cls J (-f) = cls J f := by
  have h : cls J (-1 * f) = cls J (-1) + cls J f := rfl
  rw [neg_one_mul, cls_neg_one J hsign, zero_add] at h
  exact h

/-- A symbol of a unit with itself vanishes when the denominator contains minus one. -/
private theorem diagonal_symbol (hsign : (-1 : kˣ) ∈ J) (f : (RatFunc k)ˣ) :
    symbol (lineGroup J) f f = 0 := by
  have h := congrArg (toRel (lineGroup J)) (MilnorK.ι_mul_ι_neg f)
  rw [map_mul, toRel_ι, toRel_ι, map_zero] at h
  change ι _ (cls J f) * ι _ (cls J (-f)) = 0 at h
  rwa [cls_neg J hsign] at h

/-- If `−1 ∈ J`, the product of the factors at distinct `a,b` is the sum of their two mixed products
with the secant difference `b−a`, in the indicated order. -/
private theorem pair_symbol (hsign : (-1 : kˣ) ∈ J) {a b : k} (hab : a ≠ b) :
    let c := constant (Units.mk0 (b - a) (sub_ne_zero.mpr hab.symm))
    symbol (lineGroup J) (factor a) (factor b) =
      symbol (lineGroup J) (factor a) c + symbol (lineGroup J) c (factor b) := by
  let c := constant (Units.mk0 (b - a) (sub_ne_zero.mpr hab.symm))
  have hc : (c : RatFunc k) = RatFunc.C b - RatFunc.C a := map_sub RatFunc.C b a
  have hsum : ((factor a / c : (RatFunc k)ˣ) : RatFunc k) +
      ((-(factor b / c) : (RatFunc k)ˣ) : RatFunc k) = 1 := by
    simp only [Units.val_neg, Units.val_div_eq_div_val]
    change (RatFunc.X - RatFunc.C a) / (c : RatFunc k) +
      -((RatFunc.X - RatFunc.C b) / (c : RatFunc k)) = 1
    rw [← sub_eq_add_neg, ← sub_div]
    have he : RatFunc.X - RatFunc.C a - (RatFunc.X - RatFunc.C b) = (c : RatFunc k) := by
      rw [hc]
      abel
    rw [he, div_self c.ne_zero]
  have h := ι_mul_ι_eq_zero (lineGroup J) hsum
  change ι _ (cls J (factor a / c)) * ι _ (cls J (-(factor b / c))) = 0 at h
  rw [cls_neg J hsign] at h
  have h' (f : (RatFunc k)ˣ) : ι (lineGroup J) (cls J (f / c)) =
      ι (lineGroup J) (cls J f) - ι (lineGroup J) (cls J c) :=
    map_sub (ι (lineGroup J)) (cls J f) (cls J c)
  rw [h', h', sub_mul, mul_sub, mul_sub] at h
  change symbol _ _ _ - symbol _ _ _ - (symbol _ _ _ - symbol (lineGroup J) c c) = 0 at h
  rw [diagonal_symbol J hsign, sub_zero] at h
  change symbol (lineGroup J) (factor a) (factor b) =
    symbol (lineGroup J) (factor a) c + symbol (lineGroup J) c (factor b)
  have he := sub_eq_zero.mp h
  rw [← he]
  abel

/-- Constant and mixed products span degree two for a split line with minus one in the
denominator. -/
private theorem fromCoordinates_surjective [IsAlgClosed k]
    (hsign : (-1 : kˣ) ∈ J) : Function.Surjective (fromCoordinates J) := by
  let R := (fromCoordinates J).range.map (grade (lineGroup J) 2).subtype.toAddMonoidHom
  have hconst (c d : kˣ) : symbol (lineGroup J) (constant c) (constant d) ∈ R := by
    refine ⟨fromCoordinates J (⟨symbol J c d, symbol_mem_grade_two c d⟩, 0), ⟨_, rfl⟩, ?_⟩
    change (fromCoordinates J (⟨symbol J c d, symbol_mem_grade_two c d⟩, 0) :
      MilnorKRel (lineGroup J)) = _
    rw [fromCoordinates_constant]
    exact map_symbol _ _ c d
  have hmixed (a : k) (c : kˣ) : symbol (lineGroup J) (factor a) (constant c) ∈ R := by
    refine ⟨fromCoordinates J (0, singleCopy a (.ofMul (c : kˣ ⧸ J))), ⟨_, rfl⟩, ?_⟩
    change (fromCoordinates J (0, singleCopy a (.ofMul (c : kˣ ⧸ J))) :
      MilnorKRel (lineGroup J)) = _
    rw [fromCoordinates_mixed]
    rfl
  intro z
  have allSymbols (f g : (RatFunc k)ˣ) : symbol (lineGroup J) f g ∈ R := by
    let ι' := ι (lineGroup J)
    suffices h : ∀ u v : LQuot J, ι' u * ι' v ∈ R from h (cls J f) (cls J g)
    intro u v
    let S := R.comap ((AddMonoidHom.mulLeft (ι' u)).comp ι')
    suffices hS : S = ⊤ by
      change v ∈ S
      rw [hS]
      trivial
    apply Factors.subgroup_eq_top
    · intro d
      let T := R.comap ((AddMonoidHom.mulRight (ι' (cls J (constant d)))).comp ι')
      have hT : T = ⊤ := Factors.subgroup_eq_top J T (fun c ↦ hconst c d) fun a ↦ hmixed a d
      change u ∈ T
      rw [hT]
      trivial
    · intro b
      let T := R.comap ((AddMonoidHom.mulRight (ι' (cls J (factor b)))).comp ι')
      have hT : T = ⊤ := by
        apply Factors.subgroup_eq_top
        · intro c
          change symbol (lineGroup J) (constant c) (factor b) ∈ R
          rw [reverse_symbol]
          exact R.neg_mem (hmixed b c)
        · intro a
          change symbol (lineGroup J) (factor a) (factor b) ∈ R
          by_cases h : a = b
          · rw [h, diagonal_symbol J hsign]
            exact R.zero_mem
          · rw [pair_symbol J hsign h]
            refine R.add_mem (hmixed _ _) ?_
            rw [reverse_symbol]
            exact R.neg_mem (hmixed _ _)
      change u ∈ T
      rw [hT]
      trivial
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ :=
    grade_induction z.property (P := (· ∈ R)) allSymbols (fun _ _ ↦ R.add_mem)
  exact ⟨w, Subtype.ext hw⟩

end DegreeTwo

/-- For algebraically closed `k` and `−1 ∈ J`, split degree two into the constant part and one copy
of `kˣ/J` per affine point, with the mixed symbol giving the inverse coordinate.
See Part A (The product in degree two) of `notes/relative-general.md`. Proof package F. -/
theorem line_degree_two [IsAlgClosed k] (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) :
    ∃ d : M₂ (lineGroup J) ≃+ M₂ J × (copies k (Additive (kˣ ⧸ J))),
      (∀ z : M₂ J, (d.symm (z, 0) : MilnorKRel (lineGroup J)) =
        MilnorKRel.map (algebraMap k (RatFunc k)) (H₀ := J) (H := lineGroup J)
          (Subgroup.le_comap_map _ _) z) ∧
      ∀ (a : k) (c : kˣ), (d.symm (0, singleCopy a (.ofMul (c : kˣ ⧸ J))) :
        MilnorKRel (lineGroup J)) = MilnorKRel.symbol (lineGroup J) (factor a)
          (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c) := by
  let e := AddEquiv.ofBijective (DegreeTwo.fromCoordinates J)
    ⟨DegreeTwo.fromCoordinates_injective J, DegreeTwo.fromCoordinates_surjective J hsign⟩
  refine ⟨e.symm, DegreeTwo.fromCoordinates_constant J, ?_⟩
  intro a c
  change (DegreeTwo.fromCoordinates J (0, singleCopy a (.ofMul (c : kˣ ⧸ J))) :
    MilnorKRel (lineGroup J)) = _
  rw [DegreeTwo.fromCoordinates_mixed]
  rfl

end MilnorAlgDep.Kronecker.RelativeLine
