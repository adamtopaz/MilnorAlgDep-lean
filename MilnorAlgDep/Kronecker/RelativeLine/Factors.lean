module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import MilnorAlgDep.Kronecker.Integral.RatFunc
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Factor coordinates on the rational line

The degree-one calculation in Part A of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RelativeLine

variable {k : Type*} [Field k]

/-- The denominator on the rational line obtained by embedding a subgroup of constant
units. Used in Part A of `notes/relative-general.md`. -/
abbrev lineGroup (J : Subgroup kˣ) := inField (RatFunc k) J

/-- The linear factor `X - C a` as a unit of the rational function field. Its class is
the affine coordinate generator in Part A of `notes/relative-general.md`. -/
def factor (a : k) : (RatFunc k)ˣ :=
  Units.mk0 (RatFunc.X - RatFunc.C a) (TauCeti.RatFunc.X_sub_C_ne_zero a)

namespace Factors

open Polynomial TauCeti

/-- The embedding of constant units into rational-function units. -/
abbrev constant : kˣ →* (RatFunc k)ˣ :=
  Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)

/-- The point of the affine line with coordinate `a`. -/
def affinePoint (a : k) : Place k (RatFunc k) :=
  Place.adicOfIrreducible (irreducible_X_sub_C a)

/-- At the affine point with coordinate `b : k`, the factor `X−a` has order one if `b=a` and zero
otherwise. -/
theorem ord_factor (a b : k) [Decidable (a = b)] :
    (affinePoint b).ord (factor a : RatFunc k) = if a = b then 1 else 0 := by
  change (affinePoint b).ord (RatFunc.X - RatFunc.C a) = _
  split_ifs with h
  · subst b
    exact Place.ord_adicOfIrreducible_X_sub_C_self a
  · apply Place.ord_adicOfIrreducible_X_sub_C_of_not_associated
    intro hab
    apply h
    exact Place.adicOfIrreducible_X_sub_C_injective
      ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).2 hab).symm

-- TODO(move): The shared Tau Ceti build lacks the module exporting this map.
/-- The leading coefficient of the normalized numerator defines a multiplicative map. -/
private def ratLeadingCoeff : RatFunc k →*₀ k where
  toFun f := f.num.leadingCoeff
  map_zero' := by simp
  map_one' := by simp
  map_mul' f g := by
    have h := congrArg leadingCoeff (RatFunc.num_denom_mul f g)
    simpa [(RatFunc.monic_denom _).leadingCoeff] using h

/-- The leading coefficient on rational-function units. -/
@[no_expose]
def leading : (RatFunc k)ˣ →* kˣ :=
  Units.map ((ratLeadingCoeff : RatFunc k →*₀ k) : RatFunc k →* k)

/-- The leading coefficient of a unit is the leading coefficient of its normalized numerator. -/
theorem leading_apply (f : (RatFunc k)ˣ) :
    (leading f : k) = (f : RatFunc k).num.leadingCoeff := by
  unfold leading
  rfl

/-- On polynomials the rational-function leading coefficient agrees with the polynomial leading
coefficient. -/
private theorem ratLeadingCoeff_algebraMap (p : k[X]) :
    ratLeadingCoeff (algebraMap k[X] (RatFunc k) p) = p.leadingCoeff := by
  change (algebraMap k[X] (RatFunc k) p).num.leadingCoeff = p.leadingCoeff
  rw [RatFunc.num_algebraMap]

/-- The leading coefficient retracts the embedding of constant units. -/
@[simp]
theorem leading_constant (c : kˣ) : leading (constant c) = c := by
  apply Units.ext
  change ratLeadingCoeff (RatFunc.C (c : k)) = c
  rw [← RatFunc.algebraMap_C, ratLeadingCoeff_algebraMap, leadingCoeff_C]

/-- Each linear factor is monic. -/
@[simp]
theorem leading_factor (a : k) : leading (factor a) = 1 := by
  apply Units.ext
  change ratLeadingCoeff (RatFunc.X - RatFunc.C a) = 1
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
    ratLeadingCoeff_algebraMap, (monic_X_sub_C a).leadingCoeff]

/-- The constant embedding modulo the chosen subgroup. -/
def constantQuot (J : Subgroup kˣ) :
    Additive (kˣ ⧸ J) →+ Additive ((RatFunc k)ˣ ⧸ lineGroup J) :=
  (QuotientGroup.map J (lineGroup J) constant (Subgroup.le_comap_map _ _)).toAdditive

/-- The constant embedding modulo the chosen subgroup on unit representatives. -/
@[simp]
theorem constantQuot_apply (J : Subgroup kˣ) (c : kˣ) :
    constantQuot J (.ofMul (c : kˣ ⧸ J)) =
      .ofMul (constant c : (RatFunc k)ˣ ⧸ lineGroup J) :=
  rfl

/-- The finite family of orders at affine points of a nonzero rational function. -/
private def orders : Additive (RatFunc k)ˣ →+ (k →₀ ℤ) where
  toFun x := Finsupp.ofSupportFinite (fun a ↦ (affinePoint a).ordAddMonoidHom x) (by
    induction x using Additive.rec with
    | ofMul f =>
      simp only [Function.support, Place.ordAddMonoidHom_apply]
      exact (RatFuncCurve.finite_setOf_ord_ne_zero f.ne_zero).preimage
        (Set.injOn_of_injective Place.adicOfIrreducible_X_sub_C_injective))
  map_zero' := Finsupp.ext fun a ↦ by simp [Finsupp.ofSupportFinite_coe]
  map_add' _ _ := Finsupp.ext fun a ↦ by simp [Finsupp.ofSupportFinite_coe]

/-- The affine order coordinate is the valuation order at that point. -/
private theorem orders_apply (f : (RatFunc k)ˣ) (a : k) :
    orders (.ofMul f) a = (affinePoint a).ord (f : RatFunc k) := by
  simp [orders, Finsupp.ofSupportFinite_coe]

/-- A linear factor has the singleton affine order vector at its zero. -/
private theorem orders_factor (a : k) :
    orders (.ofMul (factor a)) = Finsupp.single a 1 := by
  classical
  ext b
  rw [orders_apply, ord_factor, Finsupp.single_apply]

/-- A nonzero constant has zero order at every affine point. -/
private theorem orders_constant (c : kˣ) : orders (.ofMul (constant c)) = 0 :=
  Finsupp.ext fun a ↦ by
    rw [orders_apply, Finsupp.zero_apply]
    exact (affinePoint a).ord_algebraMap c

/-- The constant class and affine orders of a rational-function unit modulo the denominator. -/
private def coordinates (J : Subgroup kˣ) :
    Additive ((RatFunc k)ˣ ⧸ lineGroup J) →+ Additive (kˣ ⧸ J) × (k →₀ ℤ) :=
  quotLift _ (((QuotientGroup.mk' J).comp leading).toAdditive.prod orders) <| by
    rintro _ ⟨c, hc, rfl⟩
    change (Additive.ofMul (leading (constant c) : kˣ ⧸ J),
      orders (.ofMul (constant c))) = (0, 0)
    rw [leading_constant, orders_constant, (QuotientGroup.eq_one_iff _).2 hc]
    rfl

/-- A factor has trivial constant class and the singleton affine order vector. -/
private theorem coordinates_factor (J : Subgroup kˣ) (a : k) :
    coordinates J (.ofMul (factor a : (RatFunc k)ˣ ⧸ lineGroup J)) =
      (0, Finsupp.single a 1) := by
  change (Additive.ofMul (leading (factor a) : kˣ ⧸ J), orders (.ofMul (factor a))) = _
  rw [leading_factor, orders_factor]
  rfl

/-- A constant unit has its base class and no affine order coordinates. -/
private theorem coordinates_constant (J : Subgroup kˣ) (c : kˣ) :
    coordinates J (constantQuot J (.ofMul (c : kˣ ⧸ J))) =
      (.ofMul (c : kˣ ⧸ J), 0) := by
  change (Additive.ofMul (leading (constant c) : kˣ ⧸ J), orders (.ofMul (constant c))) = _
  rw [leading_constant, orders_constant]

/-- Assemble constant units and powers of affine factors from their additive coordinates. -/
private def fromCoordinates (J : Subgroup kˣ) :
    Additive (kˣ ⧸ J) × (k →₀ ℤ) →+ Additive ((RatFunc k)ˣ ⧸ lineGroup J) :=
  (constantQuot J).coprod (Finsupp.liftAddHom fun a ↦
    zmultiplesHom _ (.ofMul (factor a : (RatFunc k)ˣ ⧸ lineGroup J)))

/-- A singleton order vector yields the class of the corresponding power of a factor. -/
private theorem fromCoordinates_single (J : Subgroup kˣ) (a : k) (n : ℤ) :
    fromCoordinates J (0, Finsupp.single a n) =
      n • Additive.ofMul (factor a : (RatFunc k)ˣ ⧸ lineGroup J) := by
  simp [fromCoordinates, AddMonoidHom.coprod_apply]

/-- A constant coordinate alone yields the class of that constant in the ambient quotient. -/
private theorem fromCoordinates_constant (J : Subgroup kˣ) (q : Additive (kˣ ⧸ J)) :
    fromCoordinates J (q, 0) = constantQuot J q := by
  simp [fromCoordinates, AddMonoidHom.coprod_apply]

/-- Taking coordinates after assembling the factors and constant returns the starting coordinates.
-/
private theorem coordinates_leftInverse (J : Subgroup kˣ) :
    Function.LeftInverse (coordinates J) (fromCoordinates J) := by
  rintro ⟨q, f⟩
  have hc : coordinates J (fromCoordinates J (q, 0)) = (q, 0) := by
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective q.toMul
    have hq : q = .ofMul (c : kˣ ⧸ J) := hc.symm
    rw [hq, fromCoordinates_constant, coordinates_constant]
  have hf : coordinates J (fromCoordinates J (0, f)) = (0, f) := by
    induction f using Finsupp.induction with
    | zero => exact map_zero ((coordinates J).comp (fromCoordinates J))
    | single_add a n f _ _ ih =>
      have hsingle : coordinates J (fromCoordinates J (0, Finsupp.single a n)) =
          (0, Finsupp.single a n) := by
        rw [fromCoordinates_single, map_zsmul, coordinates_factor]
        ext b <;> simp
      simpa only [Prod.mk_add_mk, zero_add, AddMonoidHom.comp_apply, hsingle, ih] using
        ((coordinates J).comp (fromCoordinates J)).map_add (0, Finsupp.single a n) (0, f)
  simpa only [Prod.mk_add_mk, add_zero, zero_add, AddMonoidHom.comp_apply, hc, hf] using
    ((coordinates J).comp (fromCoordinates J)).map_add (q, 0) (0, f)

/-- A nonzero polynomial regarded as a unit of the rational function field. -/
private def unitOfPolynomial (p : k[X]) (hp : p ≠ 0) : (RatFunc k)ˣ :=
  Units.mk0 (algebraMap k[X] (RatFunc k) p) (RatFunc.algebraMap_ne_zero hp)

/-- A polynomial over an algebraically closed field splits as its leading coefficient times its
linear factors. -/
private theorem unitOfPolynomial_factorization [IsAlgClosed k] (p : k[X]) (hp : p ≠ 0) :
    unitOfPolynomial p hp =
      constant (Units.mk0 p.leadingCoeff (leadingCoeff_ne_zero.mpr hp)) *
        (p.roots.map factor).prod := by
  apply Units.ext
  change algebraMap k[X] (RatFunc k) p =
    RatFunc.C p.leadingCoeff * ((p.roots.map factor).prod : RatFunc k)
  conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
  rw [map_mul, RatFunc.algebraMap_C, map_multiset_prod,
    show ((p.roots.map factor).prod : RatFunc k) =
      (((p.roots.map factor).map (Units.val : (RatFunc k)ˣ → RatFunc k)).prod) from
        map_multiset_prod (Units.coeHom (RatFunc k)) _,
    Multiset.map_map, Multiset.map_map]
  congr 2
  congr 1
  funext a
  change algebraMap k[X] (RatFunc k) (X - C a) = RatFunc.X - RatFunc.C a
  rw [map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]

/-- Factoring numerator and denominator shows the assembled units represent every degree-one
class. -/
private theorem fromCoordinates_surjective [IsAlgClosed k] (J : Subgroup kˣ) :
    Function.Surjective (fromCoordinates J) := by
  let R := (fromCoordinates J).range
  let q : (RatFunc k)ˣ →* ((RatFunc k)ˣ ⧸ lineGroup J) := QuotientGroup.mk' _
  have hfactor (a : k) : Additive.ofMul (q (factor a)) ∈ R :=
    ⟨(0, Finsupp.single a 1), by rw [fromCoordinates_single, one_zsmul]; rfl⟩
  have hpoly (p : k[X]) (hp : p ≠ 0) :
      Additive.ofMul (q (unitOfPolynomial p hp)) ∈ R := by
    rw [unitOfPolynomial_factorization, map_mul, ofMul_mul]
    apply R.add_mem
    · exact ⟨(.ofMul ((Units.mk0 p.leadingCoeff (leadingCoeff_ne_zero.mpr hp)) : kˣ ⧸ J), 0),
        fromCoordinates_constant J _⟩
    · rw [map_multiset_prod, Multiset.map_map]
      induction p.roots using Multiset.induction_on with
      | empty => exact R.zero_mem
      | cons a r ih =>
        simpa only [Multiset.map_cons, Multiset.prod_cons, ofMul_mul, Function.comp_apply] using
          R.add_mem (hfactor a) ih
  intro x
  obtain ⟨f, hf⟩ := QuotientGroup.mk_surjective x.toMul
  have hx : x = .ofMul (f : (RatFunc k)ˣ ⧸ lineGroup J) := hf.symm
  subst x
  let num := unitOfPolynomial (f : RatFunc k).num (RatFunc.num_ne_zero f.ne_zero)
  let denom := unitOfPolynomial (f : RatFunc k).denom (RatFunc.denom_ne_zero _)
  have he : num / denom = f := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact RatFunc.num_div_denom (f : RatFunc k)
  change Additive.ofMul (q f) ∈ R
  rw [← he, _root_.map_div, ofMul_div]
  exact R.sub_mem (hpoly _ _) (hpoly _ _)

end Factors

/-- Use the leading coefficient modulo `J` and the finite family of signed root
multiplicities as coordinates on units of the split line modulo `J`.
See Part A (The product in degree two) of `notes/relative-general.md`. Proof package F. -/
theorem line_degree_one [IsAlgClosed k] (J : Subgroup kˣ) :
    ∃ d : Additive ((RatFunc k)ˣ ⧸ lineGroup J) ≃+ Additive (kˣ ⧸ J) × (k →₀ ℤ),
      (∀ a, d (.ofMul (factor a : (RatFunc k)ˣ ⧸ lineGroup J)) = (0, Finsupp.single a 1)) ∧
      ∀ c : kˣ,
        let x := Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c
        d (.ofMul (x : (RatFunc k)ˣ ⧸ lineGroup J)) = (.ofMul (c : kˣ ⧸ J), 0) := by
  let e := AddEquiv.ofBijective (Factors.fromCoordinates J)
    ⟨(Factors.coordinates_leftInverse J).injective, Factors.fromCoordinates_surjective J⟩
  have he : (e.symm : _ → _) = Factors.coordinates J :=
    funext fun x ↦ by
      obtain ⟨y, rfl⟩ := e.surjective x
      rw [e.symm_apply_apply]
      exact (Factors.coordinates_leftInverse J y).symm
  refine ⟨e.symm, ?_, ?_⟩
  · intro a
    rw [he]
    exact Factors.coordinates_factor J a
  · intro c
    rw [he]
    exact Factors.coordinates_constant J c

namespace Factors

/-- An additive subgroup containing the constants and the linear factors contains all unit
classes of the split rational line. -/
theorem subgroup_eq_top [IsAlgClosed k] (J : Subgroup kˣ)
    (S : AddSubgroup (Additive ((RatFunc k)ˣ ⧸ lineGroup J)))
    (hconstant : ∀ c : kˣ, constantQuot J (.ofMul (c : kˣ ⧸ J)) ∈ S)
    (hfactor : ∀ a : k, .ofMul (factor a : (RatFunc k)ˣ ⧸ lineGroup J) ∈ S) :
    S = ⊤ := by
  apply eq_top_iff.mpr
  intro x hx
  clear hx
  obtain ⟨⟨q, f⟩, rfl⟩ := fromCoordinates_surjective J x
  have hc : fromCoordinates J (q, 0) ∈ S := by
    obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective q.toMul
    have hq : q = .ofMul (c : kˣ ⧸ J) := hc.symm
    rw [hq, fromCoordinates_constant]
    exact hconstant c
  have hf : fromCoordinates J (0, f) ∈ S := by
    induction f using Finsupp.induction with
    | zero => exact (map_zero (fromCoordinates J)).symm ▸ S.zero_mem
    | single_add a n f _ _ ih =>
      have hn := S.zsmul_mem (hfactor a) n
      rw [← fromCoordinates_single] at hn
      have h := S.add_mem hn ih
      rw [← map_add, Prod.mk_add_mk, zero_add] at h
      exact h
  have h := S.add_mem hc hf
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add] at h
  exact h

end Factors

end MilnorAlgDep.Kronecker.RelativeLine
