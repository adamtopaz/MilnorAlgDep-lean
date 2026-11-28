module

public import MilnorAlgDep.Kronecker.Integral.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
public import TauCeti.FieldTheory.FunctionField.Place.OfValuationSubring

/-!
# Function fields of one variable: constants, (C1) and (C2)

Kronecker programme, integral theorem for function fields of curves (issue #35), following the
written proof `R5` ("Integral Milnor K-rings of function fields of curves over fields algebraic
over ℚ"), §9, items E18–E19: the axioms (C1) and (C2) of curve data
(`MilnorAlgDep.Kronecker.CurveData`) for an algebraic function field of one variable `F / k` in
the sense of Tau Ceti (`TauCeti.IsFunctionField k F`), whose points are the places of `F / k`
(`TauCeti.Place k F`: normalized discrete valuations of `F` trivial on `k`).

Everything here is a translation of theorems of Tau Ceti's function field library (Stichtenoth,
*Algebraic Function Fields and Codes*, Chapter I) into the vocabulary of `CurveData`:

* (C1): finiteness of zeros and poles (`TauCeti.Place.finite_setOf_ord_ne_zero`, Stichtenoth
  Corollary 1.3.4), the product formula (`TauCeti.Divisor.degree_principal`, Theorem 1.4.11),
  and "no zeros or poles implies constant" (`TauCeti.Divisor.principal_eq_zero_iff`; this is
  where `k` algebraically closed in `F`, `IsIntegrallyClosedIn k F`, is used).
* (C2): `TauCeti.Place.existsUnique_integers_eq` (Theorems 1.1.6, 1.1.13); the hypothesis of
  `CurveData` that the value group is cyclic is not needed.
* `trdeg (F | k) ≤ 1`: `TauCeti.IsFunctionField.trdeg_eq_one`.

The constants are the image of `k` in `F`, as a subfield (`FunctionFieldCurve.constants`).

## Main definitions

* `MilnorAlgDep.Kronecker.FunctionFieldCurve.constants`: the image of `k` in `F`.

## Main statements

* `MilnorAlgDep.Kronecker.FunctionFieldCurve.finite_mulSupport_valuation`,
  `MilnorAlgDep.Kronecker.FunctionFieldCurve.finprod_valuation_pow_degree`,
  `MilnorAlgDep.Kronecker.FunctionFieldCurve.mem_constants_of_forall_valuation_eq_one`: (C1).
* `MilnorAlgDep.Kronecker.FunctionFieldCurve.exists_integers_eq`: (C2).
* `MilnorAlgDep.Kronecker.FunctionFieldCurve.not_algebraicIndependent`: `trdeg (F | k) ≤ 1`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep

namespace Kronecker

namespace FunctionFieldCurve

open TauCeti WithZero Function

variable (k F : Type*) [Field k] [Field F] [Algebra k F]

/-- The constants of a field `F` over `k`: the image of `k` in `F`, as a subfield. -/
def constants : Subfield F := (algebraMap k F).fieldRange

variable {k F}

theorem mem_constants {f : F} : f ∈ constants k F ↔ ∃ c : k, algebraMap k F c = f :=
  RingHom.mem_fieldRange

theorem algebraMap_mem_constants (c : k) : algebraMap k F c ∈ constants k F :=
  mem_constants.mpr ⟨c, rfl⟩

/-- A place is trivial on the constants. -/
theorem valuation_eq_one_of_mem_constants (P : Place k F) {f : F} (hf : f ∈ constants k F)
    (hf0 : f ≠ 0) : P.valuation f = 1 := by
  obtain ⟨c, rfl⟩ := mem_constants.mp hf
  exact P.isTrivialOn.eq_one c fun h ↦ hf0 (by rw [h, map_zero])

/-- The order of a non-zero element is `0` exactly when its valuation is `1`. -/
theorem ord_eq_zero_iff_valuation_eq_one (P : Place k F) {f : F} (hf : f ≠ 0) :
    P.ord f = 0 ↔ P.valuation f = 1 := by
  rw [P.valuation_eq_exp_neg_ord hf, ← exp_zero, exp_injective.eq_iff, neg_eq_zero]

variable (hF : IsFunctionField k F)
include hF

/-! ### (C1) -/

/-- (C1) A non-zero element has valuation `≠ 1` at only finitely many places. -/
theorem finite_mulSupport_valuation {f : F} (hf : f ≠ 0) :
    (mulSupport fun P : Place k F ↦ P.valuation f).Finite :=
  (Place.finite_setOf_ord_ne_zero hF f).subset fun P hP h0 ↦
    hP ((ord_eq_zero_iff_valuation_eq_one P hf).mp h0)

/-- (C1) The product formula `∏ᶠ P, v_P f ^ deg P = 1`, that is `∑_P deg P · ord_P f = 0`
(Tau Ceti's `TauCeti.Divisor.degree_principal`, Stichtenoth Theorem 1.4.11). -/
theorem finprod_valuation_pow_degree {f : F} (hf : f ≠ 0) :
    ∏ᶠ P : Place k F, P.valuation f ^ P.degree = 1 := by
  set u : Fˣ := Units.mk0 f hf
  set s := (Divisor.principal hF u).support
  have hcoeff (P : Place k F) : (Divisor.principal hF u) P = P.ord f := by
    rw [← AlgebraicGeometry.WeilDivisor.coeff, Divisor.coeff_principal, Units.val_mk0]
  have hsub : mulSupport (fun P : Place k F ↦ P.valuation f ^ P.degree) ⊆ s := by
    intro P hP
    rw [Finset.mem_coe, Divisor.mem_support_principal_iff, Units.val_mk0]
    intro h0
    rw [mem_mulSupport, (ord_eq_zero_iff_valuation_eq_one P hf).mp h0, one_pow] at hP
    exact hP rfl
  have hdeg := Divisor.degree_principal hF u
  rw [Divisor.degree_eq_sum_support] at hdeg
  rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
  calc ∏ P ∈ s, P.valuation f ^ P.degree
      = ∏ P ∈ s, exp (-((Divisor.principal hF u) P * P.degree)) := by
        refine Finset.prod_congr rfl fun P _ ↦ ?_
        rw [P.valuation_eq_exp_neg_ord hf, ← exp_nsmul, hcoeff, nsmul_eq_mul, mul_neg, mul_comm]
    _ = 1 := by
        rw [CurveData.prod_exp, Finset.sum_neg_distrib, hdeg, neg_zero, exp_zero]

/-- (C1) A non-zero element with valuation `1` at every place is a constant, if `k` is
algebraically closed in `F` (Tau Ceti's `TauCeti.Divisor.principal_eq_zero_iff`). -/
theorem mem_constants_of_forall_valuation_eq_one (hex : IsIntegrallyClosedIn k F) {f : F}
    (hf : f ≠ 0) (h : ∀ P : Place k F, P.valuation f = 1) : f ∈ constants k F := by
  have h0 : Divisor.principal hF (Units.mk0 f hf) = 0 := by
    refine AlgebraicGeometry.WeilDivisor.ext fun P ↦ ?_
    rw [Divisor.coeff_principal, AlgebraicGeometry.WeilDivisor.coeff_zero, Units.val_mk0]
    exact (ord_eq_zero_iff_valuation_eq_one P hf).mpr (h P)
  obtain ⟨c, hc⟩ := (Divisor.principal_eq_zero_iff hF hex _).mp h0
  exact mem_constants.mpr ⟨c, hc⟩

/-! ### (C2) -/

/-- (C2) Every valuation subring `O ≠ F` containing `k` is the valuation ring of a place
(Tau Ceti's `TauCeti.Place.existsUnique_integers_eq`, Stichtenoth Theorems 1.1.6 and 1.1.13). -/
theorem exists_integers_eq (O : ValuationSubring F) (hO : O ≠ ⊤)
    (hk : ∀ c : k, algebraMap k F c ∈ O) : ∃ P : Place k F, P.integers = O :=
  (Place.existsUnique_integers_eq hF hk hO).exists

/-! ### `trdeg (F | k) ≤ 1` -/

/-- `trdeg (F | k) ≤ 1`: no two elements of `F` are algebraically independent over the
constants. -/
theorem not_algebraicIndependent (x y : F) :
    ¬ AlgebraicIndependent (constants k F) ![x, y] := by
  intro h
  let : Algebra k (constants k F) := (algebraMap k F).rangeRestrictField.toAlgebra
  have : IsScalarTower k (constants k F) F := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have h' : AlgebraicIndependent k ![x, y] :=
    h.restrictScalars (algebraMap k F).rangeRestrictField.injective
  have h1 := h'.lift_cardinalMk_le_trdeg
  rw [hF.trdeg_eq_one] at h1
  simp at h1

end FunctionFieldCurve

end Kronecker

end MilnorAlgDep
