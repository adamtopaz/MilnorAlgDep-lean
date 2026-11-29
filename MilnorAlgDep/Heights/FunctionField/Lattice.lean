module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import MilnorAlgDep.Heights.FunctionField.Defs
public import MilnorAlgDep.Heights.Space
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.ClassNumber

import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# The principal-divisor lattice and its realification

Stage I, Lemmas 2–3 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti
open scoped TensorProduct

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Every degree-zero divisor has a positive principal multiple.
Stage I, Lemmas 2–3 of `notes/heights-function-fields.md`. -/
def PrincipalMultiples (hK : IsFunctionField k K) : Prop :=
  ∀ D : Divisor k K, Divisor.degree D = 0 →
    ∃ (n : ℕ) (x : Kˣ), 0 < n ∧ Divisor.principal hK x = n • D

/-- Over a finite base field the degree-zero divisor class group is torsion.
Stage I, Lemma 2 of `notes/heights-function-fields.md` (FF1). -/
theorem principalMultiples [Finite k] (hK : IsFunctionField k K) :
    PrincipalMultiples hK := by
  intro D hD
  let := Divisor.finite_ker_degreeClass hK
  let n := Nat.card (Divisor.degreeClass hK).ker
  let A : (Divisor.degree (k := k) (F := K)).ker :=
    ⟨D, AddMonoidHom.mem_ker.mpr hD⟩
  have hz : Divisor.degreeZeroClassHom hK (n • A) = 0 := by
    rw [map_nsmul]
    exact card_nsmul_eq_zero'
  obtain ⟨x, hx⟩ := (Divisor.degreeZeroClassHom_eq_zero_iff hK).mp hz
  exact ⟨n, x, Nat.card_pos, hx⟩

/-- The principal divisor of a full-constant class, valued in the degree-zero divisors.
Stage I, Lemma 2 of `notes/heights-function-fields.md` (FF1). -/
def divMap (hK : IsFunctionField k K) :
    Additive (PG k K) →+ (Divisor.degree (k := k) (F := K)).ker := by
  let f := (Divisor.principalHom hK).codRestrict (Divisor.degree (k := k) (F := K)).ker
    (fun x ↦ AddMonoidHom.mem_ker.mpr (by
      rw [Divisor.principalHom_apply]
      exact Divisor.degree_principal hK x.toMul))
  let fmul : Kˣ →* Multiplicative (Divisor.degree (k := k) (F := K)).ker :=
    f.toMultiplicative
  refine (QuotientGroup.lift (constUnits k K) fmul ?_).toAdditive
  rintro x ⟨a, rfl⟩
  change f (.ofMul (Units.map (algebraMap k K : k →* K) a)) = 0
  apply Subtype.ext
  change (Divisor.principalHom hK) (.ofMul (Units.map (algebraMap k K : k →* K) a)) = 0
  rw [Divisor.principalHom_ofMul]
  exact Divisor.principal_eq_zero_of_isAlgebraic hK (isAlgebraic_algebraMap (a : k))

/-- On unit representatives the lattice map is Tau Ceti’s principal divisor.
Stage I, Lemma 2 of `notes/heights-function-fields.md` (FF1). -/
theorem divMap_mk (hK : IsFunctionField k K) (x : Kˣ) :
    (divMap hK (.ofMul (x : PG k K)) : Divisor k K) = Divisor.principal hK x := by
  change (Divisor.principalHom hK) (.ofMul x) = Divisor.principal hK x
  exact Divisor.principalHom_ofMul hK x

/-- With exact constants, classes embed as the kernel of the map to degree-zero divisor classes.
Stage I, Lemma 2 of `notes/heights-function-fields.md` (FF1). -/
theorem lattice (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) :
    Function.Injective (divMap hK) ∧
      (divMap hK).range = (Divisor.degreeZeroClassHom hK).ker := by
  constructor
  · apply (injective_iff_map_eq_zero (divMap hK)).mpr
    intro a ha
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
    have hax : Additive.ofMul (x : PG k K) = a := congrArg Additive.ofMul hx
    have hz : Divisor.principal hK x = 0 := by
      rw [← divMap_mk, hax, ha]
      rfl
    have hc : x ∈ constUnits k K :=
      mem_constUnits.mpr ((Divisor.principal_eq_zero_iff hK exK x).mp hz)
    exact hax ▸ congrArg Additive.ofMul ((QuotientGroup.eq_one_iff x).mpr hc)
  · ext A
    rw [AddMonoidHom.mem_ker, Divisor.degreeZeroClassHom_eq_zero_iff]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
      exact ⟨x, (divMap_mk hK x).symm.trans (congrArg (fun y : PG k K ↦
        ((divMap hK (.ofMul y)) : Divisor k K)) hx)⟩
    · rintro ⟨x, hx⟩
      exact ⟨.ofMul (x : PG k K), Subtype.ext ((divMap_mk hK x).trans hx)⟩

/-- The principal-divisor index equals the size of the degree-zero divisor class group.
Stage I, Lemma 2 of `notes/heights-function-fields.md` (FF1). -/
theorem lattice_index [Finite k] (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) :
    (divMap hK).range.FiniteIndex ∧
      (divMap hK).range.index = Nat.card (Divisor.degreeClass hK).ker := by
  let := Divisor.finite_ker_degreeClass hK
  let f := Divisor.degreeZeroClassHom hK
  let e : f.range ≃ (Divisor.degreeClass hK).ker :=
    Equiv.ofBijective Subtype.val
      ⟨Subtype.val_injective, fun c ↦ by
        obtain ⟨D, hD⟩ := Divisor.degreeZeroClassHom_surjective hK c
        exact ⟨⟨c, ⟨D, hD⟩⟩, rfl⟩⟩
  let : Finite f.range := Finite.of_injective e e.injective
  rw [(lattice hK exK).2]
  exact ⟨AddSubgroup.finiteIndex_ker f, (AddSubgroup.index_ker f).trans (Nat.card_congr e)⟩

/-- The real zero-sum vector with coordinates given by negative orders weighted by place degree.
Stage I, Lemma 3 of `notes/heights-function-fields.md` (FF1). -/
def logVector (hK : IsFunctionField k K) : Additive (PG k K) →+ X (Place k K) := by
  let weight : Divisor k K →+ (Place k K →₀ ℝ) :=
    Finsupp.liftAddHom fun P ↦ (Finsupp.singleAddHom P).comp
      (AddMonoidHom.mk' (fun n : ℤ ↦ -((n * P.degree : ℤ) : ℝ)) (by
        intro m n
        rw [add_mul, Int.cast_add, neg_add]))
  refine (weight.comp ((Divisor.degree (k := k) (F := K)).ker.subtype.comp
    (divMap hK))).codRestrict _ fun x ↦ ?_
  let D := divMap hK x
  change Finsupp.linearCombination ℝ (fun _ : Place k K ↦ (1 : ℝ))
    (weight (D : Divisor k K)) = 0
  dsimp only [weight]
  rw [Finsupp.liftAddHom_apply, map_finsuppSum]
  simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, AddMonoidHom.mk'_apply,
    Finsupp.linearCombination_single, smul_eq_mul, mul_one, Finsupp.sum]
  rw [Finset.sum_neg_distrib, ← Int.cast_sum]
  change -(↑((D : Divisor k K).sum fun P n ↦ n * P.degree) : ℝ) = 0
  rw [← Divisor.degree_apply, AddMonoidHom.mem_ker.mp D.property, Int.cast_zero, neg_zero]

/-- The coordinate of the real vector at a place is the negative order times its degree.
Stage I, Lemma 3 of `notes/heights-function-fields.md` (FF1). -/
theorem logVector_apply (hK : IsFunctionField k K) (x : PG k K) (P : Place k K) :
    (logVector hK (.ofMul x)).val P = -(P.degree : ℝ) * ordClass P x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  rw [ordClass_mk]
  classical
  simp only [logVector, AddMonoidHom.codRestrict_apply, AddMonoidHom.comp_apply,
    AddSubgroup.subtype_apply, divMap_mk, Finsupp.liftAddHom_apply, AddMonoidHom.mk'_apply,
    Finsupp.singleAddHom_apply, Finsupp.sum_apply]
  rw [Finsupp.sum_eq_single P]
  · rw [Finsupp.single_eq_same]
    change -(((Divisor.principal hK x).coeff P * P.degree : ℤ) : ℝ) = _
    rw [Divisor.coeff_principal]
    push_cast
    ring
  · intro W _ hWP
    exact Finsupp.single_eq_of_ne hWP.symm
  · intro _
    simp

namespace Lattice

/-- A vector in the zero-sum space has coordinate sum zero over its support. -/
private theorem coord_sum {I : Type*} (z : X I) : ∑ i ∈ z.val.support, z.val i = 0 := by
  have hz := LinearMap.mem_ker.mp z.property
  change Finsupp.linearCombination ℝ (fun _ : I ↦ (1 : ℝ)) z.val = 0 at hz
  simpa only [Finsupp.linearCombination_apply, smul_eq_mul, mul_one, Finsupp.sum] using hz

/-- The mass is the sum of the positive parts of the coordinates. -/
private theorem mass_eq_positive_sum {I : Type*} (z : X I) :
    mass z = z.val.sum (fun _ a ↦ max a 0) := by
  unfold mass Finsupp.sum
  rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul]
  have h (a : ℝ) : max a 0 * 2 = |a| + a := by
    rcases le_total 0 a with ha | ha
    · rw [max_eq_left ha, abs_of_nonneg ha]
      ring
    · rw [max_eq_right ha, abs_of_nonpos ha]
      ring
  simp_rw [h, Finset.sum_add_distrib, coord_sum, add_zero]

end Lattice

/-- The mass of the real vector equals the pole height.
Stage I, Lemma 3 of `notes/heights-function-fields.md` (FF1). -/
theorem mass_logVector (hK : IsFunctionField k K) (x : PG k K) :
    mass (logVector hK (.ofMul x)) = poleHeight hK le_rfl x := by
  classical
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  let z := logVector hK (.ofMul (x : PG k K))
  let D := Divisor.poles hK x
  have hcoord (P : Place k K) : max (z.val P) 0 = (D.coeff P : ℝ) * P.degree := by
    change max ((logVector hK (.ofMul (x : PG k K))).val P) 0 =
      ((Divisor.poles hK x).coeff P : ℝ) * P.degree
    rw [logVector_apply, ordClass_mk, Divisor.coeff_poles]
    push_cast
    rw [show -(P.degree : ℝ) * (P.ord (x : K) : ℝ) =
      -(P.ord (x : K) : ℝ) * (P.degree : ℝ) by ring]
    simpa only [zero_mul] using
      (max_mul_of_nonneg (-(P.ord (x : K) : ℝ)) 0 (Nat.cast_nonneg P.degree)).symm
  rw [poleHeight_mk, Lattice.mass_eq_positive_sum, Divisor.degree_eq_sum_support, Int.cast_sum]
  change z.val.sum (fun _ a ↦ max a 0) = ∑ P ∈ D.support, ((D P * P.degree : ℤ) : ℝ)
  let s := z.val.support ∪ D.support
  rw [Finsupp.sum_of_support_subset z.val (show z.val.support ⊆ s from Finset.subset_union_left)
    _ (by simp)]
  have hD := Finsupp.sum_of_support_subset D (show D.support ⊆ s from Finset.subset_union_right)
    (fun P n ↦ ((n * P.degree : ℤ) : ℝ)) (by simp)
  change _ = D.sum (fun P n ↦ ((n * P.degree : ℤ) : ℝ))
  rw [hD]
  apply Finset.sum_congr rfl
  intro P _
  push_cast
  exact hcoord P

set_option maxSynthPendingDepth 10 in
/-- The weighted divisor map gives the algebraic realification of the quotient by constants.
Stage I, Lemma 3 of `notes/heights-function-fields.md` (FF1). -/
theorem realification (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    (hM : PrincipalMultiples hK) :
    ∃ E : (ℝ ⊗[ℤ] Additive (PG k K)) ≃ₗ[ℝ] X (Place k K),
      ∀ x, E (1 ⊗ₜ[ℤ] x) = logVector hK x := by sorry

end MilnorAlgDep.Heights.FunctionField
