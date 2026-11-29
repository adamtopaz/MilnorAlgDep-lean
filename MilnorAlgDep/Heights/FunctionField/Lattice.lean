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

/-- Every degree-zero divisor of a one-variable function field over a finite base has a
positive principal multiple.
Stage I, Lemma 2 of `notes/heights-function-fields.md`. -/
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

/-- The principal divisor of a unit class modulo the image of the base-field units, valued in
the degree-zero divisors.
Stage I, Lemma 2 of `notes/heights-function-fields.md`. -/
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
Stage I, Lemma 2 of `notes/heights-function-fields.md`. -/
theorem divMap_mk (hK : IsFunctionField k K) (x : Kˣ) :
    (divMap hK (.ofMul (x : PG k K)) : Divisor k K) = Divisor.principal hK x := by
  change (Divisor.principalHom hK) (.ofMul x) = Divisor.principal hK x
  exact Divisor.principalHom_ofMul hK x

namespace Lattice

/-- The principal divisors are the degree-zero divisors with trivial class. -/
private theorem divMap_range (hK : IsFunctionField k K) :
    (divMap hK).range = (Divisor.degreeZeroClassHom hK).ker := by
  ext A
  rw [AddMonoidHom.mem_ker, Divisor.degreeZeroClassHom_eq_zero_iff]
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
    exact ⟨x, (divMap_mk hK x).symm.trans (congrArg (fun y : PG k K ↦
      ((divMap hK (.ofMul y)) : Divisor k K)) hx)⟩
  · rintro ⟨x, hx⟩
    exact ⟨.ofMul (x : PG k K), Subtype.ext ((divMap_mk hK x).trans hx)⟩

end Lattice

/-- In a one-variable function field over its exact constants, the principal-divisor map embeds
unit classes modulo constant units as the kernel of the map to degree-zero divisor classes.
Stage I, Lemma 2 of `notes/heights-function-fields.md`. -/
theorem lattice (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) :
    Function.Injective (divMap hK) ∧
      (divMap hK).range = (Divisor.degreeZeroClassHom hK).ker := by
  refine ⟨(injective_iff_map_eq_zero (divMap hK)).mpr ?_, Lattice.divMap_range hK⟩
  intro a ha
  obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
  have hax : Additive.ofMul (x : PG k K) = a := congrArg Additive.ofMul hx
  have hz : Divisor.principal hK x = 0 := by
    rw [← divMap_mk, hax, ha]
    rfl
  have hc : x ∈ constUnits k K :=
    mem_constUnits.mpr ((Divisor.principal_eq_zero_iff hK exK x).mp hz)
  exact hax ▸ congrArg Additive.ofMul ((QuotientGroup.eq_one_iff x).mpr hc)

/-- In a one-variable function field over a finite base, the principal divisors have finite
index in the degree-zero divisor group, equal to the size of the degree-zero divisor class group.
Stage I, Lemma 2 of `notes/heights-function-fields.md`. -/
theorem lattice_index [Finite k] (hK : IsFunctionField k K) :
    (divMap hK).range.FiniteIndex ∧
      (divMap hK).range.index = Nat.card (Divisor.degreeClass hK).ker := by
  let := Divisor.finite_ker_degreeClass hK
  let f := Divisor.degreeZeroClassHom hK
  have hindex : f.ker.index = Nat.card (Divisor.degreeClass hK).ker := by
    rw [AddSubgroup.index_ker,
      f.range_eq_top_of_surjective (Divisor.degreeZeroClassHom_surjective hK)]
    exact Nat.card_congr AddSubgroup.topEquiv.toEquiv
  rw [Lattice.divMap_range, AddSubgroup.finiteIndex_iff, hindex]
  exact ⟨Nat.card_pos.ne', rfl⟩

/-- The real zero-sum vector with coordinates given by negative orders weighted by place degree.
Stage I, Lemma 3 of `notes/heights-function-fields.md`. -/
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
Stage I, Lemma 3 of `notes/heights-function-fields.md`. -/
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
Stage I, Lemma 3 of `notes/heights-function-fields.md`. -/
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

namespace Lattice

open AlgebraicGeometry TensorProduct

set_option maxSynthPendingDepth 10 in
/-- The real-linear extension of the weighted divisor map. -/
private def tensorLog (hK : IsFunctionField k K) :
    (ℝ ⊗[ℤ] Additive (PG k K)) →ₗ[ℝ] X (Place k K) :=
  AlgebraTensorModule.lift
    { toFun := fun r ↦ r • (logVector hK).toIntLinearMap
      map_add' := fun r s ↦ add_smul r s _
      map_smul' := fun r s ↦ mul_smul r s _ }

set_option maxSynthPendingDepth 10 in
/-- Evaluating the linear extension on a pure tensor scales the weighted divisor. -/
private theorem tensorLog_tmul (hK : IsFunctionField k K) (r : ℝ) (a : Additive (PG k K)) :
    tensorLog hK (r ⊗ₜ[ℤ] a) = r • logVector hK a := rfl

/-- Every place of a one-variable function field has a nonzero real degree. -/
private theorem degree_ne_zero (hK : IsFunctionField k K) (P : Place k K) :
    (P.degree : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (P.one_le_degree_of_isFunctionField hK))

set_option maxSynthPendingDepth 10 in
/-- For a one-variable function field over exact constants, flatness preserves the divisor
embedding and the nonzero weights give an injective real-linear extension. -/
private theorem tensorLog_injective (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) :
    Function.Injective (tensorLog hK) := by
  classical
  let f : Additive (PG k K) →ₗ[ℤ] Divisor k K :=
    ((Divisor.degree (k := k) (F := K)).ker.subtype.comp (divMap hK)).toIntLinearMap
  have hf : Function.Injective f :=
    Subtype.val_injective.comp (lattice hK exK).1
  let g : (ℝ ⊗[ℤ] Additive (PG k K)) →ₗ[ℝ] (Place k K →₀ ℝ) :=
    (finsuppScalarRight ℤ ℝ ℝ (Place k K)).toLinearMap.comp
      (AlgebraTensorModule.lTensor ℝ ℝ f)
  have hg : Function.Injective g :=
    (finsuppScalarRight ℤ ℝ ℝ (Place k K)).injective.comp
      (Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) f hf)
  have hcoord (P : Place k K) :
      (Finsupp.lapply P ∘ₗ (X (Place k K)).subtype) ∘ₗ tensorLog hK =
        -(P.degree : ℝ) • (Finsupp.lapply P ∘ₗ g) := by
    apply AlgebraTensorModule.ext
    intro r a
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
    have hax : Additive.ofMul (x : PG k K) = a := congrArg Additive.ofMul hx
    rw [← hax]
    change (tensorLog hK (r ⊗ₜ[ℤ] Additive.ofMul (x : PG k K))).val P =
      -(P.degree : ℝ) * (g (r ⊗ₜ[ℤ] Additive.ofMul (x : PG k K))) P
    rw [tensorLog_tmul]
    change r * (logVector hK (.ofMul (x : PG k K))).val P = _
    have hfx : f (.ofMul (x : PG k K)) = Divisor.principal hK x := divMap_mk hK x
    simp only [g, LinearMap.comp_apply, AlgebraTensorModule.lTensor_tmul, hfx,
      LinearEquiv.coe_coe, finsuppScalarRight_apply_tmul_apply, logVector_apply, ordClass_mk]
    change r * (-(P.degree : ℝ) * (P.ord (x : K) : ℝ)) =
      -(P.degree : ℝ) * ((Divisor.principal hK x).coeff P • r)
    rw [Divisor.coeff_principal, zsmul_eq_mul]
    ring
  apply (injective_iff_map_eq_zero (tensorLog hK)).mpr
  intro z hz
  apply hg
  rw [map_zero]
  ext P
  have he := LinearMap.congr_fun (hcoord P) z
  change (tensorLog hK z).val P = -(P.degree : ℝ) * (g z) P at he
  rw [hz, Submodule.coe_zero, Finsupp.zero_apply] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (neg_ne_zero.mpr (degree_ne_zero hK P))

set_option maxSynthPendingDepth 10 in
/-- In a one-variable function field where each degree-zero divisor has a positive principal
multiple, a two-place divisor supplies the corresponding root in the range. -/
private theorem root_mem_tensorLog_range (hK : IsFunctionField k K) (hM : PrincipalMultiples hK)
    (P O : Place k K) : root P O ∈ (tensorLog hK).range := by
  classical
  let D : Divisor k K := Finsupp.single P (O.degree : ℤ) - Finsupp.single O (P.degree : ℤ)
  have hD : Divisor.degree D = 0 := by
    change Divisor.degree (Finsupp.single P (O.degree : ℤ) -
      Finsupp.single O (P.degree : ℤ)) = 0
    rw [Divisor.degree_sub, Divisor.degree_single, Divisor.degree_single, mul_comm, sub_self]
  obtain ⟨n, x, hn, hx⟩ := hM D hD
  let c : ℝ := -(n : ℝ) * P.degree * O.degree
  have hc : c ≠ 0 := mul_ne_zero
    (mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')) (degree_ne_zero hK P))
    (degree_ne_zero hK O)
  have hv : logVector hK (.ofMul (x : PG k K)) = c • root P O := by
    apply Subtype.ext
    ext W
    rw [logVector_apply, ordClass_mk, ← Divisor.coeff_principal hK x W, hx]
    change -(W.degree : ℝ) * ((n • D).coeff W : ℝ) =
      c * (Finsupp.single P 1 - Finsupp.single O 1 : Place k K →₀ ℝ) W
    rw [WeilDivisor.coeff_nsmul, Int.cast_mul, Int.cast_natCast]
    simp only [WeilDivisor.coeff, D, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases hPW : P = W <;> by_cases hOW : O = W <;> simp [c, hPW, hOW] <;> ring
  refine ⟨c⁻¹ • (1 ⊗ₜ[ℤ] Additive.ofMul (x : PG k K)), ?_⟩
  rw [map_smul, tensorLog_tmul, one_smul, hv, inv_smul_smul₀ hc]

/-- Every zero-sum vector is a finite sum of weighted roots with a fixed reference place. -/
private theorem sum_roots {I : Type*} (z : X I) (o : I) :
    ∑ i ∈ z.val.support, z.val i • root i o = z := by
  apply Subtype.ext
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul, root, smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finset.sum_sub_distrib, ← Finsupp.single_finsetSum, coord_sum, Finsupp.single_zero, sub_zero]
  exact Finsupp.sum_single _

set_option maxSynthPendingDepth 10 in
/-- If every degree-zero divisor of a one-variable function field has a positive principal
multiple, the linear extension covers the zero-sum space because its range contains all roots. -/
private theorem tensorLog_surjective (hK : IsFunctionField k K) (hM : PrincipalMultiples hK) :
    Function.Surjective (tensorLog hK) := by
  obtain ⟨O⟩ := Place.nonempty hK
  intro z
  change z ∈ (tensorLog hK).range
  rw [← sum_roots z O]
  exact Submodule.sum_mem _ fun P _ ↦
    Submodule.smul_mem _ _ (root_mem_tensorLog_range hK hM P O)

end Lattice

set_option maxSynthPendingDepth 10 in
/-- For a one-variable function field over exact constants, if every degree-zero divisor has a
positive principal multiple, the weighted divisor map identifies the realification of the
unit quotient modulo constants with the real zero-sum space.
Stage I, Lemma 3 of `notes/heights-function-fields.md`. -/
theorem realification (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    (hM : PrincipalMultiples hK) :
    ∃ E : (ℝ ⊗[ℤ] Additive (PG k K)) ≃ₗ[ℝ] X (Place k K),
      ∀ x, E (1 ⊗ₜ[ℤ] x) = logVector hK x := by
  let E := LinearEquiv.ofBijective (Lattice.tensorLog hK)
    ⟨Lattice.tensorLog_injective hK exK, Lattice.tensorLog_surjective hK hM⟩
  refine ⟨E, fun x ↦ ?_⟩
  change Lattice.tensorLog hK (1 ⊗ₜ[ℤ] x) = logVector hK x
  rw [Lattice.tensorLog_tmul, one_smul]

end MilnorAlgDep.Heights.FunctionField
