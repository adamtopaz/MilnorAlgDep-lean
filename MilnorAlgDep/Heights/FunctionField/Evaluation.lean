module

public import MilnorAlgDep.Kronecker.Rational.CurveInterfaces
public import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
public import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree

/-!
# Evaluation at a second place

Stage II, Lemma 9 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti AlgebraicGeometry

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A section with at most a simple pole at `P` is regular at every other place
(Stage II, Lemma 9 of `notes/heights-function-fields.md`). -/
theorem section_mem_integers {P W : Place k K} (hPW : P ≠ W)
    (z : riemannRochSpace (WeilDivisor.ofPoint P)) : (z : K) ∈ W.integers := by
  rw [W.mem_integers_iff]
  simpa only [WeilDivisor.coeff_ofPoint_of_ne hPW.symm, WithZero.exp_zero] using
    mem_riemannRochSpace_iff.mp z.property W

/-- Residue evaluation at `W` on sections with at most a simple pole at `P`.
Stage II, Lemma 9 of `notes/heights-function-fields.md` (FF4). -/
def evalAt {P W : Place k K} (hPW : P ≠ W) :
    riemannRochSpace (WeilDivisor.ofPoint P) →ₗ[k] W.ResidueField :=
  (W.filtrationResidue (a := 0) (s := 1) (by rw [W.ord_one, neg_zero])).comp
    (Submodule.inclusion fun z hz ↦ W.mem_filtration_zero_iff.mpr
      (section_mem_integers hPW ⟨z, hz⟩))

/-- Residue evaluation agrees with the function value on the Riemann–Roch space.
Stage II, Lemma 9 of `notes/heights-function-fields.md` (FF4). -/
theorem evalAt_apply {P W : Place k K} (hPW : P ≠ W)
    (z : riemannRochSpace (WeilDivisor.ofPoint P)) :
    evalAt hPW z = Kronecker.RationalCurve.value W (z : K) := by
  rw [evalAt, LinearMap.comp_apply, Place.filtrationResidue_apply,
    Kronecker.RationalCurve.value_of_mem W (section_mem_integers hPW z)]
  congr 1
  exact Subtype.ext (one_mul (z : K))

/-- The kernel is the space of sections that also vanish at the evaluation place.
Stage II, Lemma 9 of `notes/heights-function-fields.md` (FF4). -/
theorem ker_evalAt {P W : Place k K} (hPW : P ≠ W) :
    (evalAt hPW).ker = (riemannRochSpace (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W)).comap
      (riemannRochSpace (WeilDivisor.ofPoint P)).subtype := by
  ext z
  rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
  by_cases hz : (z : K) = 0
  · rw [show z = 0 from Subtype.ext hz]
    simp only [map_zero, Submodule.coe_zero, Submodule.zero_mem]
  rw [evalAt_apply, Kronecker.RationalCurve.value_of_mem W (section_mem_integers hPW z),
    W.residue_eq_zero_iff_ord_pos hz, mem_riemannRochSpace_iff_neg_le_ord hz]
  change 0 < W.ord (z : K) ↔ _
  constructor
  · intro h Q
    by_cases hQ : Q = W
    · subst Q
      simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hPW.symm,
        WeilDivisor.coeff_ofPoint_self]
      omega
    · simpa only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hQ, sub_zero] using
        (mem_riemannRochSpace_iff_neg_le_ord hz).mp z.property Q
  · intro h
    have hW := h W
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hPW.symm,
      WeilDivisor.coeff_ofPoint_self] at hW
    omega

/-- Evaluation is onto when the dimension drop equals the residue degree.
Stage II, Lemma 9 of `notes/heights-function-fields.md` (FF4). -/
theorem evalAt_surjective_of_dim (hK : IsFunctionField k K) {P W : Place k K} (hPW : P ≠ W)
    (hd : Divisor.dim (WeilDivisor.ofPoint P) =
      Divisor.dim (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W) + W.degree) :
    Function.Surjective (evalAt hPW) := by
  let _ := finiteDimensional_riemannRochSpace hK (WeilDivisor.ofPoint P)
  let _ := W.finiteDimensional_residueField hK
  have hle : riemannRochSpace (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W) ≤
      riemannRochSpace (WeilDivisor.ofPoint P) :=
    riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg W))
  have hker : Module.finrank k (evalAt hPW).ker =
      Divisor.dim (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W) := by
    rw [ker_evalAt hPW, Divisor.dim_def]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hrank := (evalAt hPW).finrank_range_add_finrank_ker
  rw [hker, ← Divisor.dim_def, hd] at hrank
  apply LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq ?_)
  rw [← W.degree_eq_finrank]
  omega

/-- The high-degree Riemann–Roch bound, in integers, ensures surjectivity.
Stage II, Lemma 9 of `notes/heights-function-fields.md` (FF4). -/
theorem evalAt_surjective (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    {P W : Place k K} (hPW : P ≠ W)
    (hd : 2 * (genus k K : ℤ) - 1 ≤ (P.degree : ℤ) - (W.degree : ℤ)) :
    Function.Surjective (evalAt hPW) := by sorry

/-- Over finite constants one can choose an auxiliary place of arbitrarily large relative degree.
Stage II, Lemma 9 of `notes/heights-function-fields.md` (FF4). -/
theorem large_auxiliary [Finite k] (hK : IsFunctionField k K) (W : Place k K) (N : ℤ) :
    ∃ P : Place k K, P ≠ W ∧ N ≤ (P.degree : ℤ) - (W.degree : ℤ) := by sorry

end MilnorAlgDep.Heights.FunctionField
