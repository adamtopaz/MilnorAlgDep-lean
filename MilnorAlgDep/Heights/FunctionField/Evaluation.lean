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
      (riemannRochSpace (WeilDivisor.ofPoint P)).subtype := by sorry

/-- Evaluation is onto when the dimension drop equals the residue degree.
Stage II, Lemma 9 of `notes/heights-function-fields.md` (FF4). -/
theorem evalAt_surjective_of_dim (hK : IsFunctionField k K) {P W : Place k K} (hPW : P ≠ W)
    (hd : Divisor.dim (WeilDivisor.ofPoint P) =
      Divisor.dim (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W) + W.degree) :
    Function.Surjective (evalAt hPW) := by sorry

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
