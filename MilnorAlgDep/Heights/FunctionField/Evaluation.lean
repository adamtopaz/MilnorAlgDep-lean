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

/-- A section of the divisor `[P]` is regular at every place `W ≠ P`
(Stage II, Lemma 9 of `notes/heights-function-fields.md`). -/
theorem section_mem_integers {P W : Place k K} (hPW : P ≠ W)
    (z : riemannRochSpace (WeilDivisor.ofPoint P)) : (z : K) ∈ W.integers := by
  rw [W.mem_integers_iff]
  simpa only [WeilDivisor.coeff_ofPoint_of_ne hPW.symm, WithZero.exp_zero] using
    mem_riemannRochSpace_iff.mp z.property W

/-- Residue evaluation at `W ≠ P` on functions regular away from `P` with at most a simple
pole at `P`.
Stage II, Lemma 9 of `notes/heights-function-fields.md`. -/
def evalAt {P W : Place k K} (hPW : P ≠ W) :
    riemannRochSpace (WeilDivisor.ofPoint P) →ₗ[k] W.ResidueField :=
  (W.filtrationResidue (a := 0) (s := 1) (by rw [W.ord_one, neg_zero])).comp
    (Submodule.inclusion fun z hz ↦ W.mem_filtration_zero_iff.mpr
      (section_mem_integers hPW ⟨z, hz⟩))

/-- At `W ≠ P`, evaluation of a section of `[P]` agrees with its residue value
`Kronecker.RationalCurve.value` at `W`.
Stage II, Lemma 9 of `notes/heights-function-fields.md`. -/
theorem evalAt_apply {P W : Place k K} (hPW : P ≠ W)
    (z : riemannRochSpace (WeilDivisor.ofPoint P)) :
    evalAt hPW z = Kronecker.RationalCurve.value W (z : K) := by
  rw [evalAt, LinearMap.comp_apply, Place.filtrationResidue_apply,
    Kronecker.RationalCurve.value_of_mem W (section_mem_integers hPW z)]
  congr 1
  exact Subtype.ext (one_mul (z : K))

/-- For `W ≠ P`, the kernel of evaluation at `W` consists of sections of `[P]` that also
vanish at `W`, expressed as the pullback of the space of sections of `[P] − [W]`.
Stage II, Lemma 9 of `notes/heights-function-fields.md`. -/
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

/-- For distinct places `P` and `W` of a one-variable function field, evaluation at `W` is onto
when the dimension drop from the sections of `[P]` to those of `[P] − [W]` equals the residue
degree of `W`.
Stage II, Lemma 9 of `notes/heights-function-fields.md`. -/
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

/-- For distinct places `P` and `W` of a one-variable function field over its exact constants,
residue evaluation at `W` from functions regular away from `P` with at most a simple pole at
`P` is onto when `deg P − deg W ≥ 2g − 1` in integers.
Stage II, Lemma 9 of `notes/heights-function-fields.md`. -/
theorem evalAt_surjective (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    {P W : Place k K} (hPW : P ≠ W)
    (hd : 2 * (genus k K : ℤ) - 1 ≤ (P.degree : ℤ) - (W.degree : ℤ)) :
    Function.Surjective (evalAt hPW) := by
  have hP : 2 * (genus k K : ℤ) - 1 ≤ Divisor.degree (WeilDivisor.ofPoint P) := by
    rw [Divisor.degree_ofPoint]
    omega
  have hPWdeg : 2 * (genus k K : ℤ) - 1 ≤
      Divisor.degree (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W) := by
    simpa only [Divisor.degree_sub, Divisor.degree_ofPoint] using hd
  have hdimP := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hK exK hP
  have hdimPW := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hK exK hPWdeg
  rw [Divisor.degree_ofPoint] at hdimP
  rw [Divisor.degree_sub, Divisor.degree_ofPoint, Divisor.degree_ofPoint] at hdimPW
  apply evalAt_surjective_of_dim hK hPW
  omega

/-- In a one-variable function field over a finite base, each place `W` has an auxiliary
place `P ≠ W` with `deg P − deg W` at least any prescribed integer.
Stage II, Lemma 9 of `notes/heights-function-fields.md`. -/
theorem large_auxiliary [Finite k] (hK : IsFunctionField k K) (W : Place k K) (N : ℤ) :
    ∃ P : Place k K, P ≠ W ∧ N ≤ (P.degree : ℤ) - (W.degree : ℤ) := by
  let _ := Place.infinite hK
  let B := max W.degree (N + (W.degree : ℤ)).toNat
  obtain ⟨P, hP⟩ := (Place.finite_setOf_degree_le hK B).infinite_compl.nonempty
  change ¬ P.degree ≤ B at hP
  have hW : W.degree ≤ B := le_max_left _ _
  have hN : (N + (W.degree : ℤ)).toNat ≤ B := le_max_right _ _
  exact ⟨P, fun h ↦ hP (h ▸ hW), by omega⟩

-- At genus zero, degree difference `-1` is allowed.
example (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) (hg : genus k K = 0)
    {P W : Place k K} (hPW : P ≠ W) (hd : W.degree = P.degree + 1) :
    Function.Surjective (evalAt hPW) :=
  evalAt_surjective hK exK hPW (by omega)

-- At genus zero, a gap of two or more makes the target strictly larger than the source.
example (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) (hg : genus k K = 0)
    {P W : Place k K} (hPW : P ≠ W) (hd : P.degree + 2 ≤ W.degree) :
    ¬ (2 * (genus k K : ℤ) - 1 ≤ (P.degree : ℤ) - (W.degree : ℤ)) ∧
      ¬ Function.Surjective (evalAt hPW) := by
  refine ⟨by omega, fun hs ↦ ?_⟩
  let _ := finiteDimensional_riemannRochSpace hK (WeilDivisor.ofPoint P)
  have hP : 2 * (genus k K : ℤ) - 1 ≤ Divisor.degree (WeilDivisor.ofPoint P) := by
    rw [Divisor.degree_ofPoint]
    omega
  have hdimP := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hK exK hP
  rw [Divisor.degree_ofPoint] at hdimP
  have hle := LinearMap.finrank_le_finrank_of_surjective hs
  rw [← W.degree_eq_finrank, ← Divisor.dim_def] at hle
  omega

end MilnorAlgDep.Heights.FunctionField
