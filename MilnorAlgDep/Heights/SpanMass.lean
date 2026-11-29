module

public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Topology.Instances.Rat
public import MilnorAlgDep.Heights.Space

/-!
# Extending the mass identity from a spanning subgroup

Blueprint Lemma 13.3 and Stage I, Lemma 4 of `notes/heights-function-fields.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

/-- The mass of a finite linear combination is continuous in its real coefficients. -/
private theorem continuous_mass_sum {I ι : Type*} [Fintype ι] (z : ι → X I) :
    Continuous (fun r : ι → ℝ ↦ mass (∑ i, r i • z i)) := by
  classical
  -- This support bound works for every tuple of coefficients.
  let s := Finset.univ.biUnion fun i ↦ (z i).val.support
  have heval (r : ι → ℝ) (j : I) :
      (∑ i, r i • z i).val j = ∑ i, r i * (z i).val j := by
    simp [smul_eq_mul]
  have hsupport (r : ι → ℝ) : (∑ i, r i • z i).val.support ⊆ s := by
    intro j hj
    by_contra hnot
    apply Finsupp.mem_support_iff.mp hj
    rw [heval]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hji : j ∉ (z i).val.support :=
      fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    rw [Finsupp.notMem_support_iff.mp hji, mul_zero]
  have hmass (r : ι → ℝ) :
      mass (∑ i, r i • z i) = (∑ j ∈ s, |∑ i, r i * (z i).val j|) / 2 := by
    simp only [mass, Finsupp.sum_of_support_subset _ (hsupport r) _ (fun _ _ ↦ abs_zero), heval]
  simp_rw [hmass]
  exact (continuous_finsetSum s fun j _ ↦
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const).abs).div_const 2

/-- A linear equivalence scaling mass on an additive homomorphism's range scales mass on
every finite real linear combination of its values. -/
private theorem mass_sum {I T A : Type*} [AddCommGroup A] (f : A →+ X I)
    (E : X I ≃ₗ[ℝ] X T) {c : ℝ} (hc : ∀ x, mass (E (f x)) = c * mass (f x))
    {ι : Type*} [Fintype ι] (x : ι → A) (r : ι → ℝ) :
    mass (E (∑ i, r i • f (x i))) = c * mass (∑ i, r i • f (x i)) := by
  have hleft : Continuous (fun r : ι → ℝ ↦ mass (E (∑ i, r i • f (x i)))) := by
    simpa only [map_sum, map_smul] using continuous_mass_sum (fun i ↦ E (f (x i)))
  have hright : Continuous (fun r : ι → ℝ ↦ c * mass (∑ i, r i • f (x i))) :=
    continuous_const.mul (continuous_mass_sum _)
  have hdense : DenseRange (fun q : ι → ℚ ↦ fun i ↦ (q i : ℝ)) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  refine isClosed_property hdense (isClosed_eq hleft hright) (fun q ↦ ?_) r
  -- A positive common denominator turns the combination into one group element.
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) q
  choose n hn using hd
  have hcoeff (i : ι) : (d.val : ℝ) * (q i : ℝ) = (n i : ℝ) := by
    have hi : (d.val : ℚ) * q i = (n i : ℚ) := by
      simpa [Algebra.smul_def] using (hn i).symm
    exact_mod_cast hi
  have hdpos : (0 : ℝ) < d.val := Int.cast_pos.mpr d.property
  let z := ∑ i, (q i : ℝ) • f (x i)
  have hz : (d.val : ℝ) • z = f (∑ i, n i • x i) := by
    simp only [z, Finset.smul_sum, smul_smul, hcoeff, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  have hm := hc (∑ i, n i • x i)
  rw [← hz, map_smul, mass_smul, mass_smul, abs_of_pos hdpos] at hm
  change mass (E z) = c * mass z
  exact mul_left_cancel₀ hdpos.ne' (by simpa only [mul_left_comm c (d.val : ℝ)] using hm)

/-- A linear equivalence scaling mass on a spanning additive subgroup scales it everywhere.
Stage I, Lemma 4 of `notes/heights-function-fields.md` (FF2) and Blueprint Lemma 13.3. -/
theorem mass_on_span {I T A : Type*} [AddCommGroup A] (f : A →+ X I)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (E : X I ≃ₗ[ℝ] X T) {c : ℝ}
    (hc : ∀ x, mass (E (f x)) = c * mass (f x)) : ∀ z, mass (E z) = c * mass z := by
  intro z
  have hz : z ∈ Submodule.span ℝ (Set.range f) := hf.symm ▸ Submodule.mem_top
  obtain ⟨r, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  simp only [Finsupp.sum]
  rw [← Finset.sum_coe_sort]
  exact mass_sum f E hc (fun i : r.support ↦ i.val) (fun i ↦ r i.val)

end MilnorAlgDep.Heights
