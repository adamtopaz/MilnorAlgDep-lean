module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Arithmetic of the Gaussian field

The identification of the integers of the fourth cyclotomic field with Gaussian integers,
and the division bound used in the Gaussian case of Lemma 14 of `notes/heights.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open scoped NumberField nonZeroDivisors

/-- The Gaussian number field `ℚ(i)`, realized as the fourth cyclotomic field for the exchange
example in Lemma 14 of `notes/heights.md`. -/
abbrev Gaussian := CyclotomicField 4 ℚ

namespace GaussianArithmetic

/-- The fourth cyclotomic field carries its defining cyclotomic extension structure. -/
local instance : IsCyclotomicExtension {4} ℚ Gaussian := by
  let : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 4 ℚ

/-- A fixed primitive fourth root of unity in the Gaussian field. -/
noncomputable def root : Gaussian := IsCyclotomicExtension.zeta 4 ℚ Gaussian

/-- The chosen Gaussian root has order four. -/
theorem root_primitive : IsPrimitiveRoot root 4 :=
  IsCyclotomicExtension.zeta_spec 4 ℚ Gaussian

/-- The chosen Gaussian root squares to minus one. -/
theorem root_mul_self : root * root = -1 := by
  have h := root_primitive.pow_eq_one
  have h' : (root * root - 1) * (root * root + 1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h' with h' | h'
  · have ha : root ^ 2 = 1 := by simpa [pow_two] using sub_eq_zero.mp h'
    have hd := root_primitive.dvd_of_pow_eq_one 2 ha
    norm_num at hd
  · exact eq_neg_of_add_eq_zero_left h'

/-- The Gaussian root, regarded as an algebraic integer. -/
noncomputable def rootInt : 𝓞 Gaussian := root_primitive.toInteger

/-- The integral representative of the chosen Gaussian root squares to minus one. -/
private theorem rootInt_mul_self : rootInt * rootInt = -1 := by
  apply RingOfIntegers.coe_injective
  change root * root = -1
  exact root_mul_self

/-- The Gaussian integer map sending the imaginary generator to the chosen integral root. -/
noncomputable def toIntegers : GaussianInt →+* 𝓞 Gaussian :=
  Zsqrtd.lift ⟨rootInt, by simpa using rootInt_mul_self⟩

/-- The map to the ring of integers sends the Gaussian imaginary generator to the chosen root. -/
private theorem toIntegers_sqrtd : toIntegers Zsqrtd.sqrtd = rootInt := by
  simp [toIntegers]

/-- The identification of Gaussian integers with the integers of the fourth cyclotomic field. -/
noncomputable def integersEquiv : GaussianInt ≃+* 𝓞 Gaussian := by
  let f := RingHom.toIntAlgHom toIntegers
  refine RingEquiv.ofBijective toIntegers ⟨?_, ?_⟩
  · apply Zsqrtd.lift_injective
    intro n hn
    nlinarith [sq_nonneg n]
  · change Function.Surjective f
    rw [← AlgHom.range_eq_top]
    refine top_unique ?_
    rw [← IsCyclotomicExtension.Rat.adjoin_singleton_eq_top root_primitive]
    exact Algebra.adjoin_le (by
      rw [Set.singleton_subset_iff]
      exact ⟨Zsqrtd.sqrtd, toIntegers_sqrtd⟩)

/-- The embedding of Gaussian integers into the Gaussian field. -/
noncomputable def embed : GaussianInt →+* Gaussian :=
  (algebraMap (𝓞 Gaussian) Gaussian).comp integersEquiv.toRingHom

/-- The Gaussian integer embedding is injective. -/
theorem embed_injective : Function.Injective embed :=
  RingOfIntegers.coe_injective.comp integersEquiv.injective

/-- The field embedding in real and imaginary coordinates. -/
theorem embed_apply (a : GaussianInt) : embed a = (a.re : Gaussian) + a.im * root := by
  change (algebraMap (𝓞 Gaussian) Gaussian) (toIntegers a) = _
  simp [toIntegers, show algebraMap (𝓞 Gaussian) Gaussian rootInt = root from rfl]

/-- Regard a nonzero Gaussian integer as a unit of the Gaussian field. -/
noncomputable def unit (a : GaussianInt) (ha : a ≠ 0) : Gaussianˣ :=
  Units.mk0 (embed a) ((map_ne_zero_iff embed embed_injective).mpr ha)

/-- The field value of a nonzero Gaussian integer. -/
@[simp]
theorem coe_unit (a : GaussianInt) (ha : a ≠ 0) : (unit a ha : Gaussian) = embed a :=
  rfl

/-- Every Gaussian field unit is a ratio of two nonzero Gaussian integers. -/
theorem exists_int_ratio (x : Gaussianˣ) :
    ∃ (a b : GaussianInt) (ha : a ≠ 0) (hb : b ≠ 0), x = unit a ha / unit b hb := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (𝓞 Gaussian) (x : Gaussian)
  obtain ⟨c, rfl⟩ := integersEquiv.surjective a
  obtain ⟨d, rfl⟩ := integersEquiv.surjective b
  have hc : c ≠ 0 := by
    intro hc
    simp [hc] at h
    exact x.ne_zero h.symm
  have hd : d ≠ 0 := by
    intro hd
    exact (mem_nonZeroDivisors_iff_ne_zero.mp hb) (by simp [hd])
  exact ⟨c, d, hc, hd, Units.ext h.symm⟩

/-- Nearest-integer Gaussian division gives a remainder of norm at most half the divisor's norm. -/
theorem twice_norm_mod_le (a : GaussianInt) {b : GaussianInt} (hb : b ≠ 0) :
    2 * (a % b).norm ≤ b.norm := by
  have hb' : (b : ℂ) ≠ 0 := by simpa using hb
  have h : Complex.normSq ((a / b : ℂ) - ((a / b : GaussianInt) : ℂ)) ≤ 1 / 2 := by
    calc
      _ ≤ Complex.normSq (1 / 2 + 1 / 2 * Complex.I) := by
        apply GaussianInt.normSq_le_normSq_of_re_le_of_im_le
        · rw [Complex.sub_re, GaussianInt.toComplex_re_div]
          simpa [Complex.add_re, Complex.mul_re, Complex.div_re] using
            abs_sub_round (a / b : ℂ).re
        · rw [Complex.sub_im, GaussianInt.toComplex_im_div]
          simpa [Complex.add_im, Complex.mul_im, Complex.div_re, Complex.div_im] using
            abs_sub_round (a / b : ℂ).im
      _ = _ := by norm_num [Complex.normSq_add, Complex.normSq_mul]
  have hnorm : ((a % b).norm : ℝ) =
      (b.norm : ℝ) * Complex.normSq ((a / b : ℂ) - ((a / b : GaussianInt) : ℂ)) := by
    rw [GaussianInt.intCast_real_norm, GaussianInt.mod_def, GaussianInt.toComplex_sub,
      GaussianInt.toComplex_mul, GaussianInt.intCast_real_norm, ← Complex.normSq_mul, mul_sub,
      mul_div_cancel₀ _ hb']
  exact_mod_cast (show 2 * ((a % b).norm : ℝ) ≤ (b.norm : ℝ) by
    have hbpos : 0 ≤ (b.norm : ℝ) := by exact_mod_cast GaussianInt.norm_nonneg b
    linarith [mul_le_mul_of_nonneg_left h hbpos, hnorm])

/-- The Gaussian norm is the sum of squares of the two coordinates. -/
theorem norm_eq (a : GaussianInt) : a.norm = a.re ^ 2 + a.im ^ 2 := by
  simp [Zsqrtd.norm_def, pow_two]

/-- Norm at most two bounds both integer coordinates between minus one and one. -/
theorem coords_small {a : GaussianInt} (h : a.norm ≤ 2) :
    -1 ≤ a.re ∧ a.re ≤ 1 ∧ -1 ≤ a.im ∧ a.im ≤ 1 := by
  rw [norm_eq] at h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> by_contra! he
  · have h' : a.re ≤ -2 := by omega
    nlinarith [sq_nonneg a.im, mul_nonneg (show 0 ≤ -a.re - 2 by omega)
      (show 0 ≤ -a.re + 2 by omega)]
  · have h' : 2 ≤ a.re := by omega
    nlinarith [sq_nonneg a.im, mul_nonneg (show 0 ≤ a.re - 2 by omega)
      (show 0 ≤ a.re + 2 by omega)]
  · have h' : a.im ≤ -2 := by omega
    nlinarith [sq_nonneg a.re, mul_nonneg (show 0 ≤ -a.im - 2 by omega)
      (show 0 ≤ -a.im + 2 by omega)]
  · have h' : 2 ≤ a.im := by omega
    nlinarith [sq_nonneg a.re, mul_nonneg (show 0 ≤ a.im - 2 by omega)
      (show 0 ≤ a.im + 2 by omega)]

/-- The image of a Gaussian integer of norm one is a fourth root of unity. -/
theorem pow_four_of_norm_one {a : GaussianInt} (ha : a.norm = 1) : embed a ^ 4 = 1 := by
  have h : a.re ^ 2 + a.im ^ 2 = 1 := (norm_eq a).symm.trans ha
  obtain ⟨hr₁, hr₂, hi₁, hi₂⟩ := coords_small (show a.norm ≤ 2 by omega)
  rw [embed_apply]
  interval_cases hr : a.re <;> interval_cases hi : a.im <;>
    norm_num [hr, hi] at h <;> norm_num [hr, hi, pow_succ, root_mul_self]

end GaussianArithmetic

end MilnorAlgDep.Heights
