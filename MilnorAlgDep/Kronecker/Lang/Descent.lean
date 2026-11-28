module

public import MilnorAlgDep.Kronecker.Lang.FiniteIntersection
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Lang's theorem: descent to rational coefficients

Part of the formal proof of Lang's theorem on torsion points of curves in `𝔾_m²`
(`Lang/Main.lean`); see `MilnorAlgDep/Kronecker/Lang/README.md` (step 6 of the outline,
modified).

Let `P ∈ Ω[X, Y]` be irreducible with infinitely many torsion zeros.

* `exists_associated_isAlgebraic`: `P` is associated to a polynomial with coefficients
  algebraic over `ℚ`. Let `K ⊆ Ω` be the algebraic closure of `ℚ` in `Ω` and `λ : Ω → K` a
  `K`-linear map with `λ 1 = 1`. Normalize `P` so that one coefficient is `1` and apply `λ` to
  all coefficients. The torsion zeros have coordinates in `K`, so the new polynomial `P'` still
  vanishes at them; hence `P ∣ P'` (`dvd_of_infinite`), and `deg P' ≤ deg P` and the normalized
  coefficient give `P' = P`.
* `exists_rat_multiple`: there is a non-zero `Q ∈ ℚ[X, Y]` with `P ∣ Q`. Such a `P` is integral
  over `ℚ[X, Y]` (`MvPolynomial.isIntegral_iff_isIntegral_coeff`), and the ideal `(P)` meets
  `ℚ[X, Y]` non-trivially (`Ideal.under_ne_bot_of_integral_mem`).
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

section CoeffMap

variable {Ω : Type*} [Field Ω] {K : Type*} [Field K] [Algebra K Ω]

/-- Apply a `K`-linear map `l : Ω → K` to every coefficient of a polynomial over `Ω`. -/
noncomputable def coeffMap (l : Ω →ₗ[K] K) (P : MvPolynomial (Fin 2) Ω) :
    MvPolynomial (Fin 2) Ω :=
  ∑ m ∈ P.support, monomial m (algebraMap K Ω (l (P.coeff m)))

theorem coeff_coeffMap (l : Ω →ₗ[K] K) (P : MvPolynomial (Fin 2) Ω) (m : Fin 2 →₀ ℕ) :
    (coeffMap l P).coeff m = algebraMap K Ω (l (P.coeff m)) := by
  classical
  simp only [coeffMap, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero, map_zero]

theorem support_coeffMap_subset (l : Ω →ₗ[K] K) (P : MvPolynomial (Fin 2) Ω) :
    (coeffMap l P).support ⊆ P.support := by
  intro m hm
  rw [mem_support_iff] at hm ⊢
  intro h
  rw [coeff_coeffMap, h, map_zero, map_zero] at hm
  exact hm rfl

/-- Applying `l` to the coefficients commutes with evaluation at points with coordinates in
`K`, by `K`-linearity of `l`. -/
theorem eval_coeffMap (l : Ω →ₗ[K] K) (P : MvPolynomial (Fin 2) Ω) (s : Fin 2 → K) :
    eval (fun i ↦ algebraMap K Ω (s i)) (coeffMap l P) =
      algebraMap K Ω (l (eval (fun i ↦ algebraMap K Ω (s i)) P)) := by
  simp only [coeffMap, map_sum, eval_monomial, eval_eq (fun i ↦ algebraMap K Ω (s i)) P]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set x : K := ∏ i ∈ m.support, s i ^ m i
  have hx : ∏ i ∈ m.support, algebraMap K Ω (s i) ^ m i = algebraMap K Ω x := by
    simp [x, map_prod]
  have hsmul : P.coeff m * algebraMap K Ω x = x • P.coeff m := by
    rw [Algebra.smul_def, mul_comm]
  rw [Finsupp.prod, hx, hsmul, map_smul, smul_eq_mul, map_mul, mul_comm]

end CoeffMap

variable {Ω : Type*} [Field Ω]

/-- If `P ∣ P'`, every exponent of `P'` is one of `P`, and `P'` and `P` have the same non-zero
coefficient at some exponent, then `P' = P`. -/
theorem eq_of_dvd_of_support_subset {P P' : MvPolynomial (Fin 2) Ω} (hdvd : P ∣ P')
    (hsupp : P'.support ⊆ P.support) {m₀ : Fin 2 →₀ ℕ} (hm₀ : P.coeff m₀ ≠ 0)
    (heq : P'.coeff m₀ = P.coeff m₀) : P' = P := by
  have hP0 : P ≠ 0 := fun h ↦ hm₀ (by simp [h])
  have hP'0 : P' ≠ 0 := fun h ↦ hm₀ (by simp [← heq, h])
  obtain ⟨S, hS⟩ := hdvd
  have hS0 : S ≠ 0 := by
    rintro rfl
    exact hP'0 (by rw [hS, mul_zero])
  have hdeg : P'.totalDegree ≤ P.totalDegree := totalDegree_le_of_support_subset hsupp
  have hSdeg : S.totalDegree = 0 := by
    rw [hS, totalDegree_mul_of_isDomain hP0 hS0] at hdeg
    omega
  obtain ⟨c, rfl⟩ : ∃ c, S = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp hSdeg⟩
  have hc : c = 1 := by
    rw [hS, mul_comm, coeff_C_mul] at heq
    exact (mul_eq_right₀ hm₀).mp heq
  rw [hS, hc, C_1, mul_one]

variable [CharZero Ω]

/-- An irreducible bivariate polynomial with infinitely many torsion zeros is associated to one
with algebraic coefficients. -/
theorem exists_associated_isAlgebraic {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    (hT : (torsionZeros P).Infinite) :
    ∃ P₁ : MvPolynomial (Fin 2) Ω, Associated P P₁ ∧ ∀ m, IsAlgebraic ℚ (P₁.coeff m) := by
  let K := algebraicClosure ℚ Ω
  -- A `K`-linear retraction `l : Ω → K` of the inclusion.
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K Ω)
    (LinearMap.ker_eq_bot.mpr (algebraMap K Ω).injective)
  have hl1 : l 1 = 1 := by simpa using LinearMap.congr_fun hl 1
  -- Normalize `P` so that the coefficient of `m₀` is `1`.
  obtain ⟨m₀, h₀⟩ : P.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (support_eq_empty.not.mpr hP.ne_zero)
  have hc : P.coeff m₀ ≠ 0 := mem_support_iff.mp h₀
  set P₁ := C (P.coeff m₀)⁻¹ * P with hP₁def
  have hP₁ : Associated P P₁ := by
    refine (associated_unit_mul_left P (C (P.coeff m₀)⁻¹) ?_).symm
    exact (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).map C
  have hc1 : P₁.coeff m₀ = 1 := by
    rw [hP₁def, coeff_C_mul, inv_mul_cancel₀ hc]
  -- `coeffMap l P₁` vanishes at the torsion zeros of `P`, whose coordinates lie in `K`.
  have hzero : ∀ t ∈ torsionZeros P, ev t (coeffMap l P₁) = 0 := by
    intro t ht
    have hK : ∀ i, (t i : Ω) ∈ K := by
      intro i
      obtain ⟨n, hn, htn⟩ := (ht.1.apply i).exists_pow_eq_one
      have : ((t i : Ω)) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, htn, Units.val_one]
      exact (mem_algebraicClosure_iff' (F := ℚ)).mpr
        ⟨Polynomial.X ^ n - 1, Polynomial.monic_X_pow_sub_C 1 hn.ne', by simp [this]⟩
    have hP₁t : ev t P₁ = 0 := ev_mul_eq_zero_of_dvd (dvd_mul_left P _) ht.2
    have := eval_coeffMap l P₁ fun i ↦ ⟨t i, hK i⟩
    rw [ev] at hP₁t ⊢
    simp only [IntermediateField.algebraMap_apply] at this
    rw [this, hP₁t, map_zero]
    rfl
  -- Hence `P₁ ∣ coeffMap l P₁`, and comparing supports and the coefficient at `m₀` they agree.
  have hdvd : P₁ ∣ coeffMap l P₁ :=
    hP₁.symm.dvd.trans (dvd_of_infinite hP hT (fun t ht ↦ ht.2) hzero)
  have heq : coeffMap l P₁ = P₁ := eq_of_dvd_of_support_subset hdvd
    (support_coeffMap_subset l P₁) (by rw [hc1]; exact one_ne_zero)
    (by rw [coeff_coeffMap, hc1, hl1, map_one])
  refine ⟨P₁, hP₁, fun m ↦ ?_⟩
  rw [← heq, coeff_coeffMap]
  exact mem_algebraicClosure_iff.mp (l (P₁.coeff m)).property

/-- Step 6 of the outline in `Lang/README.md` (descent): an irreducible bivariate polynomial with
infinitely many torsion zeros divides a non-zero polynomial with rational coefficients. -/
theorem exists_rat_multiple {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    (hT : (torsionZeros P).Infinite) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ P ∣ Q.map (algebraMap ℚ Ω) := by
  obtain ⟨P₁, hPP₁, halg⟩ := exists_associated_isAlgebraic hP hT
  let _ := MvPolynomial.algebraMvPolynomial (σ := Fin 2) (R := ℚ) (S := Ω)
  have hint : IsIntegral (MvPolynomial (Fin 2) ℚ) P₁ :=
    MvPolynomial.isIntegral_iff_isIntegral_coeff.mpr fun m ↦ (halg m).isIntegral
  have hP₁0 : P₁ ≠ 0 := hPP₁.ne_zero_iff.mp hP.ne_zero
  have hne := Ideal.under_ne_bot_of_integral_mem (I := Ideal.span {P₁}) hP₁0
    (Ideal.mem_span_singleton_self P₁) hint
  obtain ⟨Q, hQ, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  rw [Ideal.under, Ideal.mem_comap, Ideal.mem_span_singleton] at hQ
  exact ⟨Q, hQ0, hPP₁.dvd.trans hQ⟩

end MilnorAlgDep.Lang
