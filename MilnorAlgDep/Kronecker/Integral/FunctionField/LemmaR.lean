module

public import MilnorAlgDep.Kronecker.Integral.FunctionField.CurveData
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.Module.Submodule.Union

/-!
# Function fields of one variable: Lemma R (C5), hence (C4)

Kronecker programme, integral theorem for function fields of curves (issue #35), following the
written proof `R5` ("Integral Milnor K-rings of function fields of curves over fields algebraic
over ℚ"), §4.2 "Lemma R" and §9, item E20: for distinct places `Q₁ ≠ Q₂` of an algebraic
function field of one variable `F / k` of characteristic `0`, with `k` algebraically closed in
`F`, there is a function whose only pole is `Q₁`, whose zeros are all simple, and which vanishes
at `Q₂`. This is (C5) for `functionFieldCurveData`, and (C4) follows.

## Proof

A valuation-level version of the proof of R5 (no pull-back divisors), with Riemann–Roch from
Tau Ceti (`TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus`: there is `c` with
`ℓ(D) = deg D + 1 - g` whenever `deg D ≥ c`; Stichtenoth Theorem 1.4.17).

1. (`exists_forall_dim_sub_ofPoint_lt`) If `deg D ≥ c⁺ + g + 1`, then `L(D - R) ⊊ L(D)` for
   every place `R`: if `deg (D - R) ≥ c` this is `ℓ(D - R) = ℓ(D) - deg R`; otherwise either
   `L(D - R) = 0`, or `ℓ(D - R) ≤ deg (D - R) + 1 < c + 1 ≤ ℓ(D)`
   (`TauCeti.Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot`, and `k` is
   algebraically closed in `F`).

   This repairs a step of R5's proof, which claims `ℓ(D - R) ≤ g` when `deg (D - R) < 2g - 1`;
   Riemann–Roch and `ℓ(E) ≤ deg E + 1` only give `ℓ(D - R) ≤ 2g - 1` there (`ℓ(D - R) ≤ g` would
   need Clifford's inequality), but the conclusion `L(D - R) ⊊ L(D)` holds by the argument above.
2. (`exists_mem_riemannRochSpace_forall_notMem`) `k` is infinite, so a finite-dimensional space
   `L(D)` is not the union of finitely many proper subspaces `L(D - R)`.
3. (`exists_pair`) With `D = n Q₁ - Q₂`, `n ≫ 0`: choose `f₁ ∈ L(D)` outside `L(D - Q₁)` and
   `L(D - Q₂)` (so `ord_{Q₁} f₁ = -n`, `ord_{Q₂} f₁ = 1`, `ord_R f₁ ≥ 0` elsewhere), and
   `f₂ ∈ L(D)` outside `L(D - R)` for `R = Q₁, Q₂` and the finitely many zeros `R` of `f₁`; so
   `f₂` has the same orders as `f₁` at `Q₁`, `Q₂`, and is a unit at the other zeros of `f₁`.
   By the product formula `f₁` has a zero other than `Q₂` (`deg D > 0`).
4. (`exists_ord_c5_of_pair`) `φ = f₁ / f₂` is not constant (it vanishes at a zero of `f₁` other
   than `Q₂`). Choose `e ∈ k`, `e ≠ 0`, such that `φ - e` vanishes to order `≥ 2` at no place
   ((C3), `finite_setOf_exists_valuation_sub_lt`) and does not vanish at `Q₁` or `Q₂` (`φ` is
   congruent to at most one constant at each place). Then `f = f₂ (φ - e) = f₁ - e f₂` works.

## Main statements

* `MilnorAlgDep.Kronecker.FunctionFieldCurve.exists_ord_c5`: Lemma R, with `Place.ord`.
* `MilnorAlgDep.Kronecker.functionFieldCurveData_c5`,
  `MilnorAlgDep.Kronecker.functionFieldCurveData_c4`: (C5) and (C4) for `functionFieldCurveData`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep

namespace Kronecker

namespace FunctionFieldCurve

open TauCeti WithZero AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-! ### Orders of `φ - e` -/

/-- If `φ` vanishes at `Q` and `e ≠ 0`, then `φ - e` is a unit at `Q`. -/
theorem ord_sub_algebraMap_eq_zero_of_ord_pos (Q : Place k F) {φ : F} {e : k} (he : e ≠ 0)
    (h : 0 < Q.ord φ) : Q.ord (φ - algebraMap k F e) = 0 := by
  have hφ : φ ≠ 0 := by rintro rfl; rw [Q.ord_zero] at h; exact lt_irrefl 0 h
  have he' : -algebraMap k F e ≠ 0 := neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr he)
  rw [sub_eq_add_neg,
    Q.ord_add_eq_min_of_ord_ne hφ he' (by rw [Q.ord_neg, Q.ord_algebraMap]; omega), Q.ord_neg,
    Q.ord_algebraMap]
  omega

/-- If `φ` has a pole at `Q`, then `φ - e` has the same order at `Q`. -/
theorem ord_sub_algebraMap_eq_of_ord_neg (Q : Place k F) {φ : F} (e : k) (h : Q.ord φ < 0) :
    Q.ord (φ - algebraMap k F e) = Q.ord φ := by
  rcases eq_or_ne e 0 with rfl | he
  · rw [map_zero, sub_zero]
  have hφ : φ ≠ 0 := by rintro rfl; rw [Q.ord_zero] at h; exact lt_irrefl 0 h
  have he' : -algebraMap k F e ≠ 0 := neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr he)
  rw [sub_eq_add_neg,
    Q.ord_add_eq_min_of_ord_ne hφ he' (by rw [Q.ord_neg, Q.ord_algebraMap]; omega), Q.ord_neg,
    Q.ord_algebraMap]
  omega

/-- If `φ` has no pole at `Q`, neither has `φ - e`. -/
theorem ord_sub_algebraMap_nonneg (Q : Place k F) {φ : F} (e : k) (h : 0 ≤ Q.ord φ) :
    0 ≤ Q.ord (φ - algebraMap k F e) := by
  rw [← Place.mem_integers_iff_ord_nonneg] at h ⊢
  exact sub_mem h (Q.algebraMap_mem_integers e)

variable (hF : IsFunctionField k F)
include hF

/-! ### Riemann–Roch spaces -/

/-- Step 1 of Lemma R: once `deg D` is large, `L(D - R) ⊊ L(D)` for every place `R`, in the form
`ℓ(D - R) < ℓ(D)`. -/
theorem exists_forall_dim_sub_ofPoint_lt (hex : IsIntegrallyClosedIn k F) :
    ∃ N : ℤ, ∀ D : Divisor k F, N ≤ Divisor.degree D → ∀ R : Place k F,
      Divisor.dim (D - WeilDivisor.ofPoint R) < Divisor.dim D := by
  obtain ⟨c, hc⟩ := exists_forall_dim_eq_degree_add_one_sub_genus hF hex
  refine ⟨(c.toNat : ℤ) + genus k F + 1, fun D hD R ↦ ?_⟩
  have hdimD := hc D (by omega)
  have hR : (1 : ℤ) ≤ R.degree := by exact_mod_cast R.one_le_degree_of_isFunctionField hF
  have hdeg : Divisor.degree (D - WeilDivisor.ofPoint R) = Divisor.degree D - R.degree := by
    rw [Divisor.degree_sub, Divisor.degree_ofPoint]
  by_cases hc' : c ≤ Divisor.degree (D - WeilDivisor.ofPoint R)
  · have := hc _ hc'
    omega
  · by_cases hbot : riemannRochSpace (D - WeilDivisor.ofPoint R) = ⊥
    · rw [(Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF _).mpr hbot]
      omega
    · have := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hbot
      rw [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at this
      omega

/-- Step 2 of Lemma R: over an infinite field, if `L(D - R) ⊊ L(D)` for all `R` in a finite set
`T`, some element of `L(D)` lies in none of the `L(D - R)`, `R ∈ T`. -/
theorem exists_mem_riemannRochSpace_forall_notMem [Infinite k] (D : Divisor k F)
    (T : Finset (Place k F))
    (hT : ∀ R ∈ T, Divisor.dim (D - WeilDivisor.ofPoint R) < Divisor.dim D) :
    ∃ f ∈ riemannRochSpace D, ∀ R ∈ T, f ∉ riemannRochSpace (D - WeilDivisor.ofPoint R) := by
  let p : T → Submodule k (riemannRochSpace D) := fun R ↦
    (riemannRochSpace (D - WeilDivisor.ofPoint (R : Place k F))).comap (riemannRochSpace D).subtype
  have hp (R : T) : p R ≠ ⊤ := by
    intro htop
    have hle : riemannRochSpace D ≤ riemannRochSpace (D - WeilDivisor.ofPoint (R : Place k F)) :=
        fun f hf ↦ by
      have : (⟨f, hf⟩ : riemannRochSpace D) ∈ p R := htop ▸ Submodule.mem_top
      exact this
    have := finiteDimensional_riemannRochSpace hF (D - WeilDivisor.ofPoint (R : Place k F))
    have h1 := Submodule.finrank_mono hle
    have h2 := hT R R.property
    rw [Divisor.dim_def, Divisor.dim_def] at h2
    omega
  obtain ⟨f, hf⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  exact ⟨f, f.property, fun R hR h ↦ hf ⟨R, hR⟩ h⟩

/-- Step 3 of Lemma R: two functions `f₁`, `f₂` with poles only at `Q₁`, of the same order, both
with a simple zero at `Q₂`, such that `f₂` is a unit at every zero of `f₁` other than `Q₂`, and
`f₁` has such a zero. -/
theorem exists_pair (hex : IsIntegrallyClosedIn k F) [Infinite k] {Q₁ Q₂ : Place k F}
    (hne : Q₁ ≠ Q₂) :
    ∃ f₁ f₂ : F, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ Q₁.ord f₁ = Q₁.ord f₂ ∧ Q₁.ord f₂ < 0 ∧
      Q₂.ord f₁ = 1 ∧ Q₂.ord f₂ = 1 ∧
      (∀ R, R ≠ Q₁ → R ≠ Q₂ → 0 ≤ R.ord f₁) ∧ (∀ R, R ≠ Q₁ → R ≠ Q₂ → 0 ≤ R.ord f₂) ∧
      (∀ R, R ≠ Q₁ → R ≠ Q₂ → R.ord f₁ ≠ 0 → R.ord f₂ = 0) ∧
      ∃ R₀, R₀ ≠ Q₁ ∧ R₀ ≠ Q₂ ∧ R₀.ord f₁ ≠ 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_dim_sub_ofPoint_lt hF hex
  set n : ℕ := N.toNat + Q₂.degree + 1 with hn_def
  set D : Divisor k F := (n : ℤ) • WeilDivisor.ofPoint Q₁ - WeilDivisor.ofPoint Q₂ with hD_def
  have hQ₁deg : (1 : ℤ) ≤ Q₁.degree := by exact_mod_cast Q₁.one_le_degree_of_isFunctionField hF
  have hdegD : Divisor.degree D = n * Q₁.degree - Q₂.degree := by
    rw [hD_def, Divisor.degree_sub, Divisor.degree_zsmul, Divisor.degree_ofPoint,
      Divisor.degree_ofPoint]
  have hn : (n : ℤ) ≤ n * Q₁.degree := le_mul_of_one_le_right (by positivity) hQ₁deg
  have hDN : N ≤ Divisor.degree D := by omega
  have hdrop := hN D hDN
  have hD₁ : D.coeff Q₁ = n := by
    simp [hD_def, WeilDivisor.coeff_ofPoint_of_ne hne]
  have hD₂ : D.coeff Q₂ = -1 := by
    simp [hD_def, WeilDivisor.coeff_ofPoint_of_ne hne.symm]
  have hD₀ (R : Place k F) (h₁ : R ≠ Q₁) (h₂ : R ≠ Q₂) : D.coeff R = 0 := by
    simp [hD_def, WeilDivisor.coeff_ofPoint_of_ne h₁, WeilDivisor.coeff_ofPoint_of_ne h₂]
  have hmem {f : F} (hf : f ∈ riemannRochSpace D) (hf0 : f ≠ 0) (R : Place k F) (h₁ : R ≠ Q₁)
      (h₂ : R ≠ Q₂) : 0 ≤ R.ord f := by
    have := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf R
    rwa [hD₀ R h₁ h₂, neg_zero] at this
  have hne0 {f : F} {R : Place k F} (hR : f ∉ riemannRochSpace (D - WeilDivisor.ofPoint R)) :
      f ≠ 0 := by
    rintro rfl
    exact hR (Submodule.zero_mem _)
  obtain ⟨f₁, hf₁D, hf₁⟩ :=
    exists_mem_riemannRochSpace_forall_notMem hF D {Q₁, Q₂} fun R _ ↦ hdrop R
  have hf₁0 : f₁ ≠ 0 := hne0 (hf₁ Q₁ (by simp))
  have hf₁Q₁ : Q₁.ord f₁ = -n := by
    rw [Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf₁D (hf₁ Q₁ (by simp)), hD₁]
  have hf₁Q₂ : Q₂.ord f₁ = 1 := by
    rw [Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf₁D (hf₁ Q₂ (by simp)), hD₂, neg_neg]
  set T : Finset (Place k F) :=
    insert Q₁ (insert Q₂ (Place.finite_setOf_ord_ne_zero hF f₁).toFinset) with hT_def
  obtain ⟨f₂, hf₂D, hf₂⟩ := exists_mem_riemannRochSpace_forall_notMem hF D T fun R _ ↦ hdrop R
  have hf₂0 : f₂ ≠ 0 := hne0 (hf₂ Q₁ (by simp [hT_def]))
  have hf₂Q₁ : Q₁.ord f₂ = -n := by
    rw [Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf₂D (hf₂ Q₁ (by simp [hT_def])), hD₁]
  have hf₂Q₂ : Q₂.ord f₂ = 1 := by
    rw [Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf₂D (hf₂ Q₂ (by simp [hT_def])), hD₂,
      neg_neg]
  refine ⟨f₁, f₂, hf₁0, hf₂0, by rw [hf₁Q₁, hf₂Q₁], by rw [hf₂Q₁]; omega, hf₁Q₂, hf₂Q₂,
    hmem hf₁D hf₁0, hmem hf₂D hf₂0, fun R h₁ h₂ h0 ↦ ?_, ?_⟩
  · rw [Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf₂D (hf₂ R (by simp [hT_def, h0])),
      hD₀ R h₁ h₂, neg_zero]
  · by_contra! h
    have hprinc : Divisor.principal hF (Units.mk0 f₁ hf₁0) = -D := by
      refine WeilDivisor.ext fun R ↦ ?_
      rw [Divisor.coeff_principal, WeilDivisor.coeff_neg, Units.val_mk0]
      by_cases h₁ : R = Q₁
      · rw [h₁, hf₁Q₁, hD₁]
      by_cases h₂ : R = Q₂
      · rw [h₂, hf₁Q₂, hD₂, neg_neg]
      rw [h R h₁ h₂, hD₀ R h₁ h₂, neg_zero]
    have := Divisor.degree_principal hF (Units.mk0 f₁ hf₁0)
    rw [hprinc, Divisor.degree_neg] at this
    omega

/-- Step 4 of Lemma R: from a pair `f₁`, `f₂` as in `exists_pair`, the function
`f = f₁ - e f₂ = f₂ (f₁ / f₂ - e)`, for a suitable constant `e`, has its only pole at `Q₁`, a
simple zero at `Q₂`, and only simple zeros. -/
theorem exists_ord_c5_of_pair [CharZero k] (hex : IsIntegrallyClosedIn k F)
    {Q₁ Q₂ : Place k F} {f₁ f₂ : F} (hf₁ : f₁ ≠ 0) (hf₂ : f₂ ≠ 0)
    (h₁ : Q₁.ord f₁ = Q₁.ord f₂) (h₁neg : Q₁.ord f₂ < 0) (h₂ : Q₂.ord f₁ = 1)
    (h₂' : Q₂.ord f₂ = 1) (hnn₁ : ∀ R, R ≠ Q₁ → R ≠ Q₂ → 0 ≤ R.ord f₁)
    (hnn₂ : ∀ R, R ≠ Q₁ → R ≠ Q₂ → 0 ≤ R.ord f₂)
    (hsupp : ∀ R, R ≠ Q₁ → R ≠ Q₂ → R.ord f₁ ≠ 0 → R.ord f₂ = 0)
    (hR₀ : ∃ R₀, R₀ ≠ Q₁ ∧ R₀ ≠ Q₂ ∧ R₀.ord f₁ ≠ 0) :
    ∃ f : F, f ≠ 0 ∧ (∀ Q, Q ≠ Q₁ → Q.ord f = 0 ∨ Q.ord f = 1) ∧ Q₁.ord f < 0 ∧
      Q₂.ord f = 1 := by
  set φ := f₁ / f₂ with hφ_def
  have hordφ (Q : Place k F) : Q.ord φ = Q.ord f₁ - Q.ord f₂ := Q.ord_div hf₁ hf₂
  have hφc : φ ∉ constants k F := by
    obtain ⟨R₀, hR₀₁, hR₀₂, hR₀⟩ := hR₀
    intro hc
    obtain ⟨a, ha⟩ := mem_constants.mp hc
    have := R₀.ord_algebraMap a
    rw [ha, hordφ, hsupp R₀ hR₀₁ hR₀₂ hR₀, sub_zero] at this
    exact hR₀ this
  -- The constants to avoid.
  set B : Set k := {0} ∪ {e | ∃ Q : Place k F, Q.valuation (φ - algebraMap k F e) < exp (-1)} ∪
    {e | Q₁.valuation (φ - algebraMap k F e) < 1} ∪
    {e | Q₂.valuation (φ - algebraMap k F e) < 1} with hB_def
  have hB : B.Finite :=
    (((Set.finite_singleton 0).union (finite_setOf_exists_valuation_sub_lt hF hex hφc)).union
      (subsingleton_setOf_valuation_sub_lt_one Q₁ φ).finite).union
      (subsingleton_setOf_valuation_sub_lt_one Q₂ φ).finite
  obtain ⟨e, he⟩ := hB.infinite_compl.nonempty
  simp only [hB_def, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    not_or, not_exists, not_lt] at he
  obtain ⟨⟨⟨he0, hram⟩, hQ₁⟩, hQ₂⟩ := he
  set ψ := φ - algebraMap k F e with hψ_def
  have hψ0 : ψ ≠ 0 := sub_ne_zero.mpr fun h ↦ hφc (h ▸ algebraMap_mem_constants e)
  have hordf (Q : Place k F) : Q.ord (f₂ * ψ) = Q.ord f₂ + Q.ord ψ := Q.ord_mul hf₂ hψ0
  have hψ_zero {Q : Place k F} (hφ : Q.ord φ = 0) (hv : 1 ≤ Q.valuation ψ) : Q.ord ψ = 0 := by
    have : 0 ≤ Q.ord ψ := ord_sub_algebraMap_nonneg Q e hφ.ge
    rw [Q.valuation_eq_exp_neg_ord hψ0, ← exp_zero, exp_le_exp] at hv
    omega
  have hψ_le_one {Q : Place k F} (hv : exp (-1) ≤ Q.valuation ψ) : Q.ord ψ ≤ 1 := by
    rw [Q.valuation_eq_exp_neg_ord hψ0, exp_le_exp] at hv
    omega
  refine ⟨f₂ * ψ, mul_ne_zero hf₂ hψ0, fun Q hQ ↦ ?_, ?_, ?_⟩
  · rw [hordf]
    by_cases hQ₂' : Q = Q₂
    · rw [hQ₂', h₂', hψ_zero (by rw [hordφ, h₂, h₂', sub_self]) hQ₂, add_zero]
      exact Or.inr rfl
    by_cases h0 : Q.ord f₁ = 0
    · rcases (hnn₂ Q hQ hQ₂').eq_or_lt with h | h
      · have hφQ : Q.ord φ = 0 := by rw [hordφ, h0, ← h, sub_self]
        have h3 : 0 ≤ Q.ord ψ := ord_sub_algebraMap_nonneg Q e hφQ.ge
        have h4 := hψ_le_one (hram Q)
        rw [← h, zero_add]
        omega
      · have hφQ : Q.ord φ < 0 := by rw [hordφ, h0]; omega
        rw [ord_sub_algebraMap_eq_of_ord_neg Q e hφQ, hordφ, h0]
        exact Or.inl (by ring)
    · have h2 := hsupp Q hQ hQ₂' h0
      have hφQ : 0 < Q.ord φ := by
        rw [hordφ, h2, sub_zero]
        exact lt_of_le_of_ne (hnn₁ Q hQ hQ₂') (Ne.symm h0)
      rw [h2, ord_sub_algebraMap_eq_zero_of_ord_pos Q he0 hφQ, add_zero]
      exact Or.inl rfl
  · rw [hordf, hψ_zero (by rw [hordφ, h₁, sub_self]) hQ₁, add_zero]
    exact h₁neg
  · rw [hordf, hψ_zero (by rw [hordφ, h₂, h₂', sub_self]) hQ₂, add_zero, h₂']

/-- **Lemma R for a function field** (Kronecker programme, integral theorem, R5 §4.2 "Lemma R" and
§9 (C5), item E20; issue #35): for an algebraic function field of one variable `F / k` of
characteristic `0`, with `k` algebraically closed in `F`, and places `Q₁ ≠ Q₂`, there is `f ≠ 0`
whose only pole is `Q₁`, whose zeros are all simple, and which vanishes at `Q₂`. -/
theorem exists_ord_c5 [CharZero k] (hex : IsIntegrallyClosedIn k F) {Q₁ Q₂ : Place k F}
    (hne : Q₁ ≠ Q₂) :
    ∃ f : F, f ≠ 0 ∧ (∀ Q, Q ≠ Q₁ → Q.ord f = 0 ∨ Q.ord f = 1) ∧ Q₁.ord f < 0 ∧
      Q₂.ord f = 1 := by
  obtain ⟨f₁, f₂, hf₁, hf₂, h₁, h₁neg, h₂, h₂', hnn₁, hnn₂, hsupp, hR₀⟩ := exists_pair hF hex hne
  exact exists_ord_c5_of_pair hF hex hf₁ hf₂ h₁ h₁neg h₂ h₂' hnn₁ hnn₂ hsupp hR₀

end FunctionFieldCurve

open FunctionFieldCurve TauCeti

variable (k F : Type*) [Field k] [Field F] [Algebra k F] [CharZero k]
  (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)

/-- **(C5) for a function field** (Kronecker programme, integral theorem, R5 §4.2 "Lemma R" and
§9, item E20; issue #35): for an algebraic function field of one variable `F / k` of
characteristic `0`, with `k` algebraically closed in `F`, and points `Q₁ ≠ Q₂` of
`functionFieldCurveData k F hF hex`, there is `f ≠ 0` whose only pole is `Q₁`, whose zeros are all
simple, and which vanishes at `Q₂`. -/
theorem functionFieldCurveData_c5 : (functionFieldCurveData k F hF hex).C5 := by
  intro Q₁ Q₂ hne
  obtain ⟨f, hf0, hf, hf₁, hf₂⟩ := exists_ord_c5 hF hex hne
  refine ⟨f, hf0, fun Q hQ ↦ ?_, ?_, ?_⟩
  · rw [← CurveData.ord_eq_zero_iff hf0, ← CurveData.ord_eq_one_iff hf0,
      functionFieldCurveData_ord]
    exact hf Q hQ
  · rw [← CurveData.ord_neg_iff hf0, functionFieldCurveData_ord]
    exact hf₁
  · rw [← CurveData.ord_eq_one_iff hf0, functionFieldCurveData_ord]
    exact hf₂

/-- **(C4) for a function field** (Kronecker programme, integral theorem, R5 §1.3 "weak
Riemann–Roch" and §9; issue #35), from (C5). -/
theorem functionFieldCurveData_c4 : (functionFieldCurveData k F hF hex).C4 :=
  (functionFieldCurveData_c5 k F hF hex).c4

end Kronecker

end MilnorAlgDep
