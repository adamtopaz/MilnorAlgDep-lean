module

public import MilnorAlgDep.Kronecker.Lang.Basic
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lang's theorem: stabilizers and orbit counting

Part of the formal proof of Lang's theorem on torsion points of curves in `𝔾_m²`
(`Lang/Main.lean`); see `MilnorAlgDep/Kronecker/Lang/README.md` (step 4 of the outline,
modified).

* `pow_det3_eq_one`: if `scale g P` is associated to `P` and `m₀, m₁, m₂` are exponents of `P`,
  then `g ^ D = 1` for `D = |det3 m₀ m₁ m₂|`. Indeed `g^{m} = c` for all exponents `m`, so `g`
  is killed by `m₁ - m₀` and `m₂ - m₀`, hence by `D e₀` and `D e₁` (adjugate matrix).
* `sq_mul_totalDegree_le` (orbit counting): if moreover `P` is irreducible and divides a
  non-zero `R` invariant under `μ_N²`, then `N² deg P ≤ D² deg R`: the `N²` polynomials
  `scale g P`, `g ∈ μ_N²`, are irreducible divisors of `R`, at most `D²` of them in each class
  of associated polynomials, and the classes are among the irreducible factors of `R`.
* `not_forall_translate_dvd`: under the stabilizer bound it is impossible that for every `r`
  some `g` of exact order `2 ^ (r + 1)` has `scale g P ∣ Q`, `Q ≠ 0` fixed: two of the
  `scale g P` would be associated, so `P` would be stabilized by an element of large `2`-power
  order.
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

variable {Ω : Type*} [Field Ω]

theorem totalDegree_eq_of_associated {p q : MvPolynomial (Fin 2) Ω} (h : Associated p q) :
    p.totalDegree = q.totalDegree := by
  obtain ⟨u, rfl⟩ := h
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨c, hc, hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [hcu, totalDegree_mul_of_isDomain hp (by simpa using hc.ne_zero), totalDegree_C, add_zero]

theorem totalDegree_multiset_prod (s : Multiset (MvPolynomial (Fin 2) Ω)) (hs : (0 : _) ∉ s) :
    s.prod.totalDegree = (s.map totalDegree).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.mem_cons, not_or] at hs
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      totalDegree_mul_of_isDomain (Ne.symm hs.1) (Multiset.prod_ne_zero hs.2), ih hs.2]

theorem sum_totalDegree_le {R : MvPolynomial (Fin 2) Ω} (hR : R ≠ 0) {I : Finset _}
    (hI : ∀ q ∈ I, q ∈ UniqueFactorizationMonoid.factors R) :
    ∑ q ∈ I, q.totalDegree ≤ R.totalDegree := by
  classical
  replace hI : I ⊆ (UniqueFactorizationMonoid.factors R).toFinset :=
    fun q hq ↦ Multiset.mem_toFinset.mpr (hI q hq)
  have h0 : (0 : MvPolynomial (Fin 2) Ω) ∉ UniqueFactorizationMonoid.factors R :=
    fun h ↦ (UniqueFactorizationMonoid.irreducible_of_factor 0 h).ne_zero rfl
  calc ∑ q ∈ I, q.totalDegree
      ≤ ∑ q ∈ (UniqueFactorizationMonoid.factors R).toFinset, q.totalDegree :=
        Finset.sum_le_sum_of_subset hI
    _ ≤ ∑ q ∈ (UniqueFactorizationMonoid.factors R).toFinset,
          (UniqueFactorizationMonoid.factors R).count q • q.totalDegree := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        rw [smul_eq_mul]
        exact Nat.le_mul_of_pos_left _ (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hq))
    _ = ((UniqueFactorizationMonoid.factors R).map totalDegree).sum :=
        (Finset.sum_multiset_map_count _ _).symm
    _ = R.totalDegree := by
        rw [← totalDegree_multiset_prod _ h0,
          totalDegree_eq_of_associated (UniqueFactorizationMonoid.factors_prod hR)]

/-- Step 4 of the outline in `Lang/README.md` (stabilizer bound): an element of the stabilizer of
`P` (up to scalars) is killed by `D = |det3 m₀ m₁ m₂|` for any three exponents of `P`. -/
theorem pow_det3_eq_one {P : MvPolynomial (Fin 2) Ω} {m₀ m₁ m₂ : Fin 2 →₀ ℕ}
    (h₀ : m₀ ∈ P.support) (h₁ : m₁ ∈ P.support) (h₂ : m₂ ∈ P.support) {g : Fin 2 → Ωˣ}
    (hg : Associated (scale g P) P) : g ^ (det3 m₀ m₁ m₂).natAbs = 1 := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨c, hc, hcu⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have hw : ∀ m ∈ P.support, weight g m = weight g m₀ := by
    have key : ∀ m ∈ P.support, (weight g m : Ω) * c = 1 := by
      intro m hm
      have := congrArg (fun p : MvPolynomial (Fin 2) Ω ↦ p.coeff m) hu
      rw [hcu, mul_comm, coeff_C_mul, coeff_scale] at this
      have hm' : P.coeff m ≠ 0 := mem_support_iff.mp hm
      apply mul_right_cancel₀ hm'
      linear_combination this
    intro m hm
    apply Units.ext
    apply mul_right_cancel₀ hc.ne_zero
    rw [key m hm, key m₀ h₀]
  set x := g 0
  set y := g 1
  set a₁ : ℤ := (m₁ 0 : ℤ) - m₀ 0
  set b₁ : ℤ := (m₁ 1 : ℤ) - m₀ 1
  set a₂ : ℤ := (m₂ 0 : ℤ) - m₀ 0
  set b₂ : ℤ := (m₂ 1 : ℤ) - m₀ 1
  have hrel : ∀ m ∈ P.support,
      x ^ ((m 0 : ℤ) - m₀ 0) * y ^ ((m 1 : ℤ) - m₀ 1) = 1 := by
    intro m hm
    have := hw m hm
    simp only [weight] at this
    rw [zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      mul_mul_mul_comm, ← mul_inv, this, mul_inv_cancel]
  have e1 : x ^ a₁ * y ^ b₁ = 1 := hrel m₁ h₁
  have e2 : x ^ a₂ * y ^ b₂ = 1 := hrel m₂ h₂
  have hdet : det3 m₀ m₁ m₂ = a₁ * b₂ - b₁ * a₂ := rfl
  have hx : x ^ det3 m₀ m₁ m₂ = 1 := by
    have f1 : x ^ (a₁ * b₂) * y ^ (b₁ * b₂) = 1 := by
      rw [zpow_mul, zpow_mul, ← mul_zpow, e1, one_zpow]
    have f2 : x ^ (a₂ * b₁) * y ^ (b₂ * b₁) = 1 := by
      rw [zpow_mul, zpow_mul, ← mul_zpow, e2, one_zpow]
    rw [hdet, zpow_sub, mul_comm b₁ a₂, eq_inv_of_mul_eq_one_left f1,
      eq_inv_of_mul_eq_one_left f2, mul_comm b₂ b₁, mul_inv_cancel]
  have hy : y ^ det3 m₀ m₁ m₂ = 1 := by
    have f1 : x ^ (a₁ * a₂) * y ^ (b₁ * a₂) = 1 := by
      rw [zpow_mul, zpow_mul, ← mul_zpow, e1, one_zpow]
    have f2 : x ^ (a₂ * a₁) * y ^ (b₂ * a₁) = 1 := by
      rw [zpow_mul, zpow_mul, ← mul_zpow, e2, one_zpow]
    rw [hdet, zpow_sub, mul_comm a₁ b₂, eq_inv_of_mul_eq_one_right f1,
      eq_inv_of_mul_eq_one_right f2, mul_comm a₂ a₁, mul_inv_cancel]
  have habs : ∀ z : Ωˣ, z ^ det3 m₀ m₁ m₂ = 1 → z ^ (det3 m₀ m₁ m₂).natAbs = 1 := by
    intro z hz
    rcases Int.natAbs_eq (det3 m₀ m₁ m₂) with h | h
    · rw [← zpow_natCast, ← h, hz]
    · rw [← zpow_natCast, ← neg_neg (((det3 m₀ m₁ m₂).natAbs : ℕ) : ℤ), ← h, zpow_neg, hz,
        inv_one]
  funext i
  fin_cases i
  · exact habs x hx
  · exact habs y hy

/-- Orbit counting: an irreducible `P` with bounded stabilizer dividing a non-zero `R` invariant
under `μ_N²` satisfies `N² deg P ≤ D² deg R`. -/
theorem sq_mul_totalDegree_le [IsAlgClosed Ω] [CharZero Ω] {P R : MvPolynomial (Fin 2) Ω}
    (hP : Irreducible P) {D : ℕ} [NeZero D]
    (hstab : ∀ g : Fin 2 → Ωˣ, Associated (scale g P) P → g ^ D = 1) (hR : R ≠ 0)
    (hPR : P ∣ R) (N : ℕ) [NeZero N] (hinv : ∀ g : Fin 2 → Ωˣ, g ^ N = 1 → scale g R = R) :
    N ^ 2 * P.totalDegree ≤ D ^ 2 * R.totalDegree := by
  classical
  have hfac : ∀ g : Fin 2 → Ωˣ, g ^ N = 1 → ∃ q ∈ UniqueFactorizationMonoid.factors R,
      Associated (scale g P) q := by
    intro g hg
    refine UniqueFactorizationMonoid.exists_mem_factors_of_dvd hR
      ((irreducible_scale_iff g).mpr hP) ?_
    rw [← hinv g hg]
    exact map_dvd (scale g) hPR
  let φ : (Fin 2 → Ωˣ) → MvPolynomial (Fin 2) Ω := fun g ↦
    if h : g ^ N = 1 then (hfac g h).choose else 0
  have hφ : ∀ g ∈ torsFinset N,
      φ g ∈ UniqueFactorizationMonoid.factors R ∧ Associated (scale g P) (φ g) := by
    intro g hg
    rw [mem_torsFinset] at hg
    simp only [φ, hg, ↓reduceDIte]
    exact (hfac g hg).choose_spec
  set G := torsFinset (Ω := Ω) N
  set I := G.image φ
  have hfib : ∀ q ∈ I, {g ∈ G | φ g = q}.card ≤ D ^ 2 := by
    intro q hq
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.mp hq
    refine le_trans ?_ (card_torsFinset_le (Ω := Ω) D)
    refine Finset.card_le_card_of_injOn (fun g ↦ g₀⁻¹ * g) (fun g hg ↦ ?_)
      (fun g _ g' _ h ↦ mul_left_cancel h)
    rw [Finset.mem_coe, Finset.mem_filter] at hg
    rw [Finset.mem_coe, mem_torsFinset]
    apply hstab
    have h1 : Associated (scale g P) (scale g₀ P) :=
      (hφ g hg.1).2.trans (hg.2 ▸ (hφ g₀ hg₀).2.symm)
    have h2 := h1.map (scale g₀⁻¹)
    simpa only [AlgEquiv.coe_toRingEquiv, ← scale_mul, inv_mul_cancel, scale_one] using h2
  have hcard : G.card ≤ D ^ 2 * I.card := Finset.card_le_mul_card_image G (D ^ 2) hfib
  have hdeg : I.card * P.totalDegree ≤ R.totalDegree := by
    have hsub : ∀ q ∈ I, q ∈ UniqueFactorizationMonoid.factors R := by
      intro q hq
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
      exact (hφ g hg).1
    have hI : ∀ q ∈ I, q.totalDegree = P.totalDegree := by
      intro q hq
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hq
      rw [← totalDegree_eq_of_associated (hφ g hg).2, totalDegree_scale]
    rw [← smul_eq_mul, ← Finset.sum_const, ← Finset.sum_congr rfl hI]
    exact sum_totalDegree_le hR hsub
  rw [card_torsFinset] at hcard
  calc N ^ 2 * P.totalDegree ≤ D ^ 2 * I.card * P.totalDegree := Nat.mul_le_mul_right _ hcard
    _ = D ^ 2 * (I.card * P.totalDegree) := by ring
    _ ≤ D ^ 2 * R.totalDegree := Nat.mul_le_mul_left _ hdeg

/-- An irreducible `P` with bounded stabilizer has only finitely many translates `scale g P`
dividing a fixed `Q ≠ 0` with `g` of exact order a power of `2`. -/
theorem not_forall_translate_dvd {P Q : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    (hQ : Q ≠ 0) {D : ℕ} (hD : 0 < D)
    (hstab : ∀ g : Fin 2 → Ωˣ, Associated (scale g P) P → g ^ D = 1) :
    ¬ ∀ r : ℕ, ∃ g : Fin 2 → Ωˣ, g ^ 2 ^ (r + 1) = 1 ∧ g ^ 2 ^ r ≠ 1 ∧ scale g P ∣ Q := by
  classical
  intro h
  choose g hg1 hg2 hgQ using h
  have hfac : ∀ r, ∃ q ∈ UniqueFactorizationMonoid.factors Q, Associated (scale (g r) P) q :=
    fun r ↦ UniqueFactorizationMonoid.exists_mem_factors_of_dvd hQ
      ((irreducible_scale_iff _).mpr hP) (hgQ r)
  choose φ hφ using hfac
  set F := (UniqueFactorizationMonoid.factors Q).toFinset
  obtain ⟨r, hr, r', hr', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Icc D (D + F.card)) (t := F) (by rw [Nat.card_Icc]; omega)
    (fun r _ ↦ Multiset.mem_toFinset.mpr (hφ r).1)
  wlog hlt : r < r' generalizing r r'
  · exact this r' hr' r hr hne.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hassoc : Associated (scale ((g r')⁻¹ * g r) P) P := by
    have h1 : Associated (scale (g r) P) (scale (g r') P) :=
      (hφ r).2.trans (heq ▸ (hφ r').2.symm)
    have h2 := h1.map (scale (g r')⁻¹)
    simpa only [AlgEquiv.coe_toRingEquiv, ← scale_mul, inv_mul_cancel, scale_one] using h2
  have hk := hstab _ hassoc
  have hord : orderOf ((g r')⁻¹ * g r) = 2 ^ (r' + 1) := by
    have hgr : ∀ e, r + 1 ≤ e → g r ^ 2 ^ e = 1 := by
      intro e he
      obtain ⟨c, hc⟩ : 2 ^ (r + 1) ∣ 2 ^ e := pow_dvd_pow 2 he
      rw [hc, pow_mul, hg1, one_pow]
    apply orderOf_eq_prime_pow
    · rw [mul_pow, inv_pow, hgr r' hlt, mul_one, inv_eq_one]
      exact hg2 r'
    · rw [mul_pow, inv_pow, hg1, hgr (r' + 1) (by omega), inv_one, one_mul]
  have hdvd : 2 ^ (r' + 1) ∣ D := hord ▸ orderOf_dvd_of_pow_eq_one hk
  have hle := Nat.le_of_dvd hD hdvd
  have hr'D : D ≤ r' := (Finset.mem_Icc.mp hr').1
  have : r' < 2 ^ (r' + 1) :=
    Nat.lt_two_pow_self.trans (Nat.pow_lt_pow_right one_lt_two r'.lt_succ_self)
  omega

end MilnorAlgDep.Lang
