module

public import MilnorAlgDep.Kronecker.Lang.FiniteIntersection

/-!
# Lang's theorem: a curve with collinear exponents is a torsion coset

Part of the formal proof of Lang's theorem on torsion points of curves in `𝔾_m²`
(`Lang/Main.lean`); see `MilnorAlgDep/Kronecker/Lang/README.md` (end of the proof).

Let `P` be irreducible with collinear exponents and a torsion zero `t₀`. Take two distinct
exponents `m₀, m₁` and `(a, b) = m₁ - m₀`. Every exponent `m` satisfies
`b m₀' - a m₁' = k` (the same `k` for all `m = (m₀', m₁')`), so for `s ∈ Ω^×` the point
`g_s = (s^b, s^{-a})` multiplies `P` by `s^k`. Hence the orbit `{g_s t₀}` consists of zeros of
`P`; it is infinite and lies on the curve `x^a y^b = ε` with `ε = t₀^{(a, b)}`, a root of unity.
So `P` divides `binomial a b ε` (`dvd_of_infinite`), which is the claim.
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

variable {Ω : Type*} [Field Ω]

theorem pow_natAbs_eq_one_of_zpow_eq_one {G : Type*} [Group G] {x : G} {c : ℤ}
    (h : x ^ c = 1) : x ^ c.natAbs = 1 := by
  rcases Int.natAbs_eq c with hc | hc
  · rw [← zpow_natCast, ← hc, h]
  · rw [← zpow_natCast, ← neg_neg ((c.natAbs : ℕ) : ℤ), ← hc, zpow_neg, h, inv_one]

/-- The map `s ↦ s ^ c` on `Ωˣ` has finite fibres for `c ≠ 0`. -/
theorem finite_setOf_zpow_eq {c : ℤ} (hc : c ≠ 0) (u : Ωˣ) : {s : Ωˣ | s ^ c = u}.Finite := by
  rcases Set.eq_empty_or_nonempty {s : Ωˣ | s ^ c = u} with h | ⟨s₀, hs₀⟩
  · rw [h]
    exact Set.finite_empty
  have : NeZero c.natAbs := ⟨Int.natAbs_ne_zero.mpr hc⟩
  refine ((finite_rootsOfUnity c.natAbs).image (· * s₀)).subset fun s hs ↦ ?_
  refine ⟨s * s₀⁻¹, ?_, by simp⟩
  rw [SetLike.mem_coe, mem_rootsOfUnity]
  apply pow_natAbs_eq_one_of_zpow_eq_one
  rw [Set.mem_ofPred_eq] at hs hs₀
  rw [mul_zpow, inv_zpow, hs, hs₀, mul_inv_cancel]

theorem infinite_units [Infinite Ω] : Infinite Ωˣ := by
  rw [← Set.infinite_univ_iff]
  intro h
  apply Set.infinite_univ (α := Ω)
  refine ((h.image (fun u : Ωˣ ↦ (u : Ω))).insert 0).subset fun x _ ↦ ?_
  by_cases hx : x = 0
  · exact Or.inl hx
  · exact Or.inr ⟨Units.mk0 x hx, Set.mem_univ _, rfl⟩

/-- A non-zero polynomial vanishing at a point of the torus is not a monomial: it has two
distinct exponents. -/
theorem exists_ne_mem_support {P : MvPolynomial (Fin 2) Ω} (hP : P ≠ 0) {t₀ : Fin 2 → Ωˣ}
    (ht₀ : ev t₀ P = 0) : ∃ m₀ ∈ P.support, ∃ m₁ ∈ P.support, m₀ ≠ m₁ := by
  by_contra! h
  obtain ⟨m₀, h₀⟩ : P.support.Nonempty :=
    Finset.ne_empty_iff_nonempty.mp (support_eq_empty.not.mpr hP)
  have hsupp : P.support = {m₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr ⟨h₀, fun m hm ↦ (h m₀ h₀ m hm).symm⟩
  apply mem_support_iff.mp h₀
  rw [ev, eval_eq, hsupp, Finset.sum_singleton] at ht₀
  refine (mul_eq_zero.mp ht₀).resolve_right ?_
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (t₀ i).ne_zero

/-- The one-parameter subgroup `s ↦ (s ^ b, s ^ (-a))` of the torus, for `(a, b) ≠ (0, 0)`.
Its orbits are infinite. -/
theorem infinite_range_orbit [Infinite Ω] {a b : ℤ} (hab : (a, b) ≠ (0, 0))
    (t₀ : Fin 2 → Ωˣ) :
    (Set.range fun s : Ωˣ ↦ (![s ^ b, s ^ (-a)] : Fin 2 → Ωˣ) * t₀).Infinite := by
  have : Infinite Ωˣ := infinite_units
  set f : Ωˣ → Fin 2 → Ωˣ := fun s ↦ ![s ^ b, s ^ (-a)] * t₀
  intro hfin
  apply Set.infinite_univ (α := Ωˣ)
  rw [← Set.preimage_range f]
  refine hfin.preimage' fun y ⟨s₀, hs₀⟩ ↦ ?_
  subst hs₀
  have hfib : ∀ s, f s = f s₀ → s ^ b = s₀ ^ b ∧ s ^ (-a) = s₀ ^ (-a) := by
    intro s hs
    have hgs : (![s ^ b, s ^ (-a)] : Fin 2 → Ωˣ) = ![s₀ ^ b, s₀ ^ (-a)] := mul_right_cancel hs
    exact ⟨congrFun hgs 0, congrFun hgs 1⟩
  by_cases hb : b = 0
  · have ha : -a ≠ 0 := by
      intro ha
      exact hab (by rw [hb, neg_eq_zero.mp ha])
    exact (finite_setOf_zpow_eq ha (s₀ ^ (-a))).subset fun s hs ↦ (hfib s hs).2
  · exact (finite_setOf_zpow_eq hb (s₀ ^ b)).subset fun s hs ↦ (hfib s hs).1

/-- An irreducible polynomial with collinear exponents and a torsion zero defines a torsion
coset: `x^a y^b` is a constant root of unity on its zeros in the torus. -/
theorem exists_eq_of_supportCollinear [Infinite Ω] {P : MvPolynomial (Fin 2) Ω}
    (hP : Irreducible P) (hC : SupportCollinear P) {t₀ : Fin 2 → Ωˣ}
    (ht₀ : t₀ ∈ torsionZeros P) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧ ∃ ε : Ωˣ, IsOfFinOrder ε ∧
      ∀ t : Fin 2 → Ωˣ, ev t P = 0 → (t 0 : Ω) ^ a * (t 1 : Ω) ^ b = ε := by
  obtain ⟨m₀, h₀, m₁, h₁, hne⟩ := exists_ne_mem_support hP.ne_zero ht₀.2
  set a : ℤ := (m₁ 0 : ℤ) - m₀ 0
  set b : ℤ := (m₁ 1 : ℤ) - m₀ 1
  have hab : (a, b) ≠ (0, 0) := by
    intro h
    apply hne
    rw [Prod.mk.injEq] at h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      omega
    · simp only [Fin.mk_one, Fin.isValue]
      omega
  -- Every exponent `m` lies on the line through `m₀` with direction `(a, b)`.
  set k : ℤ := b * m₀ 0 - a * m₀ 1
  have hline : ∀ m ∈ P.support, b * (m 0 : ℤ) - a * (m 1 : ℤ) = k := by
    intro m hm
    have := hC m₀ h₀ m₁ h₁ m hm
    simp only [det3] at this
    linear_combination -this
  -- The one-parameter group `s ↦ (s ^ b, s ^ (-a))` multiplies `P` by `s ^ k`.
  let g : Ωˣ → Fin 2 → Ωˣ := fun s ↦ ![s ^ b, s ^ (-a)]
  have hscale : ∀ s : Ωˣ, scale (g s) P = C ((s ^ k : Ωˣ) : Ω) * P := by
    intro s
    ext m
    rw [coeff_scale, coeff_C_mul]
    by_cases hm : m ∈ P.support
    · congr 2
      simp only [weight, g, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← hline m hm]
      congr 1
      ring
    · rw [notMem_support_iff.mp hm, mul_zero, mul_zero]
  set ε : Ωˣ := t₀ 0 ^ a * t₀ 1 ^ b
  have hε : IsOfFinOrder ε := ((ht₀.1.apply 0).zpow).mul ((ht₀.1.apply 1).zpow)
  -- The orbit of `t₀` consists of common zeros of `P` and `x^a y^b - ε`.
  have hdvd : P ∣ binomial a b (ε : Ω) := by
    refine dvd_of_infinite hP (infinite_range_orbit hab t₀) ?_ ?_
    · rintro _ ⟨s, rfl⟩
      rw [← ev_scale, hscale]
      exact ev_mul_eq_zero_of_dvd (dvd_mul_left P _) ht₀.2
    · rintro _ ⟨s, rfl⟩
      rw [ev_binomial_eq_zero_iff]
      simp only [Pi.mul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ε,
        Units.val_mul, Units.val_zpow_eq_zpow_val, mul_zpow, ← zpow_mul]
      have hs : (s : Ω) ≠ 0 := s.ne_zero
      rw [show b * a = -(-a * b) by ring, zpow_neg]
      field_simp
  exact ⟨a, b, hab, ε, hε, fun t ht ↦
    (ev_binomial_eq_zero_iff a b (ε : Ω) t).mp (ev_mul_eq_zero_of_dvd hdvd ht)⟩

end MilnorAlgDep.Lang
