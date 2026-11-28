module

public import MilnorAlgDep.Kronecker.Lang.Conjugation
public import MilnorAlgDep.Kronecker.Lang.FiniteIntersection
public import MilnorAlgDep.Kronecker.Lang.Stabilizer

/-!
# Lang's theorem: the exponents of `P` are collinear

Part of the formal proof of Lang's theorem on torsion points of curves in `𝔾_m²`
(`Lang/Main.lean`); see `MilnorAlgDep/Kronecker/Lang/README.md` (steps 2–5 of the outline,
reorganized).

Let `P ∈ Ω[X, Y]` be irreducible with infinitely many torsion zeros and let `P ∣ Q` for some
non-zero `Q ∈ ℚ[X, Y]`. Suppose three exponents of `P` are not collinear, with
`D = |det3| ≠ 0`; then the stabilizer of `P` is killed by `D` (`pow_det3_eq_one`). Two cases:

* *Bounded case*: for some `s` infinitely many torsion zeros `t` of `P` have order not divisible
  by `2 ^ (s + 1)`. For each `j` these `t` are zeros of
  `R_j = ∏_{h ∈ μ_{2^s}²} expand (2 ^ j) (scale h Q)` (`exists_translate_two_pow`), so
  `P ∣ R_j` (`dvd_of_infinite`). `R_j` is invariant under `μ_{2^j}²` and has degree at most
  `4^s 2^j deg Q`, so `4^j deg P ≤ D² 4^s 2^j deg Q` (`sq_mul_totalDegree_le`): impossible for
  large `j`.
* *Unbounded case*: for every `r` infinitely many torsion zeros have order divisible by
  `2 ^ (r + 2)`; each gives `h` of exact order `2 ^ (r + 1)` with `Q(h t) = 0`
  (`exists_translate_order_two_pow`), and one `h` serves infinitely many `t`, so
  `P ∣ scale h Q` and `scale h⁻¹ P ∣ Q`. This contradicts `not_forall_translate_dvd`.
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

/-- Pigeonhole principle: a map from an infinite set to a finite set has an infinite fibre. -/
theorem exists_infinite_fiber {α β : Type*} {s : Set α} (hs : s.Infinite) {t : Finset β}
    (f : α → β) (hf : ∀ a ∈ s, f a ∈ t) : ∃ b ∈ t, {a ∈ s | f a = b}.Infinite := by
  by_contra! h
  apply hs
  have hsub : s ⊆ ⋃ b ∈ t, {a ∈ s | f a = b} := fun a ha ↦ Set.mem_biUnion (hf a ha) ⟨ha, rfl⟩
  exact (t.finite_toSet.biUnion fun b hb ↦ h b hb).subset hsub

theorem totalDegree_prod_le {Ω : Type*} [Field Ω] {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 2) Ω) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

/-- The bounded case: for some `s`, infinitely many torsion zeros of `P` have order not divisible
by `2 ^ (s + 1)`. Then `P` cannot have three non-collinear exponents. -/
theorem false_of_bounded {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P) {D : ℕ} [NeZero D]
    (hstab : ∀ g : Fin 2 → Ωˣ, Associated (scale g P) P → g ^ D = 1)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hPQ : P ∣ Q.map (algebraMap ℚ Ω)) {s : ℕ}
    (hs : {t ∈ torsionZeros P | ¬ 2 ^ (s + 1) ∣ orderOf t}.Infinite) : False := by
  classical
  set Q' := Q.map (algebraMap ℚ Ω)
  have hQ' : Q' ≠ 0 := fun h ↦
    hQ (MvPolynomial.map_injective _ (algebraMap ℚ Ω).injective (by simpa [Q'] using h))
  set M := torsFinset (Ω := Ω) (2 ^ s)
  obtain ⟨j, hj⟩ : ∃ j, D ^ 2 * (M.card * Q'.totalDegree) < 2 ^ j := ⟨_, Nat.lt_two_pow_self⟩
  set N := 2 ^ j
  set R := ∏ h ∈ M, expand N (scale h Q')
  have hN : 0 < N := by positivity
  have hR0 : R ≠ 0 := Finset.prod_ne_zero_iff.mpr fun h _ ↦
    (expand_ne_zero hN).mpr (by rwa [Ne, map_eq_zero_iff _ (scale h).injective])
  have hPR : P ∣ R := by
    refine dvd_of_infinite hP hs (fun t ht ↦ ht.1.2) fun t ht ↦ ?_
    obtain ⟨⟨htor, hPt⟩, hnot⟩ := ht
    have hQt : ev t Q' = 0 := ev_mul_eq_zero_of_dvd hPQ hPt
    obtain ⟨v, m, hm, hvm⟩ := Nat.exists_eq_two_pow_mul_odd htor.orderOf_pos.ne'
    have hv : v ≤ s := by
      by_contra! hvs
      exact hnot (hvm ▸ (pow_dvd_pow 2 hvs).trans (Dvd.intro m rfl))
    have ht1 : t ^ (2 ^ s * m) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hvm]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow 2 hv) m
    obtain ⟨h, hh, hzero⟩ := exists_translate_two_pow Q hm ht1 hQt j
    have hhM : h ∈ M := mem_torsFinset.mpr hh
    simp only [R, ev, map_prod]
    apply Finset.prod_eq_zero hhM
    change ev t (expand N (scale h Q')) = 0
    rw [ev_expand, ev_scale]
    exact hzero
  have hinv : ∀ g : Fin 2 → Ωˣ, g ^ N = 1 → scale g R = R := by
    intro g hg
    simp only [R, map_prod]
    exact Finset.prod_congr rfl fun h _ ↦ scale_expand hg _
  have hdegR : R.totalDegree ≤ M.card * (Q'.totalDegree * N) := by
    refine (totalDegree_prod_le _ _).trans (le_of_eq ?_)
    simp [totalDegree_expand, totalDegree_scale]
  have hcount := sq_mul_totalDegree_le hP hstab hR0 hPR N hinv
  have hPdeg := totalDegree_pos_of_irreducible hP
  have h1 : N ^ 2 * P.totalDegree ≤ D ^ 2 * (M.card * (Q'.totalDegree * N)) :=
    hcount.trans (Nat.mul_le_mul_left _ hdegR)
  have h2 : N * N ≤ N * (D ^ 2 * (M.card * Q'.totalDegree)) := by
    calc N * N ≤ N ^ 2 * P.totalDegree := by nlinarith
      _ ≤ D ^ 2 * (M.card * (Q'.totalDegree * N)) := h1
      _ = N * (D ^ 2 * (M.card * Q'.totalDegree)) := by ring
  have h3 := Nat.le_of_mul_le_mul_left h2 hN
  omega

/-- The unbounded case: for every `s`, only finitely many torsion zeros of `P` have order not
divisible by `2 ^ (s + 1)`. Then `P` cannot have three non-collinear exponents. -/
theorem false_of_unbounded {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P) {D : ℕ}
    (hD : 0 < D) (hstab : ∀ g : Fin 2 → Ωˣ, Associated (scale g P) P → g ^ D = 1)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hPQ : P ∣ Q.map (algebraMap ℚ Ω))
    (hT : (torsionZeros P).Infinite)
    (hfin : ∀ s : ℕ, {t ∈ torsionZeros P | ¬ 2 ^ (s + 1) ∣ orderOf t}.Finite) : False := by
  classical
  set Q' := Q.map (algebraMap ℚ Ω)
  have hQ' : Q' ≠ 0 := fun h ↦
    hQ (MvPolynomial.map_injective _ (algebraMap ℚ Ω).injective (by simpa [Q'] using h))
  apply not_forall_translate_dvd hP hQ' hD hstab
  intro r
  set S := {t ∈ torsionZeros P | 2 ^ (r + 2) ∣ orderOf t}
  have hS : S.Infinite := by
    refine Set.Infinite.mono ?_ (hT.sdiff (hfin (r + 1)))
    intro t ht
    simp only [Set.mem_sdiff, Set.mem_ofPred_eq, not_and, not_not] at ht
    exact ⟨ht.1, ht.2 ht.1⟩
  have hex : ∀ t ∈ S, ∃ h : Fin 2 → Ωˣ, h ^ 2 ^ (r + 1) = 1 ∧ h ^ 2 ^ r ≠ 1 ∧
      ev (h * t) Q' = 0 := fun t ht ↦
    exists_translate_order_two_pow Q ht.1.1 ht.2 (ev_mul_eq_zero_of_dvd hPQ ht.1.2)
  choose! τ hτ1 hτ2 hτ3 using hex
  obtain ⟨h, -, hinf⟩ := exists_infinite_fiber hS τ
    (t := torsFinset (2 ^ (r + 1))) fun t ht ↦ mem_torsFinset.mpr (hτ1 t ht)
  obtain ⟨t₀, ht₀S, rfl⟩ := hinf.nonempty
  have hdvd : P ∣ scale (τ t₀) Q' := by
    refine dvd_of_infinite hP hinf (fun t ht ↦ ht.1.1.2) fun t ht ↦ ?_
    rw [ev_scale, ← ht.2]
    exact hτ3 t ht.1
  refine ⟨(τ t₀)⁻¹, by rw [inv_pow, hτ1 t₀ ht₀S, inv_one], ?_, ?_⟩
  · rw [inv_pow, Ne, inv_eq_one]
    exact hτ2 t₀ ht₀S
  · have := map_dvd (scale (τ t₀)⁻¹) hdvd
    rwa [scale_inv_scale] at this

/-- The exponents of an irreducible `P` with infinitely many torsion zeros which divides a
non-zero polynomial with rational coefficients lie on a line. -/
theorem supportCollinear_of_infinite {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    {Q : MvPolynomial (Fin 2) ℚ} (hQ : Q ≠ 0) (hPQ : P ∣ Q.map (algebraMap ℚ Ω))
    (hT : (torsionZeros P).Infinite) : SupportCollinear P := by
  intro m₀ h₀ m₁ h₁ m₂ h₂
  by_contra hdet
  have hD : 0 < (det3 m₀ m₁ m₂).natAbs := Int.natAbs_pos.mpr hdet
  have : NeZero (det3 m₀ m₁ m₂).natAbs := ⟨hD.ne'⟩
  have hstab : ∀ g : Fin 2 → Ωˣ, Associated (scale g P) P → g ^ (det3 m₀ m₁ m₂).natAbs = 1 :=
    fun g hg ↦ pow_det3_eq_one h₀ h₁ h₂ hg
  by_cases hA : ∃ s : ℕ, {t ∈ torsionZeros P | ¬ 2 ^ (s + 1) ∣ orderOf t}.Infinite
  · obtain ⟨s, hs⟩ := hA
    exact false_of_bounded hP hstab hQ hPQ hs
  · simp only [not_exists, Set.not_infinite] at hA
    exact false_of_unbounded hP hD hstab hQ hPQ hT hA

end MilnorAlgDep.Lang
