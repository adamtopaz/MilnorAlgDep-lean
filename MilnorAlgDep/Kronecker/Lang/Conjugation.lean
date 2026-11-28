module

public import MilnorAlgDep.Kronecker.Lang.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Lang's theorem: Galois conjugates of torsion points

Part of the formal proof of Lang's theorem on torsion points of curves in `𝔾_m²`
(`Lang/Main.lean`); see `MilnorAlgDep/Kronecker/Lang/README.md` (step 2 of the outline,
modified).

Let `Q ∈ ℚ[X, Y]` and let `t` be a torsion point of `(Ω^×)²` with `t ^ n = 1` and `Q(t) = 0`.
Then `Q(t ^ k) = 0` for every `k` prime to `n` (`ev_pow_eq_zero_of_coprime`): writing
`t = (ω^{e₀}, ω^{e₁})` for a primitive `n`-th root of unity `ω`, the one-variable polynomial
`Q(T^{e₀}, T^{e₁}) ∈ ℚ[T]` vanishes at `ω`, hence is divisible by the cyclotomic polynomial
`Φ_n = minpoly ℚ ω = minpoly ℚ (ω ^ k)`.

Two choices of `k` (Chinese remainder theorem) are used:
* `exists_translate_two_pow`: if `t ^ (2 ^ s * m) = 1` with `m` odd, then for every `j` there is
  `h` with `h ^ 2 ^ s = 1` and `Q(h * t ^ 2 ^ j) = 0` (take `k ≡ 1 mod 2 ^ s`,
  `k ≡ 2 ^ j mod m`);
* `exists_translate_order_two_pow`: if `2 ^ (r + 2)` divides the order `n` of `t`, then
  `h = t ^ (n / 2 ^ (r + 1))` has exact order `2 ^ (r + 1)` and `Q(h * t) = 0`
  (take `k = 1 + n / 2 ^ (r + 1)`).
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

/-- Galois conjugation of torsion points: if `Q ∈ ℚ[X, Y]` vanishes at a torsion point `t` with
`t ^ n = 1`, it vanishes at `t ^ k` for every `k` prime to `n`. -/
theorem ev_pow_eq_zero_of_coprime (Q : MvPolynomial (Fin 2) ℚ) {t : Fin 2 → Ωˣ} {n : ℕ}
    (hn : 0 < n) (htn : t ^ n = 1) (hQ : ev t (Q.map (algebraMap ℚ Ω)) = 0) {k : ℕ}
    (hk : k.Coprime n) : ev (t ^ k) (Q.map (algebraMap ℚ Ω)) = 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω n
  have hev : ∀ u : Fin 2 → Ωˣ,
      ev u (Q.map (algebraMap ℚ Ω)) = MvPolynomial.aeval (fun i ↦ (u i : Ω)) Q := by
    intro u
    simp [ev, MvPolynomial.eval_map, MvPolynomial.aeval_def]
  have he : ∀ i, ∃ e : ℕ, ω ^ e = (t i : Ω) := by
    intro i
    have hti : (t i : Ω) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Pi.pow_apply, htn, Pi.one_apply, Units.val_one]
    obtain ⟨e, -, he⟩ := hω.eq_pow_of_pow_eq_one hti
    exact ⟨e, he⟩
  choose e he using he
  let S : Polynomial ℚ := MvPolynomial.aeval (fun i ↦ (Polynomial.X : Polynomial ℚ) ^ e i) Q
  have hS : ∀ z : Ω, Polynomial.aeval z S = MvPolynomial.aeval (fun i ↦ z ^ e i) Q := by
    intro z
    have := congrArg (fun φ ↦ φ Q) (MvPolynomial.comp_aeval (R := ℚ)
      (fun i ↦ (Polynomial.X : Polynomial ℚ) ^ e i) (Polynomial.aeval z))
    simpa using this
  have h0 : Polynomial.aeval ω S = 0 := by
    rw [hS, ← hQ, hev]
    simp_rw [he]
  have hωk : IsPrimitiveRoot (ω ^ k) n := hω.pow_of_coprime k hk
  have hmin : minpoly ℚ (ω ^ k) = minpoly ℚ ω := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hωk hn, Polynomial.cyclotomic_eq_minpoly_rat hω hn]
  obtain ⟨T, hT⟩ := minpoly.dvd ℚ ω h0
  have h1 : Polynomial.aeval (ω ^ k) S = 0 := by
    rw [hT, map_mul, ← hmin, minpoly.aeval, zero_mul]
  have htk : (fun i ↦ ((t ^ k) i : Ω)) = fun i ↦ (ω ^ k) ^ e i := by
    funext i
    rw [Pi.pow_apply, Units.val_pow_eq_pow_val, ← he, ← pow_mul, ← pow_mul, mul_comm]
  rw [hev, ← h1, hS, htk]

/-- Conjugation in the case of bounded `2`-part: squaring up to a translation of bounded
`2`-power order. -/
theorem exists_translate_two_pow (Q : MvPolynomial (Fin 2) ℚ) {t : Fin 2 → Ωˣ} {s m : ℕ}
    (hm : Odd m) (ht : t ^ (2 ^ s * m) = 1) (hQ : ev t (Q.map (algebraMap ℚ Ω)) = 0) (j : ℕ) :
    ∃ h : Fin 2 → Ωˣ, h ^ 2 ^ s = 1 ∧ ev (h * t ^ 2 ^ j) (Q.map (algebraMap ℚ Ω)) = 0 := by
  have h2m : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm
  have hcop : Nat.Coprime (2 ^ s) m := h2m.pow_left s
  obtain ⟨k₀, hk₀1, hk₀2⟩ := Nat.chineseRemainder hcop 1 (2 ^ j)
  set k := k₀ + 2 ^ s * (m * 2 ^ j) with hk
  have hk1 : k ≡ 1 [MOD 2 ^ s] := by
    rw [hk]
    exact (Nat.add_mul_mod_self_left _ _ _).trans hk₀1
  have hk2 : k ≡ 2 ^ j [MOD m] := by
    rw [hk, show 2 ^ s * (m * 2 ^ j) = m * (2 ^ s * 2 ^ j) by ring]
    exact (Nat.add_mul_mod_self_left _ _ _).trans hk₀2
  have hkle : 2 ^ j ≤ k := by
    rw [hk]
    have : 1 ≤ 2 ^ s * m := Nat.one_le_iff_ne_zero.mpr (by positivity [hm.pos])
    nlinarith [Nat.zero_le k₀]
  have hkcop : k.Coprime (2 ^ s * m) := by
    apply Nat.Coprime.mul_right
    · rw [Nat.Coprime, hk1.gcd_eq, Nat.gcd_one_left]
    · rw [Nat.Coprime, hk2.gcd_eq]
      exact h2m.pow_left j
  have hzero := ev_pow_eq_zero_of_coprime Q (by positivity [hm.pos]) ht hQ hkcop
  refine ⟨t ^ (k - 2 ^ j), ?_, ?_⟩
  · obtain ⟨c, hc⟩ : m ∣ k - 2 ^ j := (Nat.modEq_iff_dvd' hkle).mp hk2.symm
    rw [← pow_mul, hc, show m * c * 2 ^ s = (2 ^ s * m) * c by ring, pow_mul, ht, one_pow]
  · rw [← pow_add, Nat.sub_add_cancel hkle]
    exact hzero

/-- Conjugation in the case of a large `2`-part: translation by a point of exact order
`2 ^ (r + 1)`. -/
theorem exists_translate_order_two_pow (Q : MvPolynomial (Fin 2) ℚ) {t : Fin 2 → Ωˣ}
    (ht : IsOfFinOrder t) {r : ℕ} (hr : 2 ^ (r + 2) ∣ orderOf t)
    (hQ : ev t (Q.map (algebraMap ℚ Ω)) = 0) :
    ∃ h : Fin 2 → Ωˣ, h ^ 2 ^ (r + 1) = 1 ∧ h ^ 2 ^ r ≠ 1 ∧
      ev (h * t) (Q.map (algebraMap ℚ Ω)) = 0 := by
  have hn : 0 < orderOf t := ht.orderOf_pos
  obtain ⟨u, hu⟩ := hr
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp [hu] at hn
  have hnw : orderOf t = 2 ^ (r + 1) * (2 * u) := by
    rw [hu]
    ring
  have hkcop : (1 + 2 * u).Coprime (orderOf t) := by
    rw [hnw]
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_two_right, add_comm]
      exact odd_two_mul_add_one u
    · rw [Nat.coprime_add_self_left]
      exact Nat.coprime_one_left _
  have hzero := ev_pow_eq_zero_of_coprime Q hn (pow_orderOf_eq_one t) hQ hkcop
  refine ⟨t ^ (2 * u), ?_, ?_, ?_⟩
  · rw [← pow_mul, mul_comm, ← hnw, pow_orderOf_eq_one]
  · rw [← pow_mul]
    apply pow_ne_one_of_lt_orderOf (by positivity)
    rw [hnw, pow_succ]
    nlinarith [Nat.one_le_two_pow (n := r), Nat.pos_of_ne_zero hu0]
  · rw [← pow_succ, add_comm]
    exact hzero

end MilnorAlgDep.Lang
