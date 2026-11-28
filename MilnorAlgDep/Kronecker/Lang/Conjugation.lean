module

public import MilnorAlgDep.Kronecker.Lang.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.Data.Nat.ChineseRemainder

/-!
# Lang's theorem: Galois conjugates of torsion points

Work package K6, see `MilnorAlgDep/Kronecker/Lang/README.md` (step 2 of the outline, modified).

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
  sorry

/-- Conjugation in the case of bounded `2`-part: squaring up to a translation of bounded
`2`-power order. -/
theorem exists_translate_two_pow (Q : MvPolynomial (Fin 2) ℚ) {t : Fin 2 → Ωˣ} {s m : ℕ}
    (hm : Odd m) (ht : t ^ (2 ^ s * m) = 1) (hQ : ev t (Q.map (algebraMap ℚ Ω)) = 0) (j : ℕ) :
    ∃ h : Fin 2 → Ωˣ, h ^ 2 ^ s = 1 ∧ ev (h * t ^ 2 ^ j) (Q.map (algebraMap ℚ Ω)) = 0 := by
  sorry

/-- Conjugation in the case of a large `2`-part: translation by a point of exact order
`2 ^ (r + 1)`. -/
theorem exists_translate_order_two_pow (Q : MvPolynomial (Fin 2) ℚ) {t : Fin 2 → Ωˣ}
    (ht : IsOfFinOrder t) {r : ℕ} (hr : 2 ^ (r + 2) ∣ orderOf t)
    (hQ : ev t (Q.map (algebraMap ℚ Ω)) = 0) :
    ∃ h : Fin 2 → Ωˣ, h ^ 2 ^ (r + 1) = 1 ∧ h ^ 2 ^ r ≠ 1 ∧
      ev (h * t) (Q.map (algebraMap ℚ Ω)) = 0 := by
  sorry

end MilnorAlgDep.Lang
