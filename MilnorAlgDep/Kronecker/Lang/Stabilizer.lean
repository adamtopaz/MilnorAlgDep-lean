module

public import MilnorAlgDep.Kronecker.Lang.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Lang's theorem: stabilizers and orbit counting

Work package K6, see `MilnorAlgDep/Kronecker/Lang/README.md` (step 4 of the outline, modified).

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

/-- Blueprint step 4 (stabilizer bound): an element of the stabilizer of `P` (up to scalars) is
killed by `D = |det3 m₀ m₁ m₂|` for any three exponents of `P`. -/
theorem pow_det3_eq_one {P : MvPolynomial (Fin 2) Ω} {m₀ m₁ m₂ : Fin 2 →₀ ℕ}
    (h₀ : m₀ ∈ P.support) (h₁ : m₁ ∈ P.support) (h₂ : m₂ ∈ P.support) {g : Fin 2 → Ωˣ}
    (hg : Associated (scale g P) P) : g ^ (det3 m₀ m₁ m₂).natAbs = 1 := by
  sorry

/-- Orbit counting: an irreducible `P` with bounded stabilizer dividing a non-zero `R` invariant
under `μ_N²` satisfies `N² deg P ≤ D² deg R`. -/
theorem sq_mul_totalDegree_le [IsAlgClosed Ω] [CharZero Ω] {P R : MvPolynomial (Fin 2) Ω}
    (hP : Irreducible P) {D : ℕ} [NeZero D]
    (hstab : ∀ g : Fin 2 → Ωˣ, Associated (scale g P) P → g ^ D = 1) (hR : R ≠ 0)
    (hPR : P ∣ R) (N : ℕ) [NeZero N] (hinv : ∀ g : Fin 2 → Ωˣ, g ^ N = 1 → scale g R = R) :
    N ^ 2 * P.totalDegree ≤ D ^ 2 * R.totalDegree := by
  sorry

/-- An irreducible `P` with bounded stabilizer has only finitely many translates `scale g P`
dividing a fixed `Q ≠ 0` with `g` of exact order a power of `2`. -/
theorem not_forall_translate_dvd {P Q : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    (hQ : Q ≠ 0) {D : ℕ} (hD : 0 < D)
    (hstab : ∀ g : Fin 2 → Ωˣ, Associated (scale g P) P → g ^ D = 1) :
    ¬ ∀ r : ℕ, ∃ g : Fin 2 → Ωˣ, g ^ 2 ^ (r + 1) = 1 ∧ g ^ 2 ^ r ≠ 1 ∧ scale g P ∣ Q := by
  sorry

end MilnorAlgDep.Lang
