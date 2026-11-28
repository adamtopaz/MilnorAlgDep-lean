module

public import MilnorAlgDep.Kronecker.Lang.FiniteIntersection

/-!
# Lang's theorem: a curve with collinear exponents is a torsion coset

Work package K6, see `MilnorAlgDep/Kronecker/Lang/README.md` (end of the proof).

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

/-- An irreducible polynomial with collinear exponents and a torsion zero defines a torsion
coset: `x^a y^b` is a constant root of unity on its zeros in the torus. -/
theorem exists_eq_of_supportCollinear [Infinite Ω] {P : MvPolynomial (Fin 2) Ω}
    (hP : Irreducible P) (hC : SupportCollinear P) {t₀ : Fin 2 → Ωˣ}
    (ht₀ : t₀ ∈ torsionZeros P) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧ ∃ ε : Ωˣ, IsOfFinOrder ε ∧
      ∀ t : Fin 2 → Ωˣ, ev t P = 0 → (t 0 : Ω) ^ a * (t 1 : Ω) ^ b = ε := by
  sorry

end MilnorAlgDep.Lang
