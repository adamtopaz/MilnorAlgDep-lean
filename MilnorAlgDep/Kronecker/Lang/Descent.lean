module

public import MilnorAlgDep.Kronecker.Lang.FiniteIntersection
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Lang's theorem: descent to rational coefficients

Work package K6, see `MilnorAlgDep/Kronecker/Lang/README.md` (step 6 of the outline, modified).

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

variable {Ω : Type*} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]

/-- An irreducible bivariate polynomial with infinitely many torsion zeros is associated to one
with algebraic coefficients. -/
theorem exists_associated_isAlgebraic {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    (hT : (torsionZeros P).Infinite) :
    ∃ P₁ : MvPolynomial (Fin 2) Ω, Associated P P₁ ∧ ∀ m, IsAlgebraic ℚ (P₁.coeff m) := by
  sorry

/-- Blueprint step 6 (descent): an irreducible bivariate polynomial with infinitely many
torsion zeros divides a non-zero polynomial with rational coefficients. -/
theorem exists_rat_multiple {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P)
    (hT : (torsionZeros P).Infinite) :
    ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ P ∣ Q.map (algebraMap ℚ Ω) := by
  sorry

end MilnorAlgDep.Lang
