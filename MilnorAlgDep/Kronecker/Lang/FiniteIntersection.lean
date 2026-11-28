module

public import MilnorAlgDep.Kronecker.Lang.Basic
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import TauCeti.RingTheory.Polynomial.Localization

/-!
# Lang's theorem: two plane curves without common component meet in finitely many points

Work package K6, see `MilnorAlgDep/Kronecker/Lang/README.md` (step 3 of the outline).

`finite_common_zeros`: if `A, B ∈ F[X, Y]` are relatively prime, they have finitely many
common zeros in `F²`. We eliminate `Y`: in `F[X][Y]` the images of `A` and `B` stay relatively
prime over the fraction field `Frac(F[X])` (Tau Ceti's `IsRelPrime.map_localization_map`, a form
of Gauss's lemma), where `Frac(F[X])[Y]` is a principal ideal domain, so there is a Bézout
identity; clearing denominators gives `u A + v B = r(X)` with `r ≠ 0`. So the first coordinates
of the common zeros are roots of `r`; symmetrically for the second coordinates.

`dvd_of_infinite`: an irreducible `P` with infinitely many common zeros with `B` in the torus
divides `B`.
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open Polynomial

/-- Relative primality is preserved by multiplicative isomorphisms. -/
theorem isRelPrime_map_mulEquiv {R S : Type*} [CommMonoid R] [CommMonoid S] (e : R ≃* S)
    {a b : R} (h : IsRelPrime a b) : IsRelPrime (e a) (e b) := by
  intro d hda hdb
  have hd := h (d := e.symm d) (by simpa using map_dvd e.symm hda)
    (by simpa using map_dvd e.symm hdb)
  simpa using hd.map e

variable {F : Type*} [Field F]

/-- Elimination of `Y`: two relatively prime polynomials `a, b ∈ F[X][Y]` have a non-zero
combination `u a + v b` in `F[X]`. -/
theorem exists_mul_add_mul_eq_C {a b : F[X][X]} (h : IsRelPrime a b) :
    ∃ r : F[X], r ≠ 0 ∧ ∃ u v : F[X][X], u * a + v * b = C r := by
  sorry

theorem eval_equivMvPolynomial (x : Fin 2 → F) (a : F[X][X]) :
    MvPolynomial.eval x (Bivariate.equivMvPolynomial F a) = a.evalEval (x 0) (x 1) := by
  sorry

/-- The first coordinates of the common zeros of two relatively prime bivariate polynomials
are roots of a fixed non-zero polynomial. -/
theorem exists_eval_fst_eq_zero {A B : MvPolynomial (Fin 2) F} (h : IsRelPrime A B) :
    ∃ r : F[X], r ≠ 0 ∧ ∀ x : Fin 2 → F, MvPolynomial.eval x A = 0 →
      MvPolynomial.eval x B = 0 → r.eval (x 0) = 0 := by
  sorry

/-- Two relatively prime bivariate polynomials have finitely many common zeros. -/
theorem finite_common_zeros {A B : MvPolynomial (Fin 2) F} (h : IsRelPrime A B) :
    {x : Fin 2 → F | MvPolynomial.eval x A = 0 ∧ MvPolynomial.eval x B = 0}.Finite := by
  sorry

/-- An irreducible bivariate polynomial with infinitely many common zeros with `B` in the torus
divides `B`. -/
theorem dvd_of_infinite {P B : MvPolynomial (Fin 2) F} (hP : Irreducible P)
    {S : Set (Fin 2 → Fˣ)} (hS : S.Infinite) (hPS : ∀ t ∈ S, ev t P = 0)
    (hBS : ∀ t ∈ S, ev t B = 0) : P ∣ B := by
  sorry

end MilnorAlgDep.Lang
