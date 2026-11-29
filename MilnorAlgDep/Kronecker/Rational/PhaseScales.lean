module

public import MilnorAlgDep.Kronecker.Rational.PhaseDefs
public import Mathlib.NumberTheory.NumberField.House

/-!
# Independent powers of two in an ultrapower

Lemma 3 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

open Filter

/-- Lemma 3 of `notes/rational-curves.md` (WP2). The linear and quadratic
exponent sequences are algebraically independent over `H U`. -/
theorem independent_scales (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (b : ℕ) (hb : 0 < b) :
    AlgebraicIndependent (H U)
      (![(((fun n : ℕ ↦ (2 : D) ^ (b * n)) : ℕ → D) : Ω U),
         (((fun n : ℕ ↦ (2 : D) ^ (b * n ^ 2)) : ℕ → D) : Ω U)] : Fin 2 → Ω U) := by
  sorry

end MilnorAlgDep.Kronecker.RationalCurve
