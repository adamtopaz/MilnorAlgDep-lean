module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces
public import MilnorAlgDep.Kronecker.Rational.Relative.Scales

/-!
# Ultrapower evaluation

Evaluation at an eventually regular sequence in Parts B6–B9 of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

open Filter
open RationalGeneral (Point κ value)

variable {l L : Type*} [Field l] [Field L]

/-- Eventually regular evaluations with residue maps into a common field define a
field homomorphism into its ultrapower, diagonal on the base.
See Parts B6–B9 of `notes/relative-general.md`. Proof package S. -/
theorem evaluate [Algebra l L] {D : Type*} [Field D] (U : Ultrafilter ℕ) (p : ℕ → Point l L)
    (reg : ∀ z : L, ∀ᶠ n in (U : Filter ℕ), z ∈ (p n).val)
    (i : l →+* D) (j : ∀ n, κ (p n) →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (κ (p n))) = i) :
    ∃ E : L →+* Omega D U, (∀ z : L, E z = ((fun n ↦ j n (value (p n) z)) : Omega D U)) ∧
      E.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by sorry

end MilnorAlgDep.Kronecker.RationalRelative
