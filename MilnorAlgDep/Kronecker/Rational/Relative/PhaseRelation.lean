module

public import MilnorAlgDep.Kronecker.Rational.Relative.Correspondence
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# A uniform polynomial for the constant action

The simultaneous fibre tests in Parts B2–B4 of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalRelative

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

/-- One polynomial over the target base with no identically zero vertical
specialization, vanishing on suitable representatives of each transported sum-one
pair. See Parts B2–B5 of `notes/relative-general.md`. -/
def Relation (I : Subgroup kˣ) (J : Subgroup lˣ) (α : VOf I ≃ₗ[ℚ] VOf J) : Prop :=
  let D := AlgebraicClosure l
  let i := algebraMap l D
  ∃ F : MvPolynomial (Fin 2) l, F ≠ 0 ∧
    (∀ z : D, ∃ w : D, MvPolynomial.eval₂ i ![z, w] F ≠ 0) ∧
    ∀ x y : kˣ, (x : k) + y = 1 → ∃ a b : Dˣ,
      cl (inField D J) (a : D) = basePush J D (α (cl I (x : k))) ∧
      cl (inField D J) (b : D) = basePush J D (α (cl I (y : k))) ∧
      MvPolynomial.eval₂ i ![(a : D), (b : D)] F = 0

/-- Use simultaneous evaluations at matched horizontal fibres to produce one
polynomial relation for the transported complementary pairs of constants.
See Parts B2–B4 of `notes/relative-general.md`. Proof package C. -/
theorem relationOfMatches [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1) (hl : IsIntegrallyClosedIn l L)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (C : Matches I J ψ) :
    Relation I J C.α := by sorry

end MilnorAlgDep.Kronecker.RationalRelative
