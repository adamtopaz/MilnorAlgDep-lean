module

public import MilnorAlgDep.Kronecker.Rational.CurveInterfaces
public import MilnorAlgDep.Kronecker.Rational.FunctionField
public import MilnorAlgDep.Kronecker.Rational.Theorem

/-!
# Fibre correspondence and specialization along places

Lemmas 1 and 6 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

open Filter TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Lemma 1 of `notes/rational-curves.md` (WP1). A graded isomorphism induces
the place and constant correspondence with its residue identity. -/
theorem horizontal_of_graded [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Horizontal (k := k) (l := l) (MilnorKQ.degOneEquiv φ hφ)) := by
  sorry

/-- Lemma 1 of `notes/rational-curves.md` in the inverse direction (WP0, from WP1's
`horizontal_of_graded` applied to the graded inverse). -/
theorem horizontal_of_graded_symm [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Horizontal (k := l) (l := k) (MilnorKQ.degOneEquiv φ hφ).symm) :=
  horizontal_of_graded hL hK el ek φ.symm hφ.symm

/-- Lemma 6 of `notes/rational-curves.md` (WP1). Evaluation at distinct places
induces a field embedding into the ultrapower over the diagonal constants. -/
theorem specialize_injective_places (hL : IsFunctionField l L) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (P : ℕ → Place l L) (hP : Function.Injective P)
    (i : l →+* D) (j : ∀ n, (P n).ResidueField →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (P n).ResidueField) = i) :
    ∃ S : L →+* Ω U, (∀ z : L, S z = ((fun n ↦ j n (value (P n) z)) : Ω U)) ∧
      S.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by
  sorry

end MilnorAlgDep.Kronecker.RationalCurve
