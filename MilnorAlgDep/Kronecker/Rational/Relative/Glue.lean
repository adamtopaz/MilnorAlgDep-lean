module

public import MilnorAlgDep.Kronecker.Rational.Relative.Residue

/-!
# Gluing the pencil lifts

Additivity and multiplicativity in Parts B10–B11 of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

/-- The class formulas and compatibility with translation by constants imply that
the pencil lifts assemble to a field embedding.
See Parts B10–B11 of `notes/relative-general.md`. Proof package G. -/
theorem glueEmbedding [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (el : IsIntegrallyClosedIn l L) (w : K) (hw : Transcendental k w)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (s : ℚˣ) (σ : k →+* l) (T : K → L)
    (hc : ∀ c : k, T (algebraMap k K c) = algebraMap l L (σ c))
    (hu : ∀ x : Kˣ, T (x : K) ≠ 0 ∧ ψ (cl (inField K I) (x : K)) =
      (s : ℚ) • cl (inField L J) (T x))
    (htr : ∀ x : K, Transcendental k x → Transcendental l (T x))
    (hk : IsIntegrallyClosedIn k K)
    (ht : ∀ (x : K) (c : k), T (x + algebraMap k K c) = T x + algebraMap l L (σ c)) :
    ∃ τ : K →+* L, ∀ x, τ x = T x := by sorry

end MilnorAlgDep.Kronecker.RationalRelative
