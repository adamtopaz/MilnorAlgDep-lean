module

public import MilnorAlgDep.Kronecker.Rational.Relative.Correspondence
public import MilnorAlgDep.Kronecker.Rational.Relative.Evaluation

/-!
# Sampling matched fibres

Choose horizontal branches over distinct base values as in Parts B6–B9 of
`notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalRelative

open Filter
open RationalGeneral (Point κ G Over value)

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

variable [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
variable (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J))

/-- Target points matching a sequence of source fibres, with residue embeddings and the
resulting field evaluation into the ultrapower that is diagonal on constants. See
Parts B6–B9 of `notes/relative-general.md`. -/
structure Sample (f : K) (e : ℕ → k) (C : Matches I J ψ) (U : Ultrafilter ℕ) where
  p : ℕ → Point l L
  over (n) : Over (C.π (p n)) f (e n)
  j (n) : κ (p n) →ₐ[l] AlgebraicClosure l
  E : L →+* (U : Filter ℕ).Germ (AlgebraicClosure l)
  evalAt (z : L) :
    E z = ((fun n ↦ j n (value (p n) z)) : (U : Filter ℕ).Germ (AlgebraicClosure l))
  const_E : E.comp (algebraMap l L) =
    (PolynomialPair.constHom U (AlgebraicClosure l)).comp (algebraMap l (AlgebraicClosure l))

/-- A transcendental parameter sampled at distinct base values gives a sequence of
matched fibres carrying an ultrapower evaluation of the target field.
See Parts B6–B9 of `notes/relative-general.md`. Proof package S. -/
theorem sampleExists (C : Matches I J ψ) (dK : Algebra.trdeg k K = 1)
    (dL : Algebra.trdeg l L = 1) (f : K) (hf : Transcendental k f)
    (e : ℕ → k) (he : Function.Injective e) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (Sample I J ψ f e C U) := by sorry

end MilnorAlgDep.Kronecker.RationalRelative
