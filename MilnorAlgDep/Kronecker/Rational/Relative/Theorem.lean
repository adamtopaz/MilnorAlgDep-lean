module

public import MilnorAlgDep.Kronecker.Rational.General.CharZero
public import MilnorAlgDep.Kronecker.Rational.Relative.SmallerBase
public import MilnorAlgDep.Kronecker.Rational.Relative.Constants
public import MilnorAlgDep.Kronecker.Rational.Relative.PencilLift
public import MilnorAlgDep.Kronecker.Rational.Relative.Glue

/-!
# Rational relative reconstruction

The graded classification under the two finiteness tests in Part B of
`notes/relative-general.md`, and the torsion classification for positive absolute
transcendence degree.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.MilnorKQ

open Kronecker.RationalRelative (P)

variable {K L : Type*} [Field K] [Field L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- Under the two finiteness tests a graded rational isomorphism in relative
transcendence degree one is realized by a unique field-and-scale pair.
See Part B of `notes/relative-general.md`. Proof package G. -/
theorem rationalRelative [CharZero K] [CharZero L] (k : Subfield K) (l : Subfield L)
    (hk : IsIntegrallyClosedIn k K) (hl : IsIntegrallyClosedIn l L)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1)
    (I : Subgroup kˣ) (J : Subgroup lˣ) (hI : P I) (hJ : P J)
    (φ : MilnorKQ (inField K I) ≃ₐ[ℚ] MilnorKQ (inField L J))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    ∃! pair : (K ≃+* L) × ℚˣ, Realizes φ pair.1 pair.2 := by sorry

/-- Realization on actual units gives the graded algebra formula after identifying
each denominator with its saturation.
See Parts B10–B11 of `notes/relative-general.md`. Proof package G. -/
theorem saturatedSquare (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : MilnorKQ.IsGraded φ.toAlgHom)
    (τ : K ≃+* L) (r : ℚˣ) (h : Realizes φ τ r) :
    (MilnorKQ.satEquiv H').toAlgHom.comp φ.toAlgHom =
      (MilnorKQ.degScale (Subgroup.sat H') (r : ℚ)).comp
        ((MilnorKQ.map (τ : K →+* L) h.1.ge).comp (MilnorKQ.satEquiv H).toAlgHom) := by sorry

/-- For torsion denominators and positive absolute transcendence degree, every
graded rational isomorphism is realized by a unique field-and-scale pair.
See Part B (Torsion application) of `notes/relative-general.md`. Proof package G. -/
theorem rationalTorsion [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (hI : H ≤ CommGroup.torsion Kˣ) (hJ : H' ≤ CommGroup.torsion Lˣ)
    (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    ∃! pair : (K ≃+* L) × ℚˣ, Realizes φ pair.1 pair.2 := by sorry

end MilnorAlgDep.MilnorKQ
