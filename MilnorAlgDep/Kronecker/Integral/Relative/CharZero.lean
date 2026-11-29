module

public import MilnorAlgDep.Kronecker.Integral.Relative.TwoPlaces
public import MilnorAlgDep.Kronecker.Rational.General.CharZero

/-!
# Integral applications in characteristic zero

The absolute and torsion classifications from Part C of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep

variable {K L : Type*} [Field K] [Field L]

namespace MilnorKRel

variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- A graded integral isomorphism modulo torsion comes from a unique signed field
isomorphism transporting the actual subgroups, given two target places.
See Part C (Application without finite generation) of `notes/relative-general.md`.
Proof package A. -/
theorem torsionIntegral [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (hH : H ≤ CommGroup.torsion Kˣ)
    (hH' : H' ≤ CommGroup.torsion Lˣ) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) :
    ∃! p : {τ : K ≃+* L // H'.comap (onUnits τ) = H} × Bool,
      φ = if p.2 then (MilnorKRel.mapEquiv p.1.val p.1.property).trans (MilnorKRel.negDeg H')
          else MilnorKRel.mapEquiv p.1.val p.1.property := by sorry

end MilnorKRel

namespace MilnorK

open MilnorKRel (TwoPlaces)

/-- A graded absolute integral isomorphism comes from a unique signed field
isomorphism, given two target places.
See Part C (Application without finite generation) of `notes/relative-general.md`.
Proof package A. -/
theorem absoluteIntegral [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (φ : MilnorK K ≃+* MilnorK L) (hφ : MilnorK.IsGraded φ.toRingHom) :
    ∃! p : (K ≃+* L) × Bool, φ = if p.2 then (MilnorK.mapEquiv p.1).trans (MilnorK.negDeg L)
        else MilnorK.mapEquiv p.1 := by sorry

-- Check the transcendence-degree-one specialization without a finite-type assumption.
example [CharZero K] [CharZero L] (dK : Algebra.trdeg ℚ K = 1)
    (dL : Algebra.trdeg ℚ L = 1) (places : MilnorKRel.TwoPlaces ℚ L)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded φ.toRingHom) :
    ∃! p : (K ≃+* L) × Bool, φ = if p.2 then (mapEquiv p.1).trans (negDeg L)
        else mapEquiv p.1 := by
  apply absoluteIntegral _ _ places φ hφ
  · intro hK
    have h := trdeg_eq_zero_iff.mpr hK
    rw [dK] at h
    exact one_ne_zero h
  · intro hL
    have h := trdeg_eq_zero_iff.mpr hL
    rw [dL] at h
    exact one_ne_zero h

end MilnorK

end MilnorAlgDep
