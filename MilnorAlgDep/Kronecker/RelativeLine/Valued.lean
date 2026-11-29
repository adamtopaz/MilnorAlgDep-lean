module

public import MilnorAlgDep.Kronecker.RelativeLine.Permutation
public import MilnorAlgDep.Kronecker.Rational.General.Interfaces

/-!
# The rational line modulo valuation units

The nongeometric automorphism and horizontal visibility in Part A of
`notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RelativeLine

open MilnorKQ (Formula)

variable {k : Type*} [Field k]

/-- A proper valuation subring of an algebraically closed characteristic-zero base
gives an integral counterexample whose rationalization admits no scaled unit
formula for any field automorphism and any nonzero rational scale.
See Part A (The valued-line counterexample) of `notes/relative-general.md`. Proof package J. -/
theorem valuedLine [IsAlgClosed k] [CharZero k] (O : ValuationSubring k) (hO : O ≠ ⊤) :
    let J := lineGroup O.unitGroup
    ∃ φ : MilnorKRel J ≃+* MilnorKRel J, MilnorKRel.IsGraded φ.toRingHom ∧
      (∀ (τ : RatFunc k ≃+* RatFunc k) (h : J.comap (onUnits τ) = J),
        φ ≠ MilnorKRel.mapEquiv τ h ∧ φ ≠ (MilnorKRel.mapEquiv τ h).trans (MilnorKRel.negDeg J)) ∧
      MilnorKQ.IsGraded (MilnorKRel.ratAlgEquiv φ).toAlgHom ∧
      ∀ (τ : RatFunc k ≃+* RatFunc k) (r : ℚˣ), ¬ Formula (MilnorKRel.ratAlgEquiv φ) τ r := by sorry

/-- Every horizontal point on the valued line has a nonzero rational relative
residue space.
See Part A (The valued-line counterexample) of `notes/relative-general.md`. Proof package J. -/
theorem visibleLine [CharZero k] [IsAlgClosed k] (O : ValuationSubring k) (hO : O ≠ ⊤)
    (p : Kronecker.RationalGeneral.Point k (RatFunc k)) :
    Nontrivial (VOf (inField (Kronecker.RationalGeneral.κ p) O.unitGroup)) := by sorry

-- The ball 2𝔪 omits both labels even if 2 itself has valuation less than one.
example [CharZero k] (O : ValuationSubring k) {z : k} (hz : O.valuation z < 1) :
    2 * z ≠ 1 ∧ 2 * z ≠ 2 := by
  have htwo : O.valuation (2 : k) ≤ 1 := by
    simpa only [one_add_one_eq_two, map_one, max_self] using O.valuation.map_add 1 1
  constructor
  · have hsmall : O.valuation ((2 : k) * z) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le htwo).trans_lt hz
    intro h
    simp only [h, map_one, lt_self_iff_false] at hsmall
  · intro h
    have hzOne : z = 1 := mul_left_cancel₀ two_ne_zero (h.trans (mul_one _).symm)
    simp only [hzOne, map_one, lt_self_iff_false] at hz

end MilnorAlgDep.Kronecker.RelativeLine
