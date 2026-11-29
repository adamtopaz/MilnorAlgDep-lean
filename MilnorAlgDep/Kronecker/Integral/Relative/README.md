# Integral upgrade from two places

`MilnorKRel.twoPlaceUpgrade` applies over any fields to a graded integral
relative Milnor ring isomorphism with a rational degree-one formula on actual
units for a field isomorphism and a nonzero rational scale. It assumes that the
target denominator's saturation lies in the units of a target subfield `l`
and that the target satisfies `MilnorKRel.TwoPlaces l L`. The two valuations
are trivial on `l`, surject onto `ℤᵐ⁰`, and have distinct valuation rings.
The field isomorphism transports the actual denominators, the scale is a
sign, and the integral ring isomorphism is the field map followed by that
degree sign.

`MilnorK.absoluteIntegral` and `MilnorKRel.torsionIntegral` supply the
rational formula from the absolute rational classification. Both fields have
characteristic zero, the source has positive transcendence degree over ℚ, and the target
satisfies `TwoPlaces ℚ L`. That hypothesis gives positive target transcendence degree by
`MilnorKRel.nonalgebraic_of_places`. In the torsion version both denominators are
subgroups of the roots of unity. The two theorems classify graded integral
isomorphisms by a unique field isomorphism and a unique degree sign, with
actual subgroup transport in the torsion version.

- `MilnorK.exists_eq_mapEquiv_or_of_twoPlaces` gives the existence form.
- `MilnorK.isGraded_iff_exists_eq_mapEquiv_or_of_twoPlaces` characterizes
  gradedness of an absolute ring isomorphism under the same field and place
  assumptions.
- `MilnorKRel.twoPlaces_ratFunc` proves the place hypothesis for the rational
  function field over any field using zero and infinity. The specialization
  `MilnorKRel.twoPlaces_ratFunc_rat` uses the canonical rational algebra
  structure required by `absoluteIntegral`.
- `MilnorKRel.integral_relative` combines the upgrade with rational
  reconstruction under unit-equation finiteness. [Statement and arithmetic
  hypotheses](../../Rational/Relative/README.md)

These results are outside the blueprint.

## Files and proof map

- `Formula.lean`. `MilnorKQ.UnitFormula` compares rational classes of actual units before any
  subgroup
  transport. `MilnorKQ.Realizes` also records transport of the saturations.
- `TwoPlaces.lean`. `MilnorKRel.one_place_sign` uses a surjective order on integral classes.
  `MilnorKRel.kill_twist` uses a relative tame symbol at order one and then two-place
  approximation on principal units. `MilnorKRel.twoPlaceUpgrade` recovers actual subgroup
  transport by comparing kernels.
- `CharZero.lean`. Rational projection removes the torsion denominators, and triviality on ℚ
  extends to the algebraic constants. The absolute theorem specializes the torsion theorem at the
  trivial subgroups.

[Notes, Part C](../../../../notes/relative-general.md#part-c-a-conditional-integral-upgrade)
