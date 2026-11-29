# Rational relative reconstruction under unit-equation finiteness

`MilnorKQ.rationalRelative` applies to characteristic-zero fields `K` and `L` of transcendence
degree one over relatively algebraically closed subfields `k` and `l`, respectively. Let `I ≤ kˣ`
and `J ≤ lˣ` satisfy `UnitEquationFiniteness I` and `UnitEquationFiniteness J`, and view them in the
ambient fields via `inField`. Each graded ℚ-algebra isomorphism between the corresponding relative
rational Milnor rings has a unique realization by a field isomorphism and a nonzero rational degree
scale. The field isomorphism transports the ambient saturations. Its action on the original relative
rings is expressed on actual units by `MilnorKQ.UnitFormula`. After identifying the rings with their
saturated presentations, `MilnorKQ.saturatedSquare` gives the equality of algebra maps with the
degree-scaled field map.

`MilnorKRel.integral_relative` combines this result with the two-place upgrade.
Under the same field and `UnitEquationFiniteness` hypotheses, assume that `L` has two distinct
normalized discrete valuations trivial on `l` (`TwoPlaces l L`). Relative
algebraic closedness puts the target saturation in the base units. A graded
integral isomorphism then comes from a unique field isomorphism transporting the
actual subgroups and a unique degree sign. These results are outside the blueprint.

## The finiteness hypothesis

In the namespace `MilnorAlgDep.Kronecker.RationalRelative`, `Rad k I` is the
saturation of the image of `I` in the units of an algebraic closure of `k`.
Write this group as `B`. The predicate `UnitEquationFiniteness I` has two clauses.

1. `Binary B` requires finitely many solutions in `B × B` to `a u + b v = 1`
   for every choice of nonzero coefficients in the algebraic closure.
2. For some natural number `p > 1`, `Sparse B p` requires finitely many
   indices `n` where a fixed finite sum of terms
   `cⱼ uⱼ (p^iⱼ (1-p)^hⱼ)^n`, with independently varying `uⱼ ∈ B`, vanishes
   with at least one nonzero coefficient after collecting identical exponent
   pairs. The finiteness is on the indices.

`unitEquationFiniteness_of_torsion` proves `UnitEquationFiniteness` for a torsion subgroup in
characteristic zero, using Lang's theorem on plane curves for the binary test and an estimate for
the weights `3^i 2^h` for the sparse test. Thus `rationalRelative` specializes to torsion
denominators under its field and base hypotheses. The broader `MilnorKQ.rationalTorsion` covers any
two characteristic-zero fields of positive absolute transcendence degree and torsion denominators.
It follows directly from `MilnorKQ.existsUnique_eq_degScale_comp_map_charZero` by the rational
projection equivalences.

`unitEquationFiniteness_of_stable` proves that `Stable (Rad k I)` implies `UnitEquationFiniteness I`
in characteristic zero. The predicate `Stable` asks for finiteness of nondegenerate normalized unit
equations in every saturated enlargement by finitely many units. For finite-rank denominators, the
implication to `Stable` uses Evertse–Schlickewei–Schmidt, Theorem 1.1, on finite Cartesian powers of
the enlargements. This implication is a written argument, not formalized. The general finite-rank
corollary therefore has an external arithmetic input.
[Evertse–Schlickewei–Schmidt, *Annals of Mathematics* 155 (2002), 807–836](https://annals.math.princeton.edu/2002/155-3/p04)

## Files and proof map

Names in the table belong to `MilnorAlgDep.Kronecker.RationalRelative` unless
qualified otherwise. The proof reuses the absolute geometry of horizontal
points and the polynomial-pair method. The local quotients here also divide
out the denominator. Constant comparison uses cosets of its saturation,
and descent first yields an embedding between the bases. The smaller-base
branch uses the higher-dimensional reconstruction theorems when either base
has a transcendental direction over its denominator-generated subfield.
[Relative notes](../../../../notes/relative-general.md) · [Absolute proof](../../../../notes/rational-general.md)

- `UnitEquations.lean`. `Rad`, `Binary`, `Sparse`, `UnitEquationFiniteness`, `Stable`,
  `unitEquationFiniteness_of_stable`, `unitEquationFiniteness_of_torsion`
- `SmallerBase.lean`. `smaller_base` uses the relative Theorems C and D when the target base has
  an extra direction
- `Residue.lean`. `relative_residue_exact` and `Residue.determinant` give the relative residue
  sequence and its Steinberg pairing
- `Correspondence.lean`. `correspondence` recovers the constants and horizontal points from the
  local characters. `HorizontalMatches` packages the correspondence and `fibre` recovers the
  residue class
- `PhaseRelation.lean`. `relation_of_matches` constructs a polynomial relation for unit-pair
  cosets with a nonzero specialization at every vertical line
- `Scales.lean`. `scales` proves algebraic independence of the complementary exponential germs
  over `phaseField`
- `Constants.lean`. `descend` applies Theorem A in the ultrapower, bounds the correction classes,
  and descends to the actual target base
- `Evaluation.lean`, `Specialization.lean`. `evaluate`, `matched_sample_exists` specialize at
  matched points over distinct parameter values
- `PowerPair.lean`, `PencilLift.lean`. `power_pair`, `lift_pencils` lift complementary pairs and
  use one evaluation for a parameter and its constant translate
- `Glue.lean`. `glue_embedding` proves addition and multiplication from the lifts and translations
- `Theorem.lean`. `MilnorKQ.rationalRelative` uses the smaller-base branch or glues in both
  directions. The file also proves `MilnorKQ.saturatedSquare`, `MilnorKQ.rationalTorsion`, and
  `MilnorKRel.integral_relative`
