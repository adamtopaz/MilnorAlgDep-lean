# Counterexample on the rational line modulo valuation units

Let `k` be an algebraically closed field of characteristic zero, let `O` be a
proper valuation subring of `k`, and let `J = lineGroup O.unitGroup` be the
image of its unit group in `(RatFunc k)ˣ`.
`MilnorAlgDep.Kronecker.RelativeLine.valuedLine` constructs a graded
automorphism of `MilnorKRel J` that differs from every field automorphism
transporting `J`, with either degree sign. Its graded rationalization admits
no `MilnorKQ.Formula` on actual units for any field automorphism and any
nonzero rational scalar. This construction is outside the blueprint.

`MilnorAlgDep.Kronecker.RelativeLine.visible_line` shows that for any
horizontal point of the line, the rational unit space of its residue field
modulo the image of `O.unitGroup` is nonzero. The proof embeds the base units
by reduction and uses an element of strictly positive order in `k`. The
horizontal point at zero gives a dimension-two valuation flag for the pair.
Thus even visibility at every horizontal place, and in particular the
dimension-at-least-two flag test for the pair, is insufficient to recover
all graded relative isomorphisms from field maps and degree scales.

## Proof map

- `Factors.lean`. `line_degree_one` splits unit classes into the constant quotient and the
  finitely supported affine orders using factorization.
- `DegreeTwo.lean`. `line_degree_two` splits degree two into the constant summand and the
  factor–constant products, assuming the denominator contains minus one. Direct
  leading-coefficient specialization and affine residues detect the summands. The residue
  coordinate negates the library tame symbol in additive notation.
- `Permutation.lean`. `permute_factors` uses a permutation whose secant ratios belong to the
  denominator. The coordinate permutations commute with products of arbitrary degree-one vectors,
  so all Steinberg pairs survive.
- `Valued.lean`. Translation on twice the maximal ideal fixes one and two, moves zero, and
  preserves the value of each difference. `valuedLine` uses logarithmic differentials at those
  three labels to exclude the field formula, including for automorphisms acting on the
  coefficients. `visible_line` supplies the visibility assertion.

[Notes, Part A](../../../notes/relative-general.md#part-a-automorphisms-of-the-split-rational-line)
