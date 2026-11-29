# Polynomial-pair lemma

- `PolynomialPair/Ultrapower.lean` constructs the generic ultrafilter and lifts
  the homomorphism to units of the ultrapowers. It verifies Theorem A and clears
  the denominator of the rational scalar to obtain a constant-valued correction.
- `PolynomialPair/Descent.lean` constructs a uniform relation for powered pairs
  by integrality. Polynomial reversal handles inverses, and specialization at zero
  bounds the possible correction factors for nonconstant units.
- `PolynomialPair.lean` descends the embedding, shows that the correction on
  constants has finite order, and proves surjectivity under the bounded-cokernel
  and finite-torsion hypotheses by interpolation.

All three modules pass direct Lean checks with warnings treated as errors. Both
theorems depend only on `propext`, `Classical.choice`, and `Quot.sound`.
There are no placeholders. Root imports were regenerated with `scripts/mk-root.sh`.
The full Lake build remains to be run where the online Tau Ceti pin check can pass.
