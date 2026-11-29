# Polynomial-pair lemma

- In `PolynomialPair/Ultrapower.lean`, `exists_generic_ultrafilter` and
  `coordinate_independent` give two algebraically independent images.
  `exists_ultrapower_ringHom` applies Theorem A, and `exists_power_correction`
  clears the rational scalar to obtain a multiplicative correction with values in
  the original target field.
- In `PolynomialPair/Descent.lean`, `exists_relation_pow` gives a uniform relation
  for powered pairs. `exists_finite_zpow_scalings` handles both signs of the exponent
  by polynomial reversal and specialization at zero, bounding the correction on
  nonconstant units.
- In `PolynomialPair.lean`, `exists_ringHom_pow_eq_of_polynomial_relation_finite_range`
  descends the embedding and bounds the image of the correction on constants by
  multiplying a fixed nonconstant unit by each constant unit. This gives the torsion
  character in `exists_ringHom_pow_eq_of_polynomial_relation`.
- In the same file, `exists_surjective_ringHom_pow_eq_of_polynomial_relation` uses
  the finite image and bounded cokernel to put every `N`th power in the field
  range for a common `N > 0`. `mem_of_forall_pow_mem` recovers each element by
  interpolation.
