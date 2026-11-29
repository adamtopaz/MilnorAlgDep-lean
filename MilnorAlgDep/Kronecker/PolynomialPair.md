# Polynomial-pair lemma

- Step 1 is checked in `PolynomialPair/Ultrapower.lean`: finite fibres, infinite image,
  and a generic ultrafilter.
- Step 2 is checked in the same module: the constant embedding, relative algebraic
  closure of its image, and the induced homomorphism on units.
- Step 3 is checked in the same module: the constant-germ criterion, the lifted
  polynomial relation, the generic independent pair, and the application of Theorem A.
- Step 4 is checked in the same module: clearing the rational scalar gives a
  multiplicative correction with values in the original target field.
- The polynomial algebra for step 5 checks in `PolynomialPair/Descent.lean`: uniform
  relations for powers and inverses, and finite scaling factors by specialization at zero.
- The main theorem checks in `PolynomialPair.lean`. Multiplying a fixed nonconstant
  unit by powers of a constant shows that the correction on constants is torsion.
- Next: prove the optional surjectivity statement and check the axioms.
- The online pin check failed in this offline worktree. Direct Lean checks use the
  prebuilt Mathlib and project modules.
