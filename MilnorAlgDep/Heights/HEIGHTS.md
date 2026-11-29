# Heights formalization status

W0 records the interfaces below at handoff. Lemma numbers refer to
[the proof notes](../../notes/heights.md). The Gaussian example is a separate package.
`logVector_mk` follows by definition from the construction of `logVector`, which uses
the W2 lemmas `coord_support_sum` and `coord_kernel`.

| Statement | File | Notes | Package | Status |
| --- | --- | --- | --- | --- |
| `extreme_iff` | `Geometry.lean` | Lemma 4 | W1 | `sorry` |
| `root_difference` | `Geometry.lean` | Lemma 5 | W1 | `sorry` |
| `maximal_stars` | `Geometry.lean` | Lemma 5 | W1 | `sorry` |
| `root_stars` | `Geometry.lean` | Lemma 5 | W1 | `sorry` |
| `similarity_smul` | `Geometry.lean` | Lemma 5 | W1 | `sorry` |
| `additive_similarity` | `Geometry.lean` | Lemma 5 | W1 | `sorry` |
| `abs_height_eq` | `Coordinates.lean` | Lemma 1 | W2 | `sorry` |
| `height_mk` | `Coordinates.lean` | Lemma 1 | W2 | `sorry` |
| `coord_support_sum` | `Coordinates.lean` | Lemma 1 | W2 | `sorry` |
| `finite_coord` | `Coordinates.lean` | Lemma 6 | W2 | `sorry` |
| `infinite_coord` | `Coordinates.lean` | Lemma 6 | W2 | `sorry` |
| `places_infinite` | `Coordinates.lean` | Lemma 6 | W2 | `sorry` |
| `principal_powers` | `Realification.lean` | Lemma 2 | W2 | `sorry` |
| `unit_kernel` | `Realification.lean` | Lemma 2 | W2 | `sorry` |
| `coord_kernel` | `Realification.lean` | Lemma 1 | W2 | `sorry` |
| `logVector_mk` | `Realification.lean` | Lemma 1 | W2 | Proved in W0 |
| `log_mass` | `Realification.lean` | Lemma 1 | W2 | `sorry` |
| `log_realification` | `Realification.lean` | Lemma 2 | W2 | `sorry` |
| `extend_similarity` | `Places.lean` | Lemma 3 | W3 | `sorry` |
| `places_of_height` | `Places.lean` | Lemma 6 | W3 | `sorry` |
| `matched_orders` | `Places.lean` | Lemma 6 | W3 | `sorry` |
| `prime_good` | `PrimePlaces.lean` | Lemma 7 | W5 | `sorry` |
| `split_down` | `PrimePlaces.lean` | Lemma 7 | W5 | `sorry` |
| `aligned_lifts` | `PrimePlaces.lean` | Lemma 10 | W5 | `sorry` |
| `prime_values` | `SplitPrimes.lean` | Lemma 7 | W4 | `sorry` |
| `infinite_split` | `SplitPrimes.lean` | Lemma 7 | W4 | `sorry` |
| `common_normal` | `SplitPrimes.lean` | Lemma 7 | W4 | `sorry` |
| `tame_first_units` | `TameUnits.lean` | Lemma 9 | W6 | `sorry` |
| `faithful_roots` | `Residues.lean` | Lemma 12 | W5 | `sorry` |
| `two_prime_CRT` | `Residues.lean` | Lemma 12 | W5 | `sorry` |
| `split_residue_CRT` | `Residues.lean` | Lemma 10 | W5 | `sorry` |
| `degree_norms` | `RationalInputs.lean` | Lemma 7 | W7 | `sorry` |
| `rational_primes` | `RationalInputs.lean` | Lemma 8 | W7 | `sorry` |
| `power_lift` | `PowerMap.lean` | Lemma 10 | W7 | `sorry` |
| `fixed_conjugate` | `Conjugacy.lean` | Lemma 10 | W7 | `sorry` |
| `translates_descend` | `Interpolation.lean` | Lemma 11 | W7 | `sorry` |
| `full_roots_in_normal` | `FullRoots.lean` | Lemma 11 | W7 | `sorry` |
| `quotient_roots` | `Relative.lean` | Lemma 12 | W8 | `sorry` |
| `subgroups_match` | `Relative.lean` | Lemma 12 | W8 | `sorry` |
| `relative_no_twist` | `Relative.lean` | Lemma 12 | W8 | `sorry` |
| `unique_inducing` | `Uniqueness.lean` | Lemma 13 | W8 | `sorry` |
| `reconstruction_in_normal` | `Main.lean` | Lemma 12 | W8 | `sorry` |
| `numberField_reconstruction` | `Main.lean` | Lemma 13 | W8 | `sorry` |
| `inducing_preserves` | `Main.lean` | Lemma 13 | W8 | `sorry` |
| `rational_square_zero` | `GaussianExample.lean` | Lemma 14 | Example | `sorry` |
| `gaussian_exchange` | `GaussianExample.lean` | Lemma 14 | Example | `sorry` |
