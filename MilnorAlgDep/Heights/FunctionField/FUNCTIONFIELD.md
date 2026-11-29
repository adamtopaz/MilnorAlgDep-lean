# Function-field reconstruction interfaces

FF0 baseline for [the proof notes](../../../notes/heights-function-fields.md) and the
[formalization plan](../../../notes/heights-function-fields-plan.md). The package column
gives the proof owner for each planned theorem. FF0 supplies the definitions.
Paths are relative to this directory. Names are in `MilnorAlgDep.Heights.FunctionField`
unless prefixed with `Heights.`.

| Statement | File | Proof notes | Package | Status |
| --- | --- | --- | --- | --- |
| `PG` | `Defs.lean` | Stage I, Lemma 1 | FF0 | Defined |
| `poleHeight` | `Defs.lean` | Stage I, Lemma 1 | FF0 | Defined |
| `poleHeight_mk` | `Defs.lean` | Stage I, Lemma 1 | FF1 | Proved |
| `poleHeight_eq_finrank` | `Defs.lean` | Stage I, Lemma 1 | FF1 | Proved |
| `poleHeight_tower` | `Defs.lean` | Stage I, Lemma 1 | FF1 | Proved |
| `ordClass` | `Defs.lean` | Stage I, Lemmas 1 and 4 | FF0 | Defined |
| `ordClass_mk` | `Defs.lean` | Stage I, Lemma 1 | FF1 | Proved |
| `Action` | `Defs.lean` | Stage I, Lemma 4 | FF0 | Defined |
| `Orders` | `Defs.lean` | Stage I, Lemma 4 | FF0 | Defined |
| `Scales` | `Defs.lean` | Stage I, Lemma 4 and Stage II, Lemma 6 | FF0 | Defined |
| `PrincipalMultiples` | `Lattice.lean` | Stage I, Lemmas 2–3 | FF0 | Defined |
| `principalMultiples` | `Lattice.lean` | Stage I, Lemma 2 | FF1 | `sorry` |
| `divMap` | `Lattice.lean` | Stage I, Lemma 2 | FF0 | Defined |
| `divMap_mk` | `Lattice.lean` | Stage I, Lemma 2 | FF1 | Proved |
| `lattice` | `Lattice.lean` | Stage I, Lemma 2 | FF1 | `sorry` |
| `lattice_index` | `Lattice.lean` | Stage I, Lemma 2 | FF1 | `sorry` |
| `logVector` | `Lattice.lean` | Stage I, Lemma 3 | FF0 | Defined |
| `logVector_apply` | `Lattice.lean` | Stage I, Lemma 3 | FF1 | Proved |
| `mass_logVector` | `Lattice.lean` | Stage I, Lemma 3 | FF1 | `sorry` |
| `realification` | `Lattice.lean` | Stage I, Lemma 3 | FF1 | `sorry` |
| `extend_mass` | `Places.lean` | Stage I, Lemma 4 | FF2 | `sorry` |
| `scaled_places` | `Places.lean` | Stage I, Lemma 4 | FF2 | `sorry` |
| `sections` | `Counts.lean` | Stage I, Lemma 5 | FF0 | Defined |
| `projectivePoints` | `Counts.lean` | Stage I, Lemma 5 | FF0 | Defined |
| `projectivePoints_mk` | `Counts.lean` | Stage I, Lemma 5 | FF3 | Proved |
| `sectionPoints` | `Counts.lean` | Stage I, Lemma 5 | FF0 | Defined |
| `sections_card` | `Counts.lean` | Stage I, Lemma 5 | FF3 | `sorry` |
| `sections_equiv` | `Counts.lean` | Stage I, Lemma 5 | FF3 | `sorry` |
| `LargeRR` | `Counts.lean` | Stage I, Lemma 5 | FF0 | Defined |
| `count_tail` | `Counts.lean` | Stage I, Lemma 5 | FF3 | `sorry` |
| `count_invariants` | `Counts.lean` | Stage I, Lemma 5 | FF3 | `sorry` |
| `places_of_height` | `StageI.lean` | Stage I, Lemmas 4–5 | FF3 | `sorry` |
| `evalAt` | `Evaluation.lean` | Stage II, Lemma 9 | FF0 | Defined |
| `evalAt_apply` | `Evaluation.lean` | Stage II, Lemma 9 | FF4 | Proved |
| `ker_evalAt` | `Evaluation.lean` | Stage II, Lemma 9 | FF4 | `sorry` |
| `evalAt_surjective_of_dim` | `Evaluation.lean` | Stage II, Lemma 9 | FF4 | `sorry` |
| `evalAt_surjective` | `Evaluation.lean` | Stage II, Lemma 9 | FF4 | `sorry` |
| `large_auxiliary` | `Evaluation.lean` | Stage II, Lemma 9 | FF4 | `sorry` |
| `FirstUnits` | `IntegralDefs.lean` | Stage II, Lemma 7 | FF0 | Defined |
| `firstUnits_of_orders` | `Lines.lean` | Stage II, Lemma 7 | FF5 | `sorry` |
| `matching_residues` | `Lines.lean` | Stage II, Lemma 7 | FF5 | `sorry` |
| `AffinePair` | `Lines.lean` | Stage II, Lemmas 8 and 10 | FF0 | Defined |
| `Translates` | `Lines.lean` | Stage II, Lemma 10 | FF0 | Defined |
| `simple_pole` | `Lines.lean` | Stage II, Lemma 8 | FF5 | `sorry` |
| `sampled_translates` | `Lines.lean` | Stage II, Lemma 10 | FF5 | `sorry` |
| `lines_of_translates` | `Lines.lean` | Stage II, Lemma 11 | FF5 | `sorry` |
| `OnLine` | `Defs.lean` | Stage II, Lemma 11 | FF0 | Defined |
| `Lines` | `Defs.lean` | Stage II, Lemmas 11–12 | FF0 | Defined |
| `Represents` | `ProjectiveLift.lean` | Stage II, Lemma 12 | FF0 | Defined |
| `affine_chart_lift` | `ProjectiveLift.lean` | Stage II, Lemma 12 | FF6 | `sorry` |
| `semilinear_lift` | `ProjectiveLift.lean` | Stage II, Lemma 12 | FF6 | `sorry` |
| `field_of_lines` | `ProjectiveLift.lean` | Stage II, Lemma 12 | FF6 | `sorry` |
| `constUnits_eq_mu` | `Relative.lean` | Stage II, Lemmas 6 and 13 | FF7 | `sorry` |
| `two_place_factor` | `Relative.lean` | Stage II, Lemma 13 | FF7 | `sorry` |
| `no_twist` | `Relative.lean` | Stage II, Lemma 13 | FF7 | `sorry` |
| `field_constants` | `Relative.lean` | Stage II, Lemma 14 | FF7 | `sorry` |
| `signed_lines` | `Main.lean` | Stage II, Lemmas 6–11 | FF8 | `sorry` |
| `full_reconstruction` | `Main.lean` | Stage II, Lemmas 12 and 14 | FF8 | `sorry` |
| `reconstruction` | `Main.lean` | Stage II, Lemmas 6–14 | FF8 | `sorry` |
| `inducing_isometry` | `Main.lean` | Stage II, Lemma 14 | FF8 | `sorry` |
| `projective_mk_eq_iff` | `Counts.lean` | Stage I, Lemma 5 | FF0 | Proved |
| `section_mem_integers` | `Evaluation.lean` | Stage II, Lemma 9 | FF0 | Proved |
| `Heights.mass_on_span` | `../SpanMass.lean` | Stage I, Lemma 4 | FF2 | Proved |
| `Heights.subgroups_match_finite` | `../Relative.lean` | Stage II, Lemma 13 | FF7 | Proved |

The subgroup-image check and the scale-one checks for the bottom and full constant
subgroups are in `Main.lean`. The characteristic-two check is in `StageI.lean`.
