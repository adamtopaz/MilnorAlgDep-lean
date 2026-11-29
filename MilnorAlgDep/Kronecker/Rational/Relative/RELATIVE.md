# Relative reconstruction interface status

Package I baseline for [the written proofs](../../../../notes/relative-general.md)
and [the formalization plan](../../../../notes/relative-general-plan.md).
The file prefixes `Integral` and `Line` stand for `Kronecker/Integral/Relative`
and `Kronecker/RelativeLine`, respectively, under `MilnorAlgDep`. Unprefixed
files are in this directory. This table records the handoff from package I.

| Statement | File | Part of the notes | Package | Status |
|---|---|---|---|---|
| `onePlaceSign` | `Integral/TwoPlaces.lean` | Part C (The scale) | U | `sorry` |
| `killTwist` | `Integral/TwoPlaces.lean` | Part C (Twist) | U | `sorry` |
| `twoPlaceUpgrade` | `Integral/TwoPlaces.lean` | Part C | U | `sorry` |
| `torsionIntegral` | `Integral/CharZero.lean` | Part C (Applications) | A | `sorry` |
| `absoluteIntegral` | `Integral/CharZero.lean` | Part C (Applications) | A | `sorry` |
| `lineDegreeOne` | `Line/Factors.lean` | Part A (The product in degree two) | F | `sorry` |
| `lineDegreeTwo` | `Line/DegreeTwo.lean` | Part A (The product in degree two) | F | `sorry` |
| `permuteFactors` | `Line/Permutation.lean` | Part A (The product in degree two) | J | `sorry` |
| `valuedLine` | `Line/Valued.lean` | Part A (Valued line) | J | `sorry` |
| `visibleLine` | `Line/Valued.lean` | Part A (Valued line) | J | `sorry` |
| `residueExact` | `Residue.lean` | Part B1 | L | `sorry` |
| `fibre` | `Correspondence.lean` | Part B1 | L | `sorry` |
| `correspondence` | `Correspondence.lean` | Part B1 | L | `sorry` |
| `smallerBase` | `SmallerBase.lean` | Part B1 | L | `sorry` |
| `P_of_stable` | `UnitEquations.lean` | Part B (Arithmetic inputs for P) | E | `sorry` |
| `P_torsion` | `UnitEquations.lean` | Part B (Arithmetic inputs for P) | E | `sorry` |
| `scales` | `Scales.lean` | Parts B2–B4 | E | `sorry` |
| `relationOfMatches` | `PhaseRelation.lean` | Parts B2–B4 | C | `sorry` |
| `descend` | `Constants.lean` | Part B5 | C | `sorry` |
| `evaluate` | `Evaluation.lean` | Parts B6–B9 | S | `sorry` |
| `sampleExists` | `Specialization.lean` | Parts B6–B9 | S | `sorry` |
| `powerPair` | `PowerPair.lean` | Parts B6–B9 | S | `sorry` |
| `liftPencils` | `PencilLift.lean` | Parts B6–B9 | S | `sorry` |
| `glueEmbedding` | `Glue.lean` | Parts B10–B11 | G | `sorry` |
| `rationalRelative` | `Theorem.lean` | Part B | G | `sorry` |
| `saturatedSquare` | `Theorem.lean` | Parts B10–B11 | G | `sorry` |
| `rationalTorsion` | `Theorem.lean` | Part B (Torsion application) | G | `sorry` |
