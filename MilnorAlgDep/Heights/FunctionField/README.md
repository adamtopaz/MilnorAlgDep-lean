# Global function fields from the pole-degree height

Let `K/k` and `L/l` be function fields of one variable (`TauCeti.IsFunctionField`), with
`k` and `l` finite and exact (`IsIntegrallyClosedIn k K` and `IsIntegrallyClosedIn l L`).
Exactness means that every element algebraic over the base field belongs to its image.
The height `poleHeight` of a unit class is the degree of the pole divisor of any
representative, weighted by residue degrees over the exact constant field.
`PG k K` is `Kˣ ⧸ constUnits k K`, where `constUnits` is the image of `kˣ` in `Kˣ`.
For any subgroups `H ≤ constUnits k K` and `J ≤ constUnits l L`, the same height is defined on
`Kˣ ⧸ H` and `Lˣ ⧸ J`.

`Scales` compares the heights by the given real factor on every class. An `Action` is
a place bijection paired with an integer unit, and `Orders` says that the bijection matches
the class orders after multiplication by that common sign.
`Heights.Induces` records subgroup correspondence and equality with the signed ring map.

- **F1.** If `u : PG k K ≃* PG l L` scales the height by a positive real factor `c`, then
  `c = 1` and the constant fields have equal sizes and the function fields equal genera.
  There is a unique place bijection with one common sign matching the normalized orders
  of every class, and matched places have equal degrees. See `places_of_height` and
  `places_of_height_preserving` for the scale-one hypothesis.
- **F2.** If `φ : MilnorKRel H ≃+* MilnorKRel J` is graded and its degree-one map scales the
  height by a positive real factor `c`, then `c = 1`. There is a unique pair consisting
  of a field isomorphism carrying `H` onto `J` and a grading sign `s ∈ {1, −1}`.
  The pair induces `φ` on the entire integral ring, acting by the field map times
  `s^n` in degree `n`. See `reconstruction` and `reconstruction_height_preserving`.
  Given such a field isomorphism and either sign, `inducing_isometry` constructs the
  graded ring isomorphism and proves that it preserves height in degree one.

With the same field hypotheses, `full_reconstruction` takes the quotients by all constants,
and `reconstruction_absolute` takes the absolute integral Milnor rings.
`height_preserving_full_constants_iff` characterizes the existence of a height-preserving
graded isomorphism modulo all constants by the existence of a field isomorphism.
`ratFunc_no_scales_of_card_ne` rules out a positive pole-height similarity of the
full-constant unit quotients of rational function fields over finite fields of different
sizes, for example over fields of sizes `q` and `q²`.

F1 and F2 are numbered in the [proof notes](../../../notes/heights-function-fields.md).
Lean names below belong to `MilnorAlgDep.Heights.FunctionField` unless otherwise qualified.

## Modules and proof map

- `Defs.lean` — Defines `PG`, `poleHeight`, `Scales`, `Orders` and projective line incidence.
  `poleHeight_mk` computes height on any representative.
- `Lattice.lean` — `lattice` embeds the full-constant classes as principal divisors in the
  degree-zero lattice. `lattice_index` computes the index over a finite base. `realification`
  uses principal multiples of two-place divisors to span the real zero-sum space.
- `Places.lean` — `mass_logVector` from the lattice identifies height with mass. `extend_mass`
  extends the identity to the real space, and `scaled_places` gives the unique signed order
  match with proportional degrees.
- `Counts.lean` — `sections_equiv` identifies projective sections along the order match.
  `sections_card` and `count_tail` lead to `count_invariants` for constant sizes, genera and
  matched degrees.
- `StageI.lean` — `places_of_height` combines the signed order match with the counts and forces
  scale one. This module is independent of integral Milnor reconstruction.
- `Evaluation.lean` — `ker_evalAt` describes the kernel at a second place. `evalAt_surjective`
  uses high-degree Riemann–Roch, and `large_auxiliary` supplies places meeting the bound.
- `IntegralDefs.lean` — `FirstUnits` records the transport of principal-unit images in degree
  one.
- `Lines.lean` — `firstUnits_of_orders` gives that transport. `simple_pole` and
  `sampled_translates` recover affine relations, and `lines_of_translates` recovers projective
  incidence.
- `ProjectiveLift.lean` — `affine_chart_lift` and `semilinear_lift` lift the incidence map, with
  `[1]` as the origin in both charts. `field_of_lines` recovers multiplication and uniqueness.
- `Relative.lean` — `constUnits_eq_mu` identifies exact finite constant units with torsion.
  `field_constants` restricts a field isomorphism to the constants. `two_place_factor` and
  `no_twist` handle the smaller quotients.
- `Main.lean` — `signed_lines` orients the degree-one map. `full_reconstruction` recovers the
  field map and sign, and `reconstruction` lifts back to the given subgroups.
  `inducing_isometry` uses divisor transport for the converse.

## Arithmetic inputs

The following modules are in `TauCeti.FieldTheory.FunctionField`. The Lean declarations are
in the `TauCeti` namespace.

- `RiemannRoch.Genus` — `exists_forall_dim_eq_degree_add_one_sub_genus` gives a uniform
  high-degree Riemann–Roch equality over exact constants for the counts.
- `Consequences.HighDegree` —
  `Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree` gives the integer
  bound for evaluation.
- `RiemannRoch.ClassNumber` — `Divisor.finite_ker_degreeClass` gives finiteness of the
  degree-zero divisor class group over a finite base.
- `Place.BoundedDegree` — `Place.finite_setOf_degree_le` gives bounded-degree finiteness over a
  finite base.
- `Place.Approximation` — `Place.exists_ord_eq_one_and_forall_mem_ord_eq_zero` distinguishes
  places. `Place.exists_forall_valuation_sub_lt_one` gives the two-place factorization.
- `Divisor.ProductFormula` — `Divisor.degree_principal` gives zero degree for principal
  divisors. `Divisor.degree_zeros_eq_degree_poles` gives invariance of pole degree under
  inversion.

The number-field and function-field proofs share `Heights.additive_similarity`
(`Geometry.lean`), `Heights.mass_on_span` (`SpanMass.lean`), `Heights.tame_first_units`
(`TameUnits.lean`) and `Heights.subgroups_match_finite` (`Relative.lean`).
