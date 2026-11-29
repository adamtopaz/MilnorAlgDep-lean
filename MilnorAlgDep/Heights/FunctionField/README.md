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
  of every class, and matched places have equal degrees. `places_of_height` proves the factor
  is one. `places_of_height_preserving` assumes height preservation.
- **F2.** If `φ : MilnorKRel H ≃+* MilnorKRel J` is graded and its degree-one map scales the
  height by a positive real factor `c`, then `c = 1`. There is exactly one pair `(σ, s)` such
  that the field isomorphism `σ` carries `H` onto `J`, the sign `s` lies in `{1, −1}`, and `φ`
  acts in each degree `n` as `s^n` times the map induced by `σ`.
  See `reconstruction` and `reconstruction_height_preserving`.
  Given such a field isomorphism and either sign, `inducing_isometry` constructs the
  corresponding graded ring isomorphism and proves that it preserves height in degree one.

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
- `Places.lean` — `mass_logVector` identifies pole height with mass. In weighted divisor
  coordinates, `extend_mass` extends the given height-scaling group isomorphism to the real
  zero-sum spaces. `scaled_places` gives the unique signed order match with proportional degrees.
- `Counts.lean` — `sections_equiv` identifies projective sections along the signed order match.
  `sections_card` gives the projective section count for each divisor. For large multiples of a
  place, `count_invariants` uses eventual Riemann–Roch and applies `count_tail` to the equal
  geometric sums to recover the common constant-field size, the matched degrees and the genus.
- `StageI.lean` — `places_of_height` combines the signed order match with the counts and forces
  scale one. This module is independent of integral Milnor reconstruction.
- `Evaluation.lean` — `ker_evalAt` describes the kernel of evaluation at `W ≠ P` on functions
  regular away from `P` with at most a simple pole there. `evalAt_surjective` gives surjectivity
  over exact constants when `deg P − deg W ≥ 2g − 1`, and `large_auxiliary` supplies places
  meeting the bound over a finite base.
- `IntegralDefs.lean` — `FirstUnits` records the transport of principal-unit images in degree
  one.
- `Lines.lean` — A graded integral Milnor isomorphism modulo all constants with matched orders
  carries the principal-unit images onto one another by `firstUnits_of_orders`. `simple_pole` and
  `sampled_translates` recover affine relations, and `lines_of_translates` recovers projective
  incidence.
- `ProjectiveLift.lean` — `affine_chart_lift` lifts a direction-preserving affine bijection
  fixing zero when the source has two independent vectors. `semilinear_lift` uses this to lift
  the multiplicative equivalence of unit classes preserving projective incidence in both
  directions, with `[1]` as the origin in both charts. `field_of_lines` gives the unique field
  isomorphism inducing that equivalence.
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
