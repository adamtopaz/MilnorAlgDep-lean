# Formalizing rational reconstruction for characteristic-zero fields

Use `Algebra.trdeg ℚ K = 1` for the one-variable theorem and `¬ Algebra.IsAlgebraic ℚ K`
for the positive-transcendence-degree theorem, on both fields. Both return the existing
`∃! p : (K ≃+* L) × ℚ` with a nonzero scale and equality of the whole algebra homomorphisms.
The public statements are the last two declarations in the [checked interface](#checked-interface).
The [paper proof](rational-general.md) numbers its first eleven sections as in the curve notes.

## Where the finite-type boundary belongs

Use the full constant field `algebraicClosure ℚ K` as the *internal* base. It supplies both
`Algebra.IsAlgebraic ℚ _` and `IsIntegrallyClosedIn _ K` by instance search. Keeping the
local and pencil APIs polymorphic in the base lets the old public statements retain their
original hypotheses. Keep `MilnorKQ ⊥`, `IsGraded` and the grading, map and scaling APIs.

A point is a proper `ValuationSubring K` whose canonical valuation is trivial on the base.
For a base field this is equivalent to containing its image, as both a nonzero element and
its inverse are then regular. `IsTrivialOn` supplies the base algebra on the ring and hence
on its residue field. Point equality is ring equality. Use Mathlib's multiplicative valuation
for tests at actual elements ($<1$ for a zero, $=1$ for a unit). Retain `VOf R.unitGroup`
as the rational value line, and `VOf R.principalUnitGroup` for classes modulo principal units.
The order coordinate belongs to a separate structure with a positivity law. No point carries
a choice of a generator. `value` reduces a regular element and returns zero at a pole.

Give `Horizontal` a point equivalence, a constant equivalence and commuting maps on **both**
local quotients. The rational residue equivalence is induced on the kernel of `W → G`.
The order-zero equivalence transports regularity along the inverse image of an ordinary class
after clearing its denominator. Keep the sampling interface `Sample` smaller. It carries
actual source and target rings, a fibre rule there, residue embeddings over one $i$, and
one map from *all* of $L$ with its evaluation and diagonal identities. Consequently the
power and translation lemmas need no assumptions on unselected places. This distinction also
preserves old theorems about any witness of the original, residue-only `RationalCurve.Horizontal`.

### Module decisions

Paths below are relative to `MilnorAlgDep/`. Bare rational filenames in the package tables
are relative to `Kronecker/Rational/`. `General/` there denotes a new subdirectory.
Use `Kronecker.RationalGeneral` for the new geometric API and `MilnorKQ` for public results.

| Existing files | Decision and reason |
|---|---|
| `Kronecker/Integral/Defs.lean`, `Integral/FunctionField/CurveData.lean`, `Rational/Defs.lean`, `Rational/FunctionField.lean` | Keep the discrete theory. `CurveData` includes a normalized integer valuation with a uniformizer, place degrees, finite support, a product formula and ramification hypotheses. None is a contract for arbitrary horizontal rings. Keep the general class and constant-submodule lemmas in `Defs`. |
| `Kronecker/TameValues.lean`, `Places.lean`, `AlternatingPairs/` | Use existing declarations unchanged. Their actual inputs and conclusions are detailed below. |
| `Milnor/ValuationExt.lean`, `Milnor/Tame.lean`, `Foundations/VOf.lean` | Reuse zero existence, values, the symbol, extension of linear forms, projection and denominator arithmetic. The new code identifies the residue kernel and contracts the existing symbol in a positive coordinate. |
| `Rational/TamePair.lean`, `Constants.lean`, `Local.lean`, `Milnor.lean`, `Points.lean` | Parallel local construction over valuation subrings. The old `ratTamePair` and constants/local conclusions take discrete `CurveData`. The old local proof chooses an order-one element, and its weighted sum uses the product formula. Retain its asymmetric constants theorem, its weight identities and all genus-zero clients. |
| `CurveInterfaces.lean` | Retain `Horizontal`, `value` and `PairLift` with their original types. Use `General/Interfaces.lean` for the new point and quotient types. The existing `PairLift` is already field-general. Thin adapters identify old values with reduction on `p.integers`. |
| `Fiber.lean` | Extract the ring-map construction from `specialize_injective_places` to `specialize_of_eventually_mem`. Keep the old wrapper using `finite_mulSupport_valuation` and its injectivity argument. Put the old-to-new sample producer here. The original `horizontal_of_graded` assumes algebraicity only on the source base and has a separately stated inverse variant. Preserve both. |
| `PhaseRelation.lean` | Generalize the private primitive relation, reduction and fibre tests in place. `phase_of_tests` consumes just those tests. The old public theorem and the general constructor can call it with different suppliers. |
| `PhaseDefs.lean`, `PhaseScales.lean`, `PhaseConstants.lean`, `PowerPair.lean`, `CurveGlue.lean` | Keep `PhaseRelation`, `independent_scales`, `phaseTheoremA`, `phaseConstants`, `mem_adjoin_power_pair`, `eq_of_scaled_complements` and `glue`. Their arithmetic and algebra have no discrete-place parameter. |
| `PencilLift.lean` | Factor its proofs in place through `Sample`. Rewrite the sampled-power and complement helpers for `FibreRule`. Keep the boundary polynomial, finite-order descent, two-power and shift arguments in their current module, where the private lemmas are visible. Retain `recover_powers`, `exists_pairLift` and `translate_pairLift` as wrappers. |
| `CurveTheorem.lean` | Keep all public statements. Derive the primed curve theorem from Target A by the trdeg tower calculation below. Factor uniqueness into the positive-transcendence-degree helper. Use a lower-level module for the general theorem so that no proof imports its own corollary. |
| `Rational/Theorem.lean`, the rational-function and integral directories | Keep the genus-zero theorem with arbitrary characteristic-zero target base and its full set of corollaries. Target A specializes to curves with both bases algebraic. |
| `Milnor/TheoremD.lean`, `Milnor/Comparison/Rational.lean` | Use the one-sided theorem and Theorem D without changing either statement. `MilnorK.ratEquiv`, naturality, grading and degree-scale compatibility already give the absolute rational comparison. |

### Exact local inputs

`TamePair K F A` takes functions on $K$ additive on products of nonzero elements, with
$m:K\to\mathbb Q$, $u:K\to A$ and $A$ a rational vector space. On $F^\times$, $m=0$ and
$u(c)=0$ must imply a positive power of $c$ equals one. Its last field is the determinant
identity at $z,1-z$ for $z\ne0,1$. `TamePair.rationalValues` gives the generic, single-value
or pole alternatives and the corresponding identities for translates in characteristic zero.
Part (a) of the places theorem constructs `TamePair.valuationSubring` containing $F$, with
units in $\ker m$, proper iff $m$ is nonzero on some field unit. With
`∀ x y, ¬ AlgebraicIndependent F ![x,y]` and such a nonzero value, part (b),
`TamePair.exists_sign_valuation`, gives a sign, triviality on $F$, the minimum inequality
on nonzero sums, nontriviality and the pole/value/generic tests.
`mem_valuationSubring_iff_nonneg` identifies the signed ring and
`u_one_add_of_valuation_lt_one` kills principal units under the dependence hypothesis.
These conclusions concern a single pair. Comparing signs at different places requires
the field map constructed in §§8–11 of the proof.

Use $F=(\bot:\mathrm{Subfield}\ K)$, identified with the image of $\mathbb Q$ via
`Subfield.bot_eq_of_charZero` from `Mathlib.FieldTheory.PrimeField`. Bootstrap the prime
constants first. Then either use (b) or use (a) and the value-line lemma, as in §1.
The latter avoids formalizing a second signed valuation from the output inequality.
The subgroup of units determines the ring by `ValuationSubring.unitGroup_injective`.

The independent alternative `AlternatingPairs.exists_valuationSubring_of_tame_rat` takes
bundled maps on `Additive Kˣ` to $\mathbb Q$ and $A$. Its only relation is the determinant
on units summing to one. It permits any field characteristic. Both maps kill principal units
of the resulting ring, and either $m$ kills the units or $u=m\cdot c$ on the units. To use it
here, if the ring excluded a rational, some prime integer $p$ would be a nonunit (integers
are regular and factor into primes). Then $1+p$ would be a principal unit with nonzero $u$,
by the prime bootstrap. Hence the ring contains $\mathbb Q$. The unit $2$ has $m(2)=0$ and
$u(2)\ne0$, excluding the proportional alternative. Use the value line to finish as before.
The alternating-pair theorem alone supplies neither a chosen horizontal ring nor the global
sign. The calculations are in [TamePairs.lean](../MilnorAlgDep/AlternatingPairs/TamePairs.lean).

## Packages, dependencies and acceptance

Estimates in the tables are approximate Lean proof lines per declaration, excluding the
existing proof bodies retained in wrappers. An entry “adapter” means the missing piece is a
change of representation, even where all the underlying mathematical facts exist in Mathlib.
For structure declarations in WP0 the estimate includes the declaration itself. Production
modules should use their narrow imports. The combined scratch file imports the built curve
theorem solely to check its interfaces against existing declarations.

**WP0 — interfaces.** Own `General/Interfaces.lean`. Import `Rational/PhaseDefs` and
`Milnor/Tame`. Publish the definitions in interface block I with their actual bodies.
Freeze the remaining signatures for downstream branches. Include the two elementary
evaluation lemmas below. Local scratch stubs can serve independent development until the
producer branches merge. Acceptance is elaboration of all the
interfaces at independent field universes and an interface module with no admitted facts.

| Definitions | Dependencies and implementation | Lines |
|---|---|---:|
| `Point`, its triviality instance, `κ`, `G`, `W`, `vq`, `uq`, `wv` | `ValuationSubring`, its canonical valuation and base algebra, `Tame.val`, `VOf.proj`. Only abbreviations and one instance are needed. | 12 |
| `value`, `Over` | `IsLocalRing.residue` and the strict valuation test for the difference. | 8 |
| `Coordinate`, `AtPair`, `Horizontal` | Value-line orientation, equivalences of quotients and their commutative diagrams. No Mathlib-specific analogue of the reconstruction data is expected. | 20 |
| `FibreRule`, `Sample` | Rational classes, `RationalCurve.Ω`, the germ coercion and `PolynomialPair.constHom`. Include the unit assertion and both equations for the specialization. | 20 |
| `vq_eq_zero`, `value_spec` | First is `Tame.val_cls_eq_zero_iff` plus `ValuationSubring.mem_unitGroup_iff`. Second follows by unfolding and compatibility of the algebra maps to the residue field. | 3–6, 6–12 |

**WP1 — one-variable valuation geometry.** Own `General/Geometry.lean`. This is the
**riskiest package**. The restriction to a one-variable rational subfield must yield a
positive coordinate on the *rationalization* of an arbitrary subgroup of $\mathbb Q$.
A proof that chooses an element of least positive value already fails in the algebraic closure
of $\mathbb Q(t)$. The second arithmetic issue is proving the finite-exception assertion
uniformly in all extensions of a given base place. Accept the following interfaces without
any finite-type, cyclic-group, point-degree or residue-degree assumption.

| Declaration | Inputs, existing machinery and missing step | Lines |
|---|---|---:|
| `algebraic_over_parameter` | A transcendental singleton is independent. Use `isTranscendenceBasis_of_lift_trdeg_le_of_finite` and `IsTranscendenceBasis.isAlgebraic_field`. Identify its range with the singleton. | 15–35 |
| `exists_over` | Apply `MilnorAlgDep.exists_valuationSubring_of_transcendental` to $f-e$. It already proves the domination consequence using `Ideal.image_subset_nonunits_valuationSubring`. Package properness and `IsTrivialOn` via `ValuationExt.valuation_algebraMap_eq_one`. | 12–25 |
| `value_commensurable` | Use the parameter $t$ of positive additive value. `Valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic` gives a power equality over $k(t)$. To compute the value of its nonzero rational coefficient use numerator/denominator in $t^{-1}$ and `Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X`. Translate the resulting integer exponent back to $t$. | 80–160 |
| `coordinate_nonempty` | Choose a nonzero small $t$ by `ValuationSubring.eq_top_iff`. By `Tame.val_cls_eq_zero_iff` its class $v$ is nonzero. The power equality gives $n v(x)=jv$ because $x^n/t^j$ is a unit. Denominator clearing shows $q\mapsto qv$ is onto, injectivity follows from $v\ne0$. Invert this linear equivalence. Compare $v_P(x)^n=v_P(t)^j$ to $1$ to prove the strict sign law. This is the missing ordered rational coordinate. | 65–120 |
| `residue_algebraic` | Over $k(t)$ as in §1 reduce an equation with a unit coefficient. An alternative uses a lift $y$ of a supposedly transcendental residue. Every nonzero polynomial in $y$ has unit value by reduction, so $k(y)$ is contained in the ring. The algebraic extension $K/k(y)$ would then be contained in it by `ValuationExt.mem_of_isAlgebraic`. | 45–95 |
| `constants_iff` | Use `exists_over` at zero, `Tame.val_cls_eq_zero_iff`, `VOf.exists_nsmul_eq_cls`, and `IsIntegrallyClosedIn` to detect transcendence outside the base. Handle a scalar multiple by cancelling its positive denominator. | 30–55 |
| `finite_bad_fibres` | `algebraic_over_parameter`, rational coefficients over $k(f)$ and finiteness of the roots of a nonzero polynomial. Clear one denominator from monic equations for both the unit and its inverse. Alternatively clear one relation with nonzero leading and constant coefficients, excluding their roots. Supply the uniform quantifier over all $Q$ over a good $e$. | 70–150 |

**WP2 — residue exactness and the tame determinant.** Own `General/Residue.lean`.
Work for an arbitrary point with a coordinate supplied when needed. Mathlib has
`ValuationSubring.unitsModPrincipalUnitsEquivResidueFieldUnits`, the surjective reduction
and its kernel. The project has `Tame.unitsIncl`, `unitsRes`, `unitPart_cls_of_mem`,
`VOf.lift` and `VOf.proj_surjective`. Acceptance includes the sign of the symbol on
a unit in the first slot, exactness in rational vector spaces and the $N=0$ fibre rule.

| Declaration | Dependencies and missing step | Lines |
|---|---|---:|
| `residueIn`, `residue_exact` | Use the inverse of the ordinary units-mod-principal-units equivalence, then inclusion into the big quotient and scalar extension to $\mathbb Q$. Clearing denominators proves injectivity and identifies the range with `ker (wv P)`. Check the square on actual residue units. | 35–75, 55–110 |
| `tameSymbol`, `tame_symbol` | The definition in block III already contracts and negates `MilnorAlgDep.tameSymbol`. Use `tameSymbol_ι_mul_ι`. The difference between `uq` and `residueIn ∘ unitPart` vanishes on the value kernel by `residue_exact`. It factors through a line, so its alternating contribution vanishes. Surjectivity uses `tameSymbol_symbol_of_mem`, a lifted unit and any nonzero value. | 4, 45–85 |
| `Tame`, `tame_degOne` | Apply the symbol identity to the image of the zero Steinberg product using `IsGraded.apply_ι`. Use `Tame` as the reconstruction-specific $W$-valued equality. | 5, 12–25 |
| `constants_in_quotient` | By `residue_exact`, `uq` on pushed constants is `residueIn` after `push` of the residue embedding. Use `RationalCurve.push_injective`. | 15–30 |
| `signed_value` | Conjugate `AtPair.onValue` by both coordinate equivalences. A linear automorphism of $\mathbb Q$ is multiplication by its nonzero value at $1$. | 10–20 |
| `residue_equiv` | By the two commuting diagrams and surjectivity of `uq`, `onModPrincipal` intertwines `wv` with `onValue`. Restrict to kernels and conjugate by `residue_exact`. Injectivity gives uniqueness. | 35–70 |
| `fibre_rule` | Use `AtPair`, `residue_exact` and constant commutation. The ratio $f/e$ is principal. Clear one denominator of the constant class and compare unit residues, or apply the induced residue equivalence. At $N=0$ a torsion unit reduces to a torsion unit. | 35–80 |

**WP3 — pull back the places.** Own `General/Correspondence.lean`. Inputs to its constructor
are the graded map and its graded inverse. Work with the order form and the entire
principal-unit quotient in the determinant. Acceptance is an actual equivalence of point sets
with the two quotient squares and the constant square, derived from the graded map alone.

| Declaration | Dependencies and missing step | Lines |
|---|---|---:|
| `eq_of_vq_kernel` | Test equality on `ratCls` of ordinary units and use `ValuationSubring.unitGroup_injective`. | 10–18 |
| `prime_constants` | WP1 `constants_iff`, WP2 `constants_in_quotient` and `Tame`, and a multiple of the preimage of $[2]$. The proof in §1 handles complements of torsion. For Lean one can instead port just the `inConstQ_two` through `inConstQ_ratCast` induction from `Rational/Constants.lean`, using its existing number lemma and the new determinant proof of closure under nontorsion complements. | 70–150 |
| `point_under` | Form `TamePair` over the prime subfield using `prime_constants`. Use the places theorem as above and `ValuationExt.mem_of_isAlgebraic` to include the full constants. Factor $m$ through the new value line. Apply the determinant to $y,1-y$ for $y$ small to transport principal units. `VOf.cls_eq_zero_iff` and denominator clearing extend this to the entire rational kernel. Use `eq_of_vq_kernel` for uniqueness. | 95–185 |
| `horizontal_of_graded` | WP2 `tame_degOne`, WP1 coordinates in both fields, and `point_under` twice. The two composites have equal unit kernels, hence equal rings. Two inclusions for principal-unit kernels now give equality. Descend $\psi$ and its inverse through the surjective `VOf.proj` maps. Intersect unit kernels for the constants, then identify the ranges of the injective base push maps as in `Fiber.lean`. | 95–180 |

**WP4 — faithful specialization and curve adapters.** Own `General/Evaluation.lean`,
`General/Specialization.lean` and the adapter changes to `Fiber.lean`. The former contains
`specialize_of_eventually_mem`, which only needs eventual membership for each input.
Move the finite-type sampling producer from the private part of `PencilLift.lean` to `Fiber`.
Acceptance is specialization for arbitrary injective *values*, arbitrary branches above them
and arbitrary embeddings over the same $i$, with both equations for $J$. The old theorem for
distinct places of a function field must still build with its original signature.

| Declaration | File, dependencies and missing step | Lines |
|---|---|---:|
| `specialize_of_eventually_mem` | `General/Evaluation`. Use `value_spec`, `Germ.coe_eq` and the existing ring-map body in `Fiber`. Intersect two eventual sets at a time. | 25–45 |
| `transported_units` | `General/Specialization`. WP1 `finite_bad_fibres`, clearing a denominator of $\psi^{-1}[z]$, and `AtPair.val_comm`. Pull back a finite subset of $k$ along the injective sequence. Sign information is unnecessary. | 25–45 |
| `sample_exists` | Same file. WP1 `exists_over`, `residue_algebraic`, WP2 `fibre_rule`, the preceding two lemmas. Use `letI := i.toAlgebra` on $D$ and `IsAlgClosed.lift` on each algebraic residue extension. The zero element is always regular. | 30–55 |
| `ofPlace`, `ofPlace_val`, `ofPlace_bijective` | `Fiber`. `p.integers`, `integers_ne_top`, `integers_injective` and `FunctionFieldCurve.exists_integers_eq`. The first two declarations reduce to the underlying ring, and surjectivity uses the finite-type hypothesis. | 4, 1, 10–20 |
| `fibre_rule_of_curve`, `sample_of_curve` | `Fiber`. Transport residue fields by `p.residueFieldEquivValuationSubring`, preserving constants and reduction. Canonical and normalized valuations give the same strict-at-one tests by valuation equivalence. For the old residue-only witness use `finite_mulSupport_valuation` on distinct target places. This producer needs no target exact-constants hypothesis. | 20–40, 35–70 |

**WP5 — polynomial relations and lifts.** Own the changes to `PhaseRelation.lean` and
`PencilLift.lean`, and `General/Phase.lean` for the general geometric supplier. Accept a
proof of the very same `PhaseRelation` for the constants, a recovered witness *in*
`IntermediateField.adjoin l {g,h}`, and a translation theorem for any two proposed lifts.
The old theorem about shifts assumes exactness only on the source. The sample-consuming
translation lemma has no target exactness parameter.

| Declaration | File, dependencies and missing step | Lines |
|---|---|---:|
| `phase_of_tests` | `PhaseRelation`. Use the private primitive relation and `exists_pow_representative`. Replace `hL.trdeg_eq_one` by the dimension equality and reduce the relation on the valuation subring. Apply a single branch test to $f,1-f$. | 55–100 |
| `phase_of_horizontal` | `General/Phase`. Use §2 to choose $f,g,h$ by transcendence and denominator clearing. The constant square plus exactness gives `hgtr`. Supply tests via `exists_over`, `fibre_rule` and algebraic residue lifting. | 30–60 |
| `recover_in_adjoin` | `PencilLift`. From `Sample` derive power identities at $2^n$ and its complement using the existing sampled-power proof. Use target trdeg for one relation, then `boundary_root`, `phase_of_boundary_root`, `mem_adjoin_power_pair`. Apply the range argument to $J$ restricted to the indicated adjoin to get the membership witness. Use `finite_order_descends` on its inclusions in $L$. | 110–205 |
| `pairLift_of_sample` | `PencilLift`. Use `recover_in_adjoin` with a common denominator for $s$ and both classes. The power equations give the two class equations, and transcendence excludes $0,1$. | 25–50 |
| `translate_of_sample` | `PencilLift`. Generalize the private sampled-lift comparison, using the very same `S.J` on the original and shifted functions. Use `eq_of_scaled_complements` at $t$ and $t+d$. Each sequence takes $0,1$ only finitely often. | 40–80 |

**WP6 — characteristic zero, uniqueness and higher dimensions.** Own `General/Dimension.lean`.
This branch can finish before the local proof. Acceptance is the mixed-case exclusion,
the high/high existence theorem specialized to the identity closures, and uniqueness for
every positive transcendence degree, all independent of Target A.

| Declaration | Dependencies and missing step | Lines |
|---|---|---:|
| `full_constants_trdeg` | `TauCeti.trdeg_eq_of_isAlgebraic_base` with $R=\mathbb Q$. Both constant-field instances and this rewrite have been checked. | 2 |
| `eq_of_degScale_comp_map_eq_charZero` | Port the class comparison in `CurveTheorem.lean` using the full constants and one transcendental from nonalgebraicity. Evaluate at $2$ for the scalar, then compare $x,x+1$ and $cx,x$. | 45–85 |
| `one_or_independent` | Take a transcendence basis over $\mathbb Q$. A basis indexed by a subsingleton has cardinal at most one, and nonalgebraicity rules out zero by `trdeg_eq_zero_iff`. Otherwise restrict the basis to two indices. Convert the base to its field range using `Subfield.bot_eq_of_charZero`. | 30–65 |
| `no_gradedEquiv_one_high` | `TheoremD.exists_eq_of_degOne_bijective`, `degOne_bijective`, perfection in characteristic zero, and the prime-field comparison. Surjectivity on classes puts a positive power of each target element in the field range as in `CurveGlue`. Use algebraicity and the tower formula, or apply Kaplansky for surjectivity and transport the independent pair back. | 40–80 |
| `exists_eq_degScale_comp_map_high` | `theoremD` with $p_K=p_L=1$, identity closures, `IsPRadical.of_id` and `MilnorKQ.map_id`. A proof of this specialization was separately checked below. | 6–10 |

**WP7 — assembly and compatibility.** Own `General/Theorem.lean`, `General/LocalAction.lean`,
`General/CharZero.lean` and the wrappers in `CurveTheorem.lean`. End-to-end acceptance is
both new public theorems with the signatures below, all old public results with their original
types, and the sign and residue descriptions even for divisible value groups. Check the
general and curve modules and inspect `#print axioms` on the two new targets and the old
primed theorem. Final implementations should use only the standard project axioms.

| Declaration | File, dependencies and missing step | Lines |
|---|---|---:|
| `positive_lift` | `General/Theorem`. WP4 sample, WP5 lifts and translations. Define the total function by the separate constant rule, verify all five hypotheses and invoke the existing `glue`. This is a factoring of `exists_lift_of_pos` using the new suppliers. | 45–90 |
| `existsUnique_eq_degScale_comp_map_trdegOne` | `General/Theorem`. WP3 correspondence on the full constants, WP5 phase relation, existing `phaseConstants`, then `positive_lift`. Orient by the sign of the constant scale, reapply correspondence to the signed graded map and use injectivity of constant push to identify its restriction. Undo the sign by `eq_degScale_comp_map` and apply WP6 uniqueness. | 50–95 |
| `common_sign`, `value_action`, `residue_action` | `General/LocalAction`. Given the geometric expression, prove ring equality by unit kernels. Pullback by $\tau$ induces an ordered isomorphism on actual value groups. Compare the two linear maps on unit representatives. On local rings $\tau$ gives an isomorphism preserving maximal ideals, hence a residue field isomorphism. Test its rational action on lifted residue units, with the factor $r$. | 30–55, 12–25, 35–75 |
| `existsUnique_eq_degScale_comp_map_charZero` | `General/CharZero`. WP6 dimension split on both fields, Target A, one-sided obstruction in either direction (use `hφ.symm`), high/high existence and WP6 uniqueness. | 15–35 |
| Existing primed theorem and its corollaries | `CurveTheorem`. Obtain `CharZero K,L` from injectivity of the given algebra maps. Absolute trdeg one follows from `IsFunctionField.trdeg_eq_one` and algebraicity of the given bases, even when smaller than the full constants. Apply Target A with the original $\phi,h_\phi$. | 5–12 |

### Dependency graph

- WP0 releases the structures. WP1 and WP2 can prove their main results independently.
  Both use the elementary `vq_eq_zero` and `value_spec` in WP0. WP6 needs only the
  existing library.
- WP3 consumes WP1 and WP2. WP4 can build its evaluator and finite-type adapter immediately,
  then finish its general sample with WP1 and the conditional `fibre_rule` from WP2.
  It takes a `Horizontal` as input and can run before WP3 constructs one.
- WP5 can prove the test- and sample-consuming cores against WP0 immediately. The general
  phase supplier needs WP1 and WP2. The legacy wrappers use WP4. Keeping the sample producer
  in `Fiber` leaves `PencilLift` with one owner.
- WP7 joins WP3, WP4, WP5 and WP6. Direct imports should run from `CurveTheorem` to
  `General/Theorem`, never back. The core proof uses `Rational/Theorem` for `degOneEquiv`,
  which is earlier than `CurveTheorem` in the existing graph.

## Checked interface

The following block is the single scratch file checked by `lake env lean Interfaces.lean`
against the built library. It exited successfully with 44 explicit `sorry` warnings.
These placeholders mark proof and construction work. The concrete definitions, including
contraction of the existing tame symbol, elaborated with their displayed bodies. The
`section Pencil` and its `include` command carry the scale
on constants, the cofinite hypothesis and the same sample into each consumer.

```lean
import MilnorAlgDep.Kronecker.Rational.CurveTheorem
import MilnorAlgDep.Milnor.TheoremD
import MilnorAlgDep.AlternatingPairs.TamePairs
import Mathlib.RingTheory.Valuation.Algebraic
import Mathlib.RingTheory.Valuation.LocalSubring

noncomputable section
namespace MilnorAlgDep.Kronecker.RationalGeneral
open Filter RationalCurve
variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

-- I. Places and interfaces
abbrev Point (k K : Type*) [Field k] [Field K] [Algebra k K] :=
  {R : ValuationSubring K // R ≠ ⊤ ∧ R.valuation.IsTrivialOn k}

instance (P : Point k K) : P.val.valuation.IsTrivialOn k := P.property.2
abbrev κ (P : Point k K) := IsLocalRing.ResidueField P.val
abbrev G (P : Point k K) := VOf P.val.unitGroup
abbrev W (P : Point k K) := VOf P.val.principalUnitGroup
abbrev vq (P : Point k K) : VQ K →ₗ[ℚ] G P := MilnorAlgDep.Tame.val P.val
abbrev uq (P : Point k K) : VQ K →ₗ[ℚ] W P := VOf.proj bot_le
abbrev wv (P : Point k K) : W P →ₗ[ℚ] G P := VOf.proj P.val.principal_units_le_units

def value (P : Point k K) (x : K) : κ P := by
  classical
  exact if hx : x ∈ P.val then IsLocalRing.residue P.val ⟨x, hx⟩ else 0

abbrev Over (P : Point k K) (f : K) (e : k) : Prop :=
  P.val.valuation (f - algebraMap k K e) < 1

structure Coordinate (P : Point k K) where
  line : G P ≃ₗ[ℚ] ℚ
  positive (x : Kˣ) : 0 < line (vq P (ratCls (x : K))) ↔ P.val.valuation x < 1

structure AtPair (ψ : VQ K ≃ₗ[ℚ] VQ L) (Q : Point k K) (P : Point l L) where
  onValue : G Q ≃ₗ[ℚ] G P
  onModPrincipal : W Q ≃ₗ[ℚ] W P
  val_comm (w) : onValue (vq Q w) = vq P (ψ w)
  unit_comm (w) : onModPrincipal (uq Q w) = uq P (ψ w)

structure Horizontal (k l : Type*) {K L : Type*} [Field k] [Field l] [Field K] [Field L]
    [Algebra k K] [Algebra l L] (ψ : VQ K ≃ₗ[ℚ] VQ L) where
  π : Point l L ≃ Point k K
  α : VQ k ≃ₗ[ℚ] VQ l
  commutes (w) : ψ (push (algebraMap k K) w) = push (algebraMap l L) (α w)
  atPair (P) : AtPair ψ (π P) P

def FibreRule (ψ : VQ K ≃ₗ[ℚ] VQ L) (α : VQ k ≃ₗ[ℚ] VQ l)
    (Q : Point k K) (P : Point l L) : Prop :=
  ∀ (f : K) (e : kˣ) (g : Lˣ) (N : ℕ), ratCls (g : L) = N • ψ (ratCls f) →
    Over Q f e → P.val.valuation g = 1 ∧
      ratCls (value P g) = push (algebraMap l (κ P)) (N • α (ratCls (e : k)))

structure Sample (ψ : VQ K ≃ₗ[ℚ] VQ L) (α : VQ k ≃ₗ[ℚ] VQ l)
    (f : K) (e : ℕ → k) (i : l →+* D) (U : Ultrafilter ℕ) where
  Q : ℕ → Point k K
  P : ℕ → Point l L
  over (n) : Over (Q n) f (e n)
  rule (n) : FibreRule ψ α (Q n) (P n)
  j (n) : κ (P n) →+* D
  extends_i (n) : (j n).comp (algebraMap l (κ (P n))) = i
  J : L →+* Ω U
  eval_J (z : L) : J z = ((fun n ↦ j n (value (P n) z)) : Ω U)
  const_J : J.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i

-- II. Geometry of a single field
theorem algebraic_over_parameter (hK : Algebra.trdeg k K = 1) {f : K}
    (hf : Transcendental k f) : Algebra.IsAlgebraic (IntermediateField.adjoin k {f}) K := by sorry

theorem exists_over {f : K} (hf : Transcendental k f) (e : k) :
    ∃ Q : Point k K, Over Q f e := by sorry

theorem value_commensurable (hK : Algebra.trdeg k K = 1) (P : Point k K)
    (t : Kˣ) (ht : P.val.valuation t < 1) (x : Kˣ) :
    ∃ (n : ℕ) (j : ℤ), 0 < n ∧ P.val.valuation x ^ n = P.val.valuation t ^ j := by sorry

theorem coordinate_nonempty (hK : Algebra.trdeg k K = 1) (P : Point k K) :
    Nonempty (Coordinate P) := by sorry

theorem residue_algebraic (hK : Algebra.trdeg k K = 1) (P : Point k K) :
    Algebra.IsAlgebraic k (κ P) := by sorry

theorem constants_iff (ek : IsIntegrallyClosedIn k K) (w : VQ K) :
    w ∈ LinearMap.range (push (algebraMap k K)) ↔ ∀ Q : Point k K, vq Q w = 0 := by sorry

theorem finite_bad_fibres (hK : Algebra.trdeg k K = 1) {f : K} (hf : Transcendental k f)
    (a : Kˣ) : {e : k | ∃ Q : Point k K, Over Q f e ∧ Q.val.valuation a ≠ 1}.Finite := by sorry

theorem vq_eq_zero (P : Point k K) (x : Kˣ) :
    vq P (ratCls (x : K)) = 0 ↔ P.val.valuation x = 1 := by sorry

theorem value_spec (P : Point k K) :
    (∀ (x : K) (h : x ∈ P.val), value P x = IsLocalRing.residue P.val ⟨x, h⟩) ∧
      ∀ c : k, value P (algebraMap k K c) = algebraMap k (κ P) c := by sorry

-- III. Rational tame symbol and residue quotient
def residueIn (P : Point k K) : VQ (κ P) →ₗ[ℚ] W P := by sorry

theorem residue_exact (P : Point k K) :
    Function.Injective (residueIn P) ∧
    LinearMap.range (residueIn P) = LinearMap.ker (wv P) ∧
    ∀ x : Kˣ, P.val.valuation x = 1 →
      residueIn P (ratCls (value P x)) = uq P (ratCls (x : K)) := by sorry

def tameSymbol (P : Point k K) (d : Coordinate P) :
    MilnorKQ (⊥ : Subgroup Kˣ) →ₗ[ℚ] VQ (κ P) :=
  -((TensorProduct.lid ℚ _).toLinearMap ∘ₗ
    TensorProduct.map d.line.toLinearMap LinearMap.id ∘ₗ MilnorAlgDep.tameSymbol P.val)

theorem tame_symbol (P : Point k K) (d : Coordinate P) :
    Function.Surjective (tameSymbol P d) ∧
      ∀ a b : VQ K, residueIn P (tameSymbol P d (MilnorKQ.ι ⊥ a * MilnorKQ.ι ⊥ b)) =
        d.line (vq P b) • uq P a - d.line (vq P a) • uq P b := by sorry

def Tame (ψ : VQ K →ₗ[ℚ] VQ L) (P : Point l L) (d : Coordinate P) : Prop :=
  ∀ a b : Kˣ, (a : K) + b = 1 →
    d.line (vq P (ψ (ratCls (b : K)))) • uq P (ψ (ratCls (a : K))) =
      d.line (vq P (ψ (ratCls (a : K)))) • uq P (ψ (ratCls (b : K)))

theorem tame_degOne (φ : MilnorKQ (⊥ : Subgroup Kˣ) →ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ) (P : Point l L) (d : Coordinate P) :
    Tame (MilnorKQ.degOne φ) P d := by sorry

-- IV. From a target point to the corresponding source ring
variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

theorem eq_of_vq_kernel {P Q : Point k K}
    (h : LinearMap.ker (vq P) = LinearMap.ker (vq Q)) : P = Q := by sorry

theorem prime_constants [CharZero l] [CharZero K]
    (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    (ht : ∀ (P : Point l L) (d : Coordinate P), Tame ψ.toLinearMap P d) (a : ℚ) :
    ψ (ratCls (a : K)) ∈ LinearMap.range (push (algebraMap l L)) := by sorry

theorem point_under [CharZero K] (hK : Algebra.trdeg ℚ K = 1)
    (hk : ∀ a : k, IsAlgebraic ℚ (algebraMap k K a))
    (P : Point l L) (d : Coordinate P) (ht : Tame ψ.toLinearMap P d)
    (hc : ∀ a : ℚ, ψ (ratCls (a : K)) ∈ LinearMap.range (push (algebraMap l L))) :
    ∃! Q : Point k K,
      (∀ w, vq Q w = 0 ↔ vq P (ψ w) = 0) ∧
      (∀ w, uq Q w = 0 → uq P (ψ w) = 0) := by sorry

theorem horizontal_of_graded [CharZero k] [CharZero l]
    [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Horizontal k l (MilnorKQ.degOneEquiv φ hφ)) := by sorry

theorem constants_in_quotient (P : Point l L) :
    Function.Injective ((uq P).comp (push (algebraMap l L))) := by sorry

theorem signed_value {Q : Point k K} {P : Point l L} (A : AtPair ψ Q P)
    (a : Coordinate Q) (b : Coordinate P) :
    ∃! r : ℚ, r ≠ 0 ∧ ∀ w, b.line (A.onValue w) = r * a.line w := by sorry

theorem residue_equiv {Q : Point k K} {P : Point l L} (A : AtPair ψ Q P) :
    ∃! ρ : VQ (κ Q) ≃ₗ[ℚ] VQ (κ P),
      ∀ w, residueIn P (ρ w) = A.onModPrincipal (residueIn Q w) := by sorry

theorem fibre_rule (C : Horizontal k l ψ) (P : Point l L) :
    FibreRule ψ C.α (C.π P) P := by sorry

-- V. Evaluation and specialization
theorem specialize_of_eventually_mem (U : Ultrafilter ℕ) (P : ℕ → Point l L)
    (reg : ∀ z : L, ∀ᶠ n in (U : Filter ℕ), z ∈ (P n).val)
    (i : l →+* D) (j : ∀ n, κ (P n) →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (κ (P n))) = i) :
    ∃ J : L →+* Ω U, (∀ z : L, J z = ((fun n ↦ j n (value (P n) z)) : Ω U)) ∧
      J.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by sorry

theorem transported_units (hK : Algebra.trdeg k K = 1) (C : Horizontal k l ψ)
    {f : K} (hf : Transcendental k f) {e : ℕ → k} (he : Function.Injective e)
    (P : ℕ → Point l L) (hp : ∀ n, Over (C.π (P n)) f (e n)) (z : Lˣ) :
    ∀ᶠ n in cofinite, (P n).val.valuation z = 1 := by sorry

theorem sample_exists (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (C : Horizontal k l ψ) {f : K} (hf : Transcendental k f)
    {e : ℕ → k} (he : Function.Injective e) (i : l →+* D)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (Sample ψ C.α f e i U) := by sorry

-- VI. Place-independent consumers and curve adapters
theorem phase_of_tests [CharZero k] {α : VQ k ≃ₗ[ℚ] VQ l} (i : l →+* D)
    {f : K} {g h : Lˣ} {N : ℕ} (hN : 0 < N) (hg : ratCls (g : L) = N • ψ (ratCls f))
    (hh : ratCls (h : L) = N • ψ (ratCls (1 - f))) (hgtr : Transcendental l (g : L))
    (hL : Algebra.trdeg l L = 1)
    (test : ∀ e : k, ∃ (Q : Point k K) (P : Point l L) (j : κ P →+* D),
      Over Q f e ∧ FibreRule ψ α Q P ∧ j.comp (algebraMap l (κ P)) = i) :
    PhaseRelation α i := by sorry

theorem phase_of_horizontal [CharZero k] (hK : Algebra.trdeg k K = 1)
    (hL : Algebra.trdeg l L = 1) (ek : IsIntegrallyClosedIn k K)
    (el : IsIntegrallyClosedIn l L) (C : Horizontal k l ψ) (i : l →+* D) :
    PhaseRelation C.α i := by sorry

section Pencil
variable [CharZero k] [CharZero l] {α : VQ k ≃ₗ[ℚ] VQ l} (σ : k ≃+* l)
variable {s : ℚ} (hc : ∀ c : k, α (ratCls c) = s • ratCls (σ c))
variable {f : K} {i : l →+* D} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
variable (S : Sample ψ α f (fun n ↦ (2 : k) ^ n) i U)
include hc hU S

theorem recover_in_adjoin (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    {g h : Lˣ} {N m : ℕ} (hm : 0 < m) (he : (m : ℚ) = N * s)
    (hg : ratCls (g : L) = N • ψ (ratCls f)) (hh : ratCls (h : L) = N • ψ (ratCls (1 - f))) :
    ∃ (t : L) (u v : lˣ), t ∈ IntermediateField.adjoin l ({(g : L), (h : L)} : Set L) ∧
      Transcendental l t ∧ IsOfFinOrder u ∧ IsOfFinOrder v ∧
      (g : L) = algebraMap l L (u : l) * t ^ m ∧
      (h : L) = algebraMap l L (v : l) * (1 - t) ^ m := by sorry

theorem pairLift_of_sample (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    (hs : 0 < s) : ∃ t : L, PairLift ψ s f t := by sorry

theorem translate_of_sample (hs : 0 < s) {t t' : L} (c : k)
    (ht : PairLift ψ s f t) (ht' : PairLift ψ s (f + algebraMap k K c) t') :
    t' = t + algebraMap l L (σ c) := by sorry
end Pencil

def ofPlace (p : TauCeti.Place k K) : Point k K :=
  ⟨p.integers, p.integers_ne_top,
    ⟨fun _ ha ↦ ValuationExt.valuation_algebraMap_eq_one p.algebraMap_mem_integers ha⟩⟩

theorem ofPlace_val (p : TauCeti.Place k K) : (ofPlace p).val = p.integers := by sorry

theorem ofPlace_bijective (hK : TauCeti.IsFunctionField k K) :
    Function.Bijective (ofPlace (k := k) (K := K)) := by sorry

theorem fibre_rule_of_curve {ψ : VQ K ≃ₗ[ℚ] VQ L}
    (C : RationalCurve.Horizontal (k := k) (l := l) ψ) (P : TauCeti.Place l L) :
    FibreRule ψ C.α (ofPlace (C.π P)) (ofPlace P) := by sorry

theorem sample_of_curve [CharZero k] (hK : TauCeti.IsFunctionField k K)
    (hL : TauCeti.IsFunctionField l L) (ek : IsIntegrallyClosedIn k K)
    (C : RationalCurve.Horizontal (k := k) (l := l) ψ) {f : K}
    (hf : f ∉ (algebraMap k K).fieldRange) {e : ℕ → k} (he : Function.Injective e)
    (i : l →+* D) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (Sample ψ C.α f e i U) := by sorry

-- VII. Assembly, local signs and dimension split
theorem positive_lift [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : Algebra.trdeg k K = 1) (hL : Algebra.trdeg l L = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (C : Horizontal k l ψ) (σ : k ≃+* l) {s : ℚ} (hs : 0 < s)
    (hc : ∀ c : k, C.α (ratCls c) = s • ratCls (σ c)) :
    ∃ τ : K ≃+* L, ∀ x, ψ (ratCls x) = s • ratCls (τ x) := by sorry

theorem common_sign (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L)
    (a : Coordinate (C.π P)) (b : Coordinate P) :
    (C.π P).val = P.val.comap (τ : K →+* L) ∧
      ∀ c : ℚ, (∀ w, b.line ((C.atPair P).onValue w) = c * a.line w) →
        0 < c / r := by sorry

theorem value_action (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) :
    ∃! γ : G (C.π P) ≃ₗ[ℚ] G P,
      (∀ x : Kˣ, γ (vq (C.π P) (ratCls (x : K))) = vq P (ratCls (τ (x : K)))) ∧
      ∀ w, (C.atPair P).onValue w = r • γ w := by sorry

theorem residue_action (C : Horizontal k l ψ) (τ : K ≃+* L) {r : ℚ} (hr : r ≠ 0)
    (hτ : ∀ x, ψ (ratCls x) = r • ratCls (τ x)) (P : Point l L) :
    ∃ e : κ (C.π P) ≃+* κ P, (∀ x : K, e (value (C.π P) x) = value P (τ x)) ∧
      ∀ w, (C.atPair P).onModPrincipal (residueIn (C.π P) w) =
        residueIn P (r • push (e : κ (C.π P) →+* κ P) w) := by sorry

end MilnorAlgDep.Kronecker.RationalGeneral

namespace MilnorAlgDep.MilnorKQ
open Kronecker.RationalCurve
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem full_constants_trdeg (hK : Algebra.trdeg ℚ K = 1) :
    Algebra.trdeg (algebraicClosure ℚ K) K = 1 := by sorry

theorem eq_of_degScale_comp_map_eq_charZero (hL : ¬ Algebra.IsAlgebraic ℚ L)
    {τ τ' : K ≃+* L} {r r' : ℚ} (hr : r ≠ 0)
    (h : (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) =
      (degScale (⊥ : Subgroup Lˣ) r').comp (map (τ' : K →+* L) bot_le)) :
    τ = τ' ∧ r = r' := by sorry

theorem one_or_independent (hK : ¬ Algebra.IsAlgebraic ℚ K) :
    Algebra.trdeg ℚ K = 1 ∨ ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x := by sorry

theorem no_gradedEquiv_one_high (hK : Algebra.trdeg ℚ K = 1)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x) :
    ¬ ∃ φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ),
      IsGraded φ.toAlgHom := by sorry

theorem exists_eq_degScale_comp_map_high
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by sorry

theorem existsUnique_eq_degScale_comp_map_trdegOne
    (hK : Algebra.trdeg ℚ K = 1) (hL : Algebra.trdeg ℚ L = 1)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le) := by sorry

theorem existsUnique_eq_degScale_comp_map_charZero
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le) := by sorry

end MilnorAlgDep.MilnorKQ
```

## Checked bridges to the existing theorems

The following independent scratch file also passed `lake env lean`. Its examples have
complete proofs. In particular the high/high branch does reduce the square in Theorem D
to equality on the original fields, and replacing a curve base by the rationals preserves
the required trdeg even across different universes.

```lean
import MilnorAlgDep.Kronecker.Rational.CurveTheorem
import MilnorAlgDep.Milnor.TheoremD
import Mathlib.FieldTheory.PrimeField
import Mathlib.RingTheory.Valuation.Algebraic

namespace MilnorAlgDep.MilnorKQ
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]
example : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := inferInstance
example : IsIntegrallyClosedIn (algebraicClosure ℚ K) K := inferInstance
example : IsPerfectClosure (algebraMap K K) 1 := IsPRadical.of_id _ _
example (hK : Algebra.trdeg ℚ K = 1) : Algebra.trdeg (algebraicClosure ℚ K) K = 1 := by
  rwa [TauCeti.trdeg_eq_of_isAlgebraic_base (R := ℚ)]
example {k : Type*} [Field k] [CharZero k] [Algebra k K] [Algebra.IsAlgebraic ℚ k]
    (hK : TauCeti.IsFunctionField k K) : Algebra.trdeg ℚ K = 1 := by
  rw [← TauCeti.trdeg_eq_of_isAlgebraic_base (S := k)]
  exact hK.trdeg_eq_one
example
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
  let : IsPerfectClosure (algebraMap K K) 1 := IsPRadical.of_id _ _
  let : IsPerfectClosure (algebraMap L L) 1 := IsPRadical.of_id _ _
  obtain ⟨τ, r, hr, h⟩ := theoremD hK hL φ hφ 1 K 1 L
  refine ⟨τ, r, hr, ?_⟩
  simpa only [Algebra.algebraMap_self, map_id, AlgHom.id_comp, AlgHom.comp_id] using h
end MilnorAlgDep.MilnorKQ
```
