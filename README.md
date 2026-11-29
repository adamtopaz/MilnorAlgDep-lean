# MilnorAlgDep

A Lean 4 / Mathlib formalization of

> *Steinberg-compatible homomorphisms of multiplicative groups and the reconstruction of
> fields from Milnor K-theory* (working draft, `blueprint/milnor-k-fields.tex`).

The library `MilnorAlgDep/` contains no `sorry`, and the main theorems
depend only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
The blueprint and companion site cover integral curve reconstruction (Section 9), rational
reconstruction for curves of every genus over constants algebraic over `ℚ` (Section 10), and
alternating maps and extensions of integral and relative reconstruction (Section 11).

## What is proved

- **Theorem A.** Let `l` be relatively algebraically closed in `L` and `k` a subfield of `K`.
  Suppose a group homomorphism `ψ : Kˣ → (Lˣ/lˣ) ⊗ ℚ` has kernel `kˣ`, sends `x` and `1 − x`
  to algebraically dependent classes for `x ∉ k`, and has two algebraically independent values
  over `l`.
  If positive characteristic of `L` implies positive characteristic of `K`, then `ψ` is a
  nonzero rational multiple of the map induced by an embedding into the perfect closure of `L`.
- **Theorems B and C.** The graded rational Milnor map into a perfect target must be injective
  in degree one, have two algebraically independent degree-one values modulo the target
  constants, and satisfy the same characteristic condition. The relative form B uses
  relatively algebraically closed subfields as constants. The absolute form C uses the
  relative algebraic closures of the prime fields and requires positive absolute
  transcendence degree in the source. The conclusions give degree-scaled field embeddings.
- **Theorem D.** A graded isomorphism of absolute rational Milnor rings gives a degree-scaled
  isomorphism of perfect closures when both fields have absolute transcendence degree at
  least two.

An earlier version of the blueprint asked for three independent values in positive
characteristic and used the lemmas now in Appendix A to prove Proposition 6.1.

All statements are in the namespace `MilnorAlgDep`:

| Blueprint | Lean | File |
|-----------|------|------|
| Theorem A, `L` perfect | `theoremA_perfect` | `MilnorAlgDep/TheoremA.lean` |
| Theorem A, perfect-closure form under (A1)–(A4) | `theoremA` | `MilnorAlgDep/TheoremA.lean` |
| Theorem A, uniqueness (Lemma 6.13) | `theoremA_perfect_unique`, `theoremA_unique` | `MilnorAlgDep/TheoremA.lean` |
| Converse of Theorem A | `theoremA_converse`, `theoremA_converse_perfectClosure` | `MilnorAlgDep/Converse.lean` |
| Hypotheses of Theorem A are satisfiable | `theoremA_perfect_hypotheses`, `theoremA_perfect_hypotheses_ratFunc` (`ℚ(X₀, X₁)`), `theoremA_hypotheses`, `theoremA_hypotheses_ratFunc_charP` (`𝔽_p(X₀, X₁)`) | `MilnorAlgDep/Converse.lean` |
| Theorem B (relative) | `theoremB`, `theoremB_unique` | `MilnorAlgDep/Milnor/TheoremB.lean` |
| Theorem C (absolute) | `theoremC`, `theoremC_unique` | `MilnorAlgDep/Milnor/TheoremC.lean` |
| Theorem D (isomorphisms) | `theoremD` | `MilnorAlgDep/Milnor/TheoremD.lean` |
| `ℚ ⊗ K^M_*(L) ≅ 𝒦_*(L)`, and `𝒦_*(L\|l)` as a quotient of `𝒦_*(L)` | `MilnorK.ratEquiv`, `MilnorKQ.relQuotEquiv` | `MilnorAlgDep/Milnor/Comparison/` |
| Lemma 5.1 (the lattice `W_A` and `dlog_A`) | `W`, `dlogA`, `dlogA_ne_zero_iff`, `span_dlogA_eq_omega`, `exists_trBasis_dlogA` | `MilnorAlgDep/CharP/DLogA.lean`, `CharP/StepATwo.lean` |
| Lemma 5.2 (leading terms) | `symbolV`, `ite_symbolV_add`, `hgtV_lt_of_add_eq`, `hgtV_eq_of_add_eq` | `MilnorAlgDep/CharP/StepATwo.lean` |
| Proposition 6.1, Lemmas 6.2-6.4 (Step A) | `CharPHyp.n_eq_zero`, `CharPHyp.n_lt_n_mul`, `CharPHyp.n_mul_eq`, `CharPHyp.not_vAlgIndep_of_pos` | `MilnorAlgDep/CharP/StepATwo.lean` |
| Appendix A, Lemmas A.1-A.5 (formalized; these declarations are not used for Theorems A-D) | `not_linearIndependent_modelD_of_not_algebraicIndependent`, `IsNormalized.trichotomy_lt` (and siblings), `quadrangle`, `CharPHyp.c_eq_ν`, `CharPHyp.c_add_c` | `MilnorAlgDep/CharP/Models.lean`, `Trichotomy.lean`, `Quadrangle.lean`, `StepA.lean` |

The encodings (the group `V l L`, algebraic independence `VAlgIndep`, the rational Milnor ring
`MilnorKQ`, perfect closures) are explained in the module docstrings of these files and in the
companion text. The rational Milnor rings are defined by generators and relations.
`MilnorK.ratEquiv` and `MilnorKQ.relQuotEquiv` relate them to the blueprint’s definitions.

The blueprint is an unrefereed draft. Lean checks the reconstruction theorems. The
Formalization chapter gives declarations for component results and records replacements and
partial formalizations. Some written proofs use
alternative arguments. Lean replaces Lemma 3.1 by a differential criterion. The original
three-element proof in Remark A.6 is expository. The rescaling example in Remark 9.29 is a
written calculation. [Calculation](notes/relative-curves.md)

### Alternating maps, valuations and derivations

Section 11.1 describes versions of Topaz's Theorem 3.1 and Proposition 3.7, rigid elements,
and tame pairs in `MilnorAlgDep/AlternatingPairs/`. The valuation-or-derivation dichotomy
is the new result and applies to a coefficient field `E` with `2 ≠ 0`. An alternating group
homomorphism from `Kˣ` to an `E`-vector space either has rank at most one on the units of a
compatible valuation ring or comes from a unique `ValDer` of residual rank at least two.
Compatibility means that the map kills the principal units.
See `AlternatingPairs.valuation_or_derivation` and
`AlternatingPairs.existsUnique_valDer_of_isAlternating`. [Proof](notes/valuation-derivation.md)

### An arbitrary subgroup of constants

Theorems B and C divide out all constants and the trivial subgroup, respectively.
Section 11.3 treats Milnor rings modulo any subgroup of relatively algebraically closed
constants. The homomorphism theorem assumes a proper source constant field, a perfect target,
and that positive target characteristic implies positive source characteristic. It takes a
graded rational Milnor map `φ` injective in degree one and requires two source units whose
degree-one images, after projection modulo the target constants, are algebraically independent
over the target constant field. The isomorphism theorems assume transcendence degree at
least two over the constants on each side. [Proofs](notes/general-constants.md)

| Statement | Lean | File |
|-----------|------|------|
| Theorem C for `MilnorKQ H → MilnorKQ H'` (homomorphisms) | `theoremC_general`, `theoremC_general_of_saturated`; Theorem C recovered: `theoremC_of_general` | `Milnor/General/TheoremC.lean` |
| Theorem D for `MilnorKQ H ≅ MilnorKQ H'` (isomorphisms, perfect closures) | `theoremD_general`; Theorem D recovered: `theoremD_of_general` | `Milnor/General/TheoremD.lean` |
| Integral form for `K^M_*(K/H) ≅ K^M_*(L/H')` | `MilnorKRel.integralTheorem_general`, `MilnorKRel.integralTheorem_general_of_saturated`; recovered: `MilnorKRel.integralTheoremD_of_general`, `MilnorKRel.integralTheoremB_of_general` | `Milnor/General/Integral.lean` |
| Integral Theorem B in characteristic `p` for perfect relatively algebraically closed constants, with two algebraically independent elements over the constants in each of `K` and `L` and `Lˣ/lˣ` not `ℓ`-divisible for any prime `ℓ ≠ p` | `MilnorKRel.integralTheoremB_of_perfect` | `Milnor/General/Integral.lean` |

The generalized Lemma 7.3 is proved with the exchange property of points instead of logarithmic
derivatives, in every characteristic. The integral form needs, in characteristic `p`, that the
elements with a power in `H`, `H'` are `p`-th powers (true for roots of unity, or for perfect
`k`, `l`); open: the integral form of Theorem B in characteristic `p` for imperfect `k`, `l`.

### Number fields: Milnor rings with a height (Section 13)

For number fields `K` and `L`, an isomorphism of their multiplicative groups modulo all
roots of unity that scales the normalized absolute logarithmic height by a given positive
factor determines unique bijections of the finite and infinite places and one unique common
sign. The logarithmic coordinates scale by that factor times the sign
(`Heights.places_of_height`).

For root-of-unity subgroups `H ≤ Kˣ` and `H' ≤ Lˣ`, a graded isomorphism of the integral
Milnor rings modulo those subgroups whose degree-one map preserves that height comes from a
unique field isomorphism carrying `H` onto `H'` and a unique grading sign
(`Heights.numberField_reconstruction`).

The height supplies arithmetic information on degree one where rational coefficients
can erase higher-degree information. Already over `ℚ`, every rational Milnor grade
`n ≥ 2` vanishes. [`MilnorKQ.grade_rat_eq_bot`][tate-rational-heights]

Over `ℚ(i)`, `Heights.gaussian_exchange` exchanges the primes generated by `2 + i` and
`2 - i`. Write `G` for the field units modulo all roots of unity.
The exchange preserves the height on `G`. A graded ℚ-algebra automorphism of the
rational Milnor ring modulo all roots of unity agrees with it on the classes of field units.
No graded integral automorphism modulo all roots of unity induces the exchange on `G`.
Rational degree-two vanishing is formalized for `ℚ` and for `ℚ(i)`
(`Heights.gaussian_square_zero`). The general number-field vanishing remains unformalized.

[tate-rational-heights]: MilnorAlgDep/Kronecker/Tate.lean

[Module guide and proof map](MilnorAlgDep/Heights/README.md)

### Global function fields

For one-variable function fields `K/k` and `L/l` over exact finite constant fields, an
isomorphism of the groups of field units modulo all constants that scales the pole-degree
height by a positive factor determines a unique pair of a place bijection and a common sign
matching the normalized orders. The factor is one, and the matched place degrees,
constant-field sizes and genera agree (`Heights.FunctionField.places_of_height`).
For subgroups of the constant units on each side, a graded isomorphism of the integral Milnor
rings modulo those subgroups whose degree-one map scales the same height by a positive factor
also has factor one. There is exactly one pair of a field isomorphism and a grading sign
such that the field isomorphism identifies the subgroups and the pair induces the given
graded isomorphism
(`Heights.FunctionField.reconstruction`).

[Module guide and proof map](MilnorAlgDep/Heights/FunctionField/README.md)

## The Kronecker programme: function fields of curves

Theorem D needs two elements algebraically independent over the prime field, so it does not
cover the fields of transcendence degree one over `ℚ` (Kronecker dimension two), such as `ℚ(t)`
and function fields of curves over number fields. For these fields, with integer coefficients,
the library proves the following theorem (blueprint Section 9, which is new and independent of
Theorems A-D):

> **Theorem.** Let `k`, `k'` be fields of characteristic `0` with `k` algebraic over `ℚ`, and
> `F`, `F'` function fields of one variable over them. Every isomorphism of graded rings
> `K^M_*(F) → K^M_*(F')` between the integral Milnor rings is induced by a unique isomorphism of
> fields `F → F'`, possibly composed with the automorphism `(-1)^n` in degree `n`.

The genus is arbitrary, `k` need not be algebraically closed in `F`, `F` need not have a place of
degree one, and `k'` is any field of characteristic `0`. All names are in the namespace
`MilnorAlgDep`:

| Blueprint | Lean | File |
|-----------|------|------|
| Theorem 9.3 | `MilnorK.exists_eq_mapEquiv_functionField'`, `MilnorK.nonempty_ringEquiv_functionField_iff'`; uniqueness of `τ` and exclusion of the mixed case: `MilnorK.eq_of_eq_mapEquiv_or`, `MilnorK.mapEquiv_ne_trans_negDeg` (packaged as `MilnorK.existsUnique_eq_mapEquiv_functionField` when `k`, `k'` are algebraically closed in `F`, `F'`) | `MilnorAlgDep/Kronecker/Integral/FunctionField/Main.lean`, `Kronecker/Integral/Main.lean` |
| Theorem 9.4 (abstract form, for curve data) | `Kronecker.exists_ringEquiv_of_isAlgebraic`, `Kronecker.exists_ringEquiv_of_map_mem_iff`, `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`, `MilnorK.exists_eq_mapEquiv_of_map_mem_iff` | `MilnorAlgDep/Kronecker/Integral/Theorem.lean`, `Main.lean` |
| Remark 9.28 (rational function fields) | `MilnorK.exists_eq_mapEquiv_ratFunc`, `MilnorK.isGraded_iff_ratFunc_rat` (the graded automorphisms of `K^M_*(ℚ(t))`) | `MilnorAlgDep/Kronecker/Integral/Main.lean` |
| Theorem 9.12 (places theorem for tame pairs) | (a) `TamePair.valuationSubring`, `TamePair.mem_valuationSubring_of_mem`, `TamePair.m_eq_zero_of_valuation_eq_one`, `TamePair.valuationSubring_eq_top_iff`; (b) `TamePair.valuation_eq_one_iff`, `TamePair.exists_sign`, `TamePair.valuation_lt_one_iff_pos` (bundled: `TamePair.exists_sign_valuation`) | `MilnorAlgDep/Kronecker/Places.lean` |
| Lemma 9.27 (Lemma R) | `Kronecker.FunctionFieldCurve.exists_ord_c5` | `MilnorAlgDep/Kronecker/Integral/FunctionField/LemmaR.lean` |

The theory of algebraic function fields (places, divisors, the product formula, Riemann's
theorem, the different) comes from Tau Ceti. The proof uses neither Tate's nor Lang's theorem
(below); the hypothesis that `k` is algebraic over `ℚ` is used only to show that the degree-one
part maps constants to constants, and for arbitrary constant fields of characteristic `0` that
is a hypothesis of `MilnorK.exists_eq_mapEquiv_of_map_mem_iff`. For function fields of one
variable over arbitrary constant fields of characteristic `0` (for instance `ℂ`), with this
hypothesis, the theorem is `MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff` and
`MilnorK.existsUnique_eq_mapEquiv_functionField_of_isAlgebraic_iff`
(`MilnorAlgDep/Kronecker/Integral/FunctionField/MapConstants.lean`).

**Arbitrary constant fields, no twist** (blueprint Section 11.4, `notes/integral.md`, Section 5).
The hypothesis on `k` can be removed: for function fields of one variable `F / k`, `F' / k'` over
*arbitrary* fields of characteristic `0`, every graded ring isomorphism `K^M_*(F) → K^M_*(F')` is
`τ_*` or `(-1)^deg ∘ τ_*` for a unique `τ : F ≅ F'`
(`MilnorK.exists_eq_mapEquiv_functionField_of_charZero`, `existsUnique_…`,
`MilnorK.nonempty_ringEquiv_functionField_iff_of_charZero`). If both bases are transcendental
over `ℚ`, the sharp integral form of Theorem D gives
`φ{x} = {ζ(x) τ₀(x)^ε}` with a torsion-valued twist `ζ`. Two distinct places of `F / k`, whose
principal units contain no nontrivial roots of unity, force `ζ = 1`
(`MilnorK.eq_id_of_valuationSubring_ne`, `MilnorK.exists_eq_mapEquiv_of_valuationSubring_ne`,
`MilnorAlgDep/Milnor/Integral/NoTwist.lean`). This argument works in every characteristic, so the
theorem also holds in characteristic `p` when neither `k` nor `k'` is algebraic over `𝔽_p`
(`MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic`,
`Kronecker/Integral/FunctionField/General.lean`), and for fields finitely generated and not
algebraic over `ℚ` (`MilnorK.exists_eq_mapEquiv_of_essFiniteType`,
`Kronecker/Integral/FinitelyGenerated.lean`).

Also formalized, and **not** used by the Section 9 theorem (Theorem 9.3) above:

- `Kronecker/NoGo.lean`: differentials cannot see the arithmetic direction. Any homomorphism
  satisfying the hypotheses of Step B is a logarithmic derivative, so the field contains two
  elements algebraically independent over its prime field
  (`StepBData.exists_algebraicIndependent`).
- `Kronecker/Tate.lean`: Tate's calculation (Milnor, *Introduction to Algebraic K-Theory*,
  [Theorem 11.6][tate]) gives `ℚ ⊗ K₂(ℚ) = 0`. Lean proves vanishing on symbols as
  `MilnorKQ.symbol_rat_eq_zero` and in every degree at least two as `MilnorKQ.grade_rat_eq_bot`.
- `Kronecker/Lang/`: Lang's theorem on torsion points of curves in `𝔾_m²`. For an irreducible
  curve over an algebraically closed field of characteristic zero with infinitely many torsion
  points, its torus points satisfy `x^a y^b = ε` for integers `(a,b) ≠ (0,0)` and a root of
  unity `ε` (`Lang.lang_torsion_points`).
- `Kronecker/Rigidity.lean`: for a characteristic-zero field `F` and a field `F'` embeddable
  in `ℂ`, a map `σ : F → F'` with `σ(1) = 1` is a ring homomorphism if, for all `x,y`,
  `σ(xy) = ζ σ(x)σ(y)` and `σ(x) − σ(y) = η σ(x − y)` for roots of unity `ζ,η` in `F'`
  depending on `x,y` (`exists_ringHom_of_rootsOfUnity`).
- `Kronecker/Kaplansky.lean`: Kaplansky's theorem in characteristic `0`
  (`subfield_eq_top_of_forall_pow_mem`).
- `Milnor/Integral/`: integral Theorem D (`MilnorK.integralTheoremD`) and its sharp form
  (`MilnorK.integralTheoremD_sharp`). Lean constructs a nontrivial twist from a valuation
  and a character satisfying Proposition 11.8 (`MilnorK.exists_twisted_ringEquiv`).
  The written example `ℚ_p` for odd `p` satisfies the hypotheses of both Proposition 11.8
  and sharp Theorem D. [Example](notes/integral.md#33-counterexample)
- `Milnor/Integral/Relative/`: integral Milnor rings relative to a subgroup `H ≤ Lˣ`,
  `K^M_*(L/H) = K^M_*(L) / ⟨{h} : h ∈ H⟩` (`MilnorKRel H`, with
  `ℚ ⊗ K^M_*(L/H) ≅ MilnorKQ H`), a lattice lemma, and two reconstruction theorems without twist
  (Section 11.3). Every graded ring isomorphism `K^M_*(K/kˣ) ≅ K^M_*(L/lˣ)` (characteristic
  `0`, `k`, `l` relatively algebraically closed, two elements of `L` independent over `l`,
  `Lˣ/lˣ` non-`ℓ`-divisible for every prime `ℓ`) is
  `τ_*` or `(-1)^deg ∘ τ_*` for a unique field isomorphism `τ` with `τ(k) = l`
  (`MilnorKRel.integralTheoremB`); every graded ring isomorphism `K^M_*(K/μ(K)) ≅ K^M_*(L/μ(L))`
  is `τ_*` or `(-1)^deg ∘ τ_*` for a unique `τ` (`MilnorKRel.integralTheoremD`) if each field
  contains two elements algebraically independent over its prime field and `Lˣ/μ(L)` is
  non-`ℓ`-divisible for every prime `ℓ` other than the characteristic of `L`.
  See `notes/integral.md`, Section 4. In characteristic `p`,
  `MilnorKRel.integralTheoremB_of_perfect` assumes perfect relatively algebraically closed
  subfields `k ⊆ K` and `l ⊆ L`, with two elements of `K` algebraically independent over `k` and
  two of `L` over `l`. It requires `Lˣ/lˣ` to be non-`ℓ`-divisible for every prime `ℓ ≠ p`.
  Under these hypotheses every graded ring isomorphism `K^M_*(K/kˣ) ≅ K^M_*(L/lˣ)` is
  `τ_*` or `(-1)^deg ∘ τ_*` for a field isomorphism `τ` with `τ(k) = l`. The case of imperfect
  constants in characteristic `p` remains open.

[tate]: https://people.reed.edu/~ormsbyk/kgroup/resources/GaussQuadratic.pdf

### Rational coefficients for curves (Section 10)

For function fields of one variable over characteristic-zero fields algebraic over `ℚ`,
every graded `ℚ`-algebra isomorphism of their absolute rational Milnor rings is
`r^deg ∘ τ_*` for a unique field isomorphism `τ` and a nonzero `r ∈ ℚ`. The theorem
holds for curves of every genus as `MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`
in `MilnorAlgDep/Kronecker/Rational/CurveTheorem.lean`. The theorem for `K = k(t)` and
`L = l(t)`, `MilnorKQ.exists_eq_degScale_comp_map_ratFunc`, requires `k` algebraic over `ℚ`
and permits any characteristic-zero target base `l`. After passing to full constants, the general
curve proof applies Theorem A from the ultrapower of `k` to the ultrapower of `D = ℚ̄`. Its target
constants are the relative algebraic closure of `D(M)`, where `M` consists of germs of
sequences of roots of unity. Section 10 also describes the polynomial-pair lemma.
[Proof and declarations](notes/rational-curves.md)

### Rational coefficients in characteristic zero (Section 12)

For any two characteristic-zero fields not algebraic over `ℚ`, every graded `ℚ`-algebra
isomorphism of their absolute rational Milnor rings is `r^deg ∘ τ_*` for a unique pair
consisting of a field isomorphism `τ` and a nonzero rational `r`. There is no finite generation
hypothesis. The Lean theorems are `MilnorKQ.existsUnique_eq_degScale_comp_map_trdegOne` in
transcendence degree one over `ℚ` and `MilnorKQ.existsUnique_eq_degScale_comp_map_charZero`
in positive transcendence degree. The latter combines the former with Blueprint Theorem D
and exclusion of the mixed case.
[Proof and Lean declarations](notes/rational-general.md)

The function-field theorem for curves of every genus
(`MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`) is a special case because
both one-variable function fields have transcendence degree one over `ℚ` when both
base fields are algebraic over `ℚ`. The separate genus-zero theorem
`MilnorKQ.exists_eq_degScale_comp_map_ratFunc` permits an arbitrary characteristic-zero
target base. [Curve proof and Lean declarations](notes/rational-curves.md)

### Integral reconstruction modulo torsion (Theorem 11.18)

For function fields of one variable over algebraic extensions of `ℚ`, let `H ≤ μ(K)` and
`H' ≤ μ(L)` be subgroups of the roots of unity. Every graded isomorphism
`K^M_*(K/H) ≅ K^M_*(L/H')` comes from a unique field isomorphism carrying `H` onto `H'` and a
unique degree sign. The declarations are in `MilnorAlgDep/Kronecker/Integral/Relative/Main.lean`.

| Form | Lean declaration |
|------|------------------|
| Existence for torsion subgroups | `MilnorKRel.exists_eq_mapEquiv_functionField_of_torsion` |
| Uniqueness for torsion subgroups | `MilnorKRel.existsUnique_eq_mapEquiv_functionField_of_torsion` |
| Quotient by all roots of unity | `MilnorKRel.existsUnique_eq_mapEquiv_functionField_mod_torsion` |

The proof uses the rational curve theorem, the degree-one lattice, and relative tame symbols
at a zero and a pole. [Proof](notes/integral.md#6-integral-reconstruction-of-curves-modulo-torsion)

### Relative reconstruction in transcendence degree one

- `MilnorKRel.twoPlaceUpgrade` takes a graded integral isomorphism with a rational unit formula
  for a field isomorphism and a nonzero scale. If the target saturation lies in the units of a
  target subfield and the target has two distinct normalized discrete valuations trivial on that
  subfield, it recovers exact subgroup transport and forces the scale to be a degree sign.
  `MilnorK.absoluteIntegral` and `MilnorKRel.torsionIntegral` give unique signed field maps
  in characteristic zero and positive absolute transcendence degree on the source, with two
  such target valuations trivial on ℚ. The latter assumes torsion denominators on both sides
  and transports the actual subgroups. [Integral results](MilnorAlgDep/Kronecker/Integral/Relative/README.md)
- `MilnorAlgDep.Kronecker.RelativeLine.valuedLine` uses an algebraically closed base of
  characteristic zero and a proper valuation subring of the base. Modulo the image of its unit
  group, the rational-function field has a graded integral Milnor automorphism outside the
  signed field maps transporting the denominator. Its rationalization admits no scaled field
  formula. `visible_line` shows every horizontal point has nonzero rational relative residue
  space. [Counterexample](MilnorAlgDep/Kronecker/RelativeLine/README.md)
- `MilnorKQ.rationalRelative` assumes characteristic zero and transcendence degree one over
  relatively algebraically closed bases on both sides. Under the unit-equation finiteness hypothesis
  `UnitEquationFiniteness` on each base denominator, every graded relative rational Milnor
  isomorphism comes from a unique field isomorphism transporting the ambient saturations and a
  unique nonzero rational degree scale. Lean proves `unitEquationFiniteness_of_torsion` and
  `unitEquationFiniteness_of_stable`. Finite rank implies `Stable`, and thus
  `UnitEquationFiniteness`, by Evertse–Schlickewei–Schmidt in a written argument, not formalized.
  [Rational result and finiteness tests](MilnorAlgDep/Kronecker/Rational/Relative/README.md)

### Open directions

Each item says under which hypotheses the question is open. Written examples are identified where
they appear.

- **Positive characteristic.** Blueprint Theorem D treats two algebraically independent
  elements over the prime field on each side, with reconstruction on perfect closures.
  The integral function-field theorem covers characteristic `p` when both base fields are
  transcendental over `𝔽_p`. In transcendence degree one over `𝔽_p` the absolute rational
  ring cannot reconstruct the field. The fields `𝔽_p(t)` and `𝔽_{p²}(t)` have isomorphic
  rational Milnor rings. Degree two vanishes rationally by Milnor's computation of `K₂` of
  a rational function field, and both degree-one parts have countably infinite dimension.
  Their constant fields differ. Nonisomorphic perfect fields of transcendence degree one over
  `𝔽_p` can have isomorphic absolute integral Milnor rings. Which restrictions on the fields,
  or which additional data, suffice for reconstruction?
  For global function fields over exact finite constants, the pole-degree height on degree one
  suffices with the integral ring (`Heights.FunctionField.reconstruction`).
  For the rational-function-field computation, see Milnor, *Algebraic K-theory and quadratic
  forms*, [Theorem 2.3][milnor-rational-function-field].
  [Written counterexamples](notes/reconstruction-counterexamples.md)
- **Homomorphisms.** Theorems B and C treat graded homomorphisms that are injective in
  degree one and have two algebraically independent degree-one values, under their stated
  hypotheses. In transcendence degree one, injectivity in degree one is insufficient.
  In a written example for `F = ℚ(t)`, choose a ℚ-linear injection of its rational degree-one part
  into the ℚ-span of the classes of rational constants. All products in that span vanish, so the
  injection extends to a graded endomorphism of the absolute rational Milnor ring of `F`.
  No field embedding induces this endomorphism. The open question is which hypotheses on the
  image suffice.
- **Integral coefficients without finite generation.** In characteristic zero and
  positive absolute transcendence degree on the source, `MilnorK.absoluteIntegral` classifies all
  graded integral isomorphisms when the target has two distinct normalized discrete valuations
  trivial on ℚ. Without such places torsion twists can occur, as in the written example of the
  algebraic closure of `ℚ(t)`. Which further target hypotheses force the signed classification when
  two such places are unavailable?
  [Vanishing of twists, Remark (4)](notes/integral.md#5-vanishing-of-twists)
- **Relative reconstruction.** Even when every horizontal place is visible, a graded integral
  automorphism of a relative Milnor ring can escape both signed field formulas and its
  rationalization can escape every scaled field formula (`valuedLine`). In characteristic zero and
  relative transcendence degree one over relatively algebraically closed bases,
  `UnitEquationFiniteness` on both constant subgroups suffices to classify graded rational
  isomorphisms. The integral classification `integral_relative` also assumes `TwoPlaces l L`. The
  exact criteria for these map classifications remain open. The finite-rank implication to `Stable`
  and `UnitEquationFiniteness` is a written consequence of Evertse–Schlickewei–Schmidt.
  [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://annals.math.princeton.edu/2002/155-3/p04)

The rescaling example for `ℚ̄(t)` in Remark 9.29 has no Lean counterpart. The written
calculation rules out naive rational reconstruction with all constants divided out over an
algebraically closed constant field. [Calculation](notes/relative-curves.md)

[milnor-rational-function-field]: https://doi.org/10.1007/BF01425486

The working notes `notes/kronecker.tex` are on the branch `kronecker`.

```
MilnorAlgDep/Kronecker/
  Integral/            the integral theorem (blueprint Section 9); see its README.md
    FunctionField/     curve data for function fields of one variable, Lemma R; see README.md
    Relative/          integral curve reconstruction modulo torsion (Section 11.5)
  PolynomialPair/      Theorem A on ultrapowers and descent
  Rational/            rational reconstruction for curves and characteristic-zero fields of
                       positive transcendence degree over ℚ
  TameValues.lean      tame pairs, rational values (Lemma 9.10)
  Places.lean          the places theorem (Theorem 9.12)
  Additivity.lean      additivity from zeros, poles and the fibre over one (Lemma 9.22)
  NoGo.lean, Tate.lean, Lang/, Rigidity.lean, Kaplansky.lean    (not used by Section 9)
MilnorAlgDep/AlternatingPairs/   alternating maps, rigid elements, tame pairs and ValDer
MilnorAlgDep/Heights/             number fields and global function fields with height (see README.md)
MilnorAlgDep/Milnor/Integral/    integral form of Theorem D, twisted automorphisms, vanishing of
                                 twists (NoTwist.lean)
  Relative/                      K^M_*(L/H), integral Theorems B and D without twist
MilnorAlgDep/Milnor/General/     Theorems C, D and the integral form modulo any subgroup of
                                 constants (see notes/general-constants.md)
```

## Building

The toolchain is pinned in `lean-toolchain`. With [elan](https://github.com/leanprover/elan)
installed:

```bash
python3 -I scripts/check-tauceti-pin.py   # check the Tau Ceti pin (needs `gh`)
lake exe mathlib/cache get                 # download the Mathlib build cache
lake build                                 # builds every file under MilnorAlgDep/
```

The project depends on [Tau Ceti](https://github.com/TauCetiProject/TauCeti), and through it on
Mathlib. Tau Ceti is pinned by commit SHA to a commit at or behind its `security-audit` branch
(the part of its history that has passed its security inspection), with its `lakefile.toml`
reviewed by hand; Mathlib and the toolchain are the ones Tau Ceti pins. Nothing from the Tau
Ceti checkout is run and no Tau Ceti build cache is used: `lake build` compiles the Tau Ceti
modules we import from source. `scripts/check-tauceti-pin.py` checks all this; see the section
"Tau Ceti" in `CLAUDE.md`.

## Checking the axioms

Compile a scratch file such as

```lean
import MilnorAlgDep

#print axioms MilnorAlgDep.theoremA
#print axioms MilnorAlgDep.theoremA_perfect
#print axioms MilnorAlgDep.theoremA_perfect_unique
#print axioms MilnorAlgDep.theoremA_unique
#print axioms MilnorAlgDep.theoremB
#print axioms MilnorAlgDep.theoremC
#print axioms MilnorAlgDep.theoremD
#print axioms MilnorAlgDep.MilnorK.exists_eq_mapEquiv_functionField'
#print axioms MilnorAlgDep.MilnorK.existsUnique_eq_mapEquiv_functionField
#print axioms MilnorAlgDep.MilnorK.eq_of_eq_mapEquiv_or
#print axioms MilnorAlgDep.MilnorK.nonempty_ringEquiv_functionField_iff'
#print axioms MilnorAlgDep.MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff
#print axioms MilnorAlgDep.MilnorKRel.integralTheoremB
#print axioms MilnorAlgDep.MilnorKRel.integralTheoremD
#print axioms MilnorAlgDep.MilnorK.exists_eq_mapEquiv_of_valuationSubring_ne
#print axioms MilnorAlgDep.MilnorK.exists_eq_mapEquiv_functionField_of_charZero
#print axioms MilnorAlgDep.MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic
#print axioms MilnorAlgDep.MilnorK.exists_eq_mapEquiv_of_essFiniteType
#print axioms MilnorAlgDep.MilnorKQ.existsUnique_eq_degScale_comp_map_trdegOne
#print axioms MilnorAlgDep.MilnorKQ.exists_eq_degScale_comp_map_trdegOne
#print axioms MilnorAlgDep.MilnorKQ.existsUnique_eq_degScale_comp_map_charZero
#print axioms MilnorAlgDep.MilnorKQ.exists_eq_degScale_comp_map_charZero
#print axioms MilnorAlgDep.MilnorKQ.nonempty_algEquiv_iff_charZero
#print axioms MilnorAlgDep.MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'
#print axioms MilnorAlgDep.MilnorKQ.exists_eq_degScale_comp_map_functionField'
#print axioms MilnorAlgDep.MilnorKQ.nonempty_algEquiv_functionField_iff'
#print axioms MilnorAlgDep.Kronecker.exists_ringHom_pow_eq_of_polynomial_relation
#print axioms MilnorAlgDep.AlternatingPairs.valuation_or_derivation
#print axioms MilnorAlgDep.AlternatingPairs.existsUnique_valDer_of_isAlternating
#print axioms MilnorAlgDep.theoremC_general
#print axioms MilnorAlgDep.theoremD_general
#print axioms MilnorAlgDep.MilnorKRel.integralTheorem_general
#print axioms MilnorAlgDep.MilnorKRel.exists_eq_mapEquiv_functionField_of_torsion
#print axioms MilnorAlgDep.MilnorKRel.existsUnique_eq_mapEquiv_functionField_of_torsion
#print axioms MilnorAlgDep.MilnorKRel.existsUnique_eq_mapEquiv_functionField_mod_torsion
```

with `lake env lean -DmaxSynthPendingDepth=3 Scratch.lean`. Each line should report
`[propext, Classical.choice, Quot.sound]`.

## More

- [Companion text](https://adamtopaz.github.io/MilnorAlgDep-lean/) with links to the Lean
  declarations for formalized results. Source and build instructions are in `site/`.
- `PLAN.md`: architecture, work packages, and the log of decisions and deviations from the
  blueprint.
- `CLAUDE.md`: conventions for the agents that did the formalization.
