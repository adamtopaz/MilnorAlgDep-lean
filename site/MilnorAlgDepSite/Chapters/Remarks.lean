import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep

set_option pp.rawOnError true

#doc (Manual) "Remarks" =>
%%%
tag := "sec:remarks"
%%%

This chapter discusses the hypotheses, open questions and proof structure of Theorems A–D.
It also records changes to hypotheses in the formalization.

# The hypotheses of Theorem A
%%%
tag := "ss:hypotheses"
%%%

:::rmk "8.1" (title := "The hypotheses")
(A1) cannot be dropped: if $`v` is a valuation of $`K` and $`\chi \colon \Gamma_v \to V_{L|l}` is
any homomorphism, then $`\psi = \chi \circ v` satisfies $`\psi(1-x) \in \{0, \psi(x)\}` whenever
$`\psi(x) \neq 0`, so the dependence condition in (A2) holds trivially.
Without the kernel hypothesis, classifying the maps in {cref "thm:A"}[] remains open.
{cref "thm:valder"}[] treats the linear-dependence condition over a coefficient field $`E`
with $`2\ne0`. It produces a valuation or a logarithmic derivation of a valuation.
(A3) excludes the homomorphisms whose image lies in a single point.
In the proof of Theorem A, hypothesis (A4) is used only in {cref "lem:nosmall"}[], to extract
roots of order a power of the characteristic of $`K` when $`\chr L > 0`; the proof of
{cref "thm:C"}[] uses it once more, in {cref "lem:kprime"}[].
:::

For the example: $`\psi(x) \neq 0` forces $`v(x) \neq 0`; if $`v(x) > 0` then $`v(1-x) = 0`, and if
$`v(x) < 0` then $`v(1-x) = v(x)`.
In the formal statement of (A2), "dependent" includes the case that one of the two elements is
$`0` ({cref "ss:reading"}[]), so such a $`\psi` satisfies the formal (A2) as well.

When $`\chr L = 0`, (A4) is vacuous.
In the formal proof of {cref "lem:nosmall"}[], (A4) gives the $`q^N`-th roots
({name}`CharPHyp.exists_pow_eq`).
The formal reduction to a perfect field $`K` also uses (A4), to know that the characteristic of
$`K` is a prime $`q` when $`\chr L > 0` ({name}`theoremA_perfect_aux`); this use comes from the
way the formal proof is organized and could be avoided by a case split on $`\chr K`.

# Open points
%%%
tag := "ss:open"
%%%

:::rmk "8.2" (title := "Open points")
* *(1)* It is not known whether there is a homomorphism $`\psi` satisfying (A1)–(A3) with
  $`\chr K = 0 < \chr L`.
  In the proof of Theorem A, hypothesis (A4) enters only through {cref "lem:nosmall"}[];
  {cref "lem:small"}[] and {cref "lem:mixed"}[] hold without it.
* *(2)* {cref "thm:C"}[] assumes $`K \neq k_0`.
  For fields algebraic over the prime field, $`\Kr_*` vanishes in positive degrees in positive
  characteristic. In characteristic zero, the prime-transposition example in
  {cref "rem:generalcounterexamples"}[] excludes the unrestricted description of isomorphisms.
:::

The formal statements keep these hypotheses: (A4) is `ringChar L ≠ 0 → ringChar K ≠ 0`, and
{name}`theoremC` assumes an element of $`K` transcendental over the prime field.
In the formal proof, too, {cref "lem:small"}[] and {cref "lem:mixed"}[]
({name}`CharPHyp.n_lt_n_mul`, {name}`CharPHyp.n_mul_eq`) do not use (A4) (the field `K` is not
assumed perfect there), while {name}`CharPHyp.not_vAlgIndep_of_pos` assumes `[PerfectField K]`
and uses (A4).
An earlier version of the blueprint had a further open point, whether {cref "thm:A"}[] holds with
two elements in positive characteristic; it is settled by the proof of {cref "prop:levels"}[] in
{ref "sec:stepA"}[Section 6.2].

# On formalization
%%%
tag := "ss:onformalization"
%%%

:::rmk "8.3" (title := "On formalization")
The logical structure is as follows.
{ref "sec:conv"}[Chapter 2] is standard field theory.
{ref "sec:levels"}[Chapters 3]–{ref "sec:leading"}[5] concern a single extension $`L|l` in
characteristic $`p` and are used only through {cref "lem:normalized"}[] (uniqueness
of level triples), {cref "lem:pointsmodel"}[] (points in a model), {cref "lem:W"}[] (the lattice
of a model) and {cref "lem:leading"}[] (leading terms).
Level triples enter the proof of Theorem A only in {cref "lem:theta"}[], and leading terms only
in {cref "lem:small"}[] and {cref "lem:mixed"}[].
In characteristic $`0` the proof of Theorem A consists of
Lemmas {cref "lem:onevar"}[6.6]–{cref "lem:tconst"}[6.8], {cref "prop:tau"}[], {cref "lem:R"}[],
Lemmas {cref "lem:tauinQ"}[6.10], {cref "lem:theta"}[6.11], the first case of
{cref "prop:rational"}[] and {cref "lem:unique"}[], with $`F = L`, $`K_0 = K`,
$`\mathcal N = k^\times`, $`\Delta = \dlog \circ \psi`; the only facts about differentials needed
are that algebraically dependent elements have proportional differentials and that $`da = 0`
implies $`a \in l`.
{ref "sec:K"}[Chapter 7] needs, in addition, the extension of valuations.
The appendix is not used.
:::

{ref "sec:formalization"}[Chapter 14] describes the formalization itself.
The dependency structure above is confirmed by the formal proof: the declarations that formalize
Lemmas A.1–A.5 themselves ({name}`not_linearIndependent_modelD_of_not_algebraicIndependent`, the
trichotomy lemmas such as {name}`IsNormalized.trichotomy_lt`, {name}`quadrangle`,
{name}`CharPHyp.c_eq_ν`, {name}`CharPHyp.c_add_c`) do not occur among those that {name}`theoremA`
depends on.
(Some declarations shown in {ref "sec:app"}[Appendix A] are used: the identity
{name}`CharPHyp.ψK_add` in {cref "lem:K0"}[] (a), and {name}`CharPHyp.n_inv_nonneg_of_n_eq_zero`
in (eq:defect).)
Of {cref "lem:normalized"}[], the formal proof of {cref "lem:theta"}[] uses the uniqueness part
(b) ({name}`IsNormalized.isNormalized_iff`) and an explicit normalized triple
({name}`isNormalized_mul`); the existence part (a) is not needed.
In characteristic $`0` the formal proof needs one more fact about differentials, (S2) for a point
$`Q_a`, which gives $`\mu(x) \in Q_x` and the derivation to which the eigenvalue lemma is applied
({cref "ss:model0"}[]), as in the blueprint's own proofs of {cref "lem:K0"}[] and
{cref "lem:tauinQ"}[].

# What the formalization adds
%%%
tag := "ss:formalAdds"
%%%

Lean checks the reconstruction theorems. {ref "sec:formalization"}[Chapter 14] gives
declarations for component results and records replacements and partial formalizations.
Some of the written proofs use alternative arguments.
Lean replaces Lemma 3.1 with a differential criterion ({cref "ss:sepcrit"}[]) and checks
Lemma 4.2 (b) for the case $`j = 0` used in the proof. Remarks 5.3 and A.6 are expository.
The rescaling example in {cref "rem:notcovered"}[] and the counterexamples in
{cref "rem:generalcounterexamples"}[] are written arguments, not formalized.
{cref "cor:rationalcharzero"}[] gives the integral isomorphism criterion in characteristic
zero and positive transcendence degree, while the examples delimit the classification of maps.
For number fields, {cref "thm:heightreconstruction"}[] uses height on the degree-one group
of the integral ring modulo subgroups of roots of unity.
The Gaussian exchange in {cref "ex:heightexchange"}[] is formalized.
The scale-one argument in {cref "rem:heightscale"}[] is not formalized.
The proof of {cref "prop:levels"}[] by leading terms was found while formalizing the earlier
version of the blueprint with three independent elements.

_Hypotheses that are not needed._

* {cref "lem:trichotomy"}[] (c): $`i \leq j` implies $`k \geq i`; neither $`i = j` nor
  $`\omega_A(P) = \omega_A(Q)` is needed ({name}`IsNormalized.hgt_le_of_hgt_le`).
  The example after {cref "lem:lax"}[] requires distinct points ({cref "ss:lax"}[]).
* {cref "lem:lax"}[]: the lines of the points of any algebraically dependent family of
  transcendental elements are linearly dependent; the points need not be distinct
  ({name}`not_linearIndependent_modelD_of_not_algebraicIndependent`).
  The underlying fact, that algebraically dependent elements have linearly dependent
  differentials, holds for any extension of a perfect field, without models
  ({name}`algebraicIndependent_of_linearIndependent_kaehler_D`).
  So propagation needs no distinctness of the point $`X`.
* {cref "lem:quadrangle"}[]: the incidences $`G \notin \{A, C, D, E\}` and
  $`H \notin \{A, B, C, G\}`, which the blueprint proves first, and $`G \neq B`, which the line
  $`\la B, G \ra` requires and which the blueprint proves in {cref "lem:cocycle"}[], are
  consequences of the proof; only the inclusion half of propagation is used.
  Accordingly, the proof of {cref "lem:cocycle"}[] uses (eq:sum) only in the form "$`Q_{x+y}` lies
  on $`\la Q_x, Q_y \ra`", which holds without a hypothesis on $`x/y`
  ({name}`CharPHyp.isAlgebraic_ρ_add`).
* {cref "lem:symbols"}[] (a) does not need $`l` to be relatively algebraically closed
  ({name}`symbol_ne_zero_of_algebraicIndependent` does not assume it).
* {cref "thm:D"}[]: the inverse of a graded isomorphism $`\varphi` is automatically graded,
  because the rational Milnor rings are direct sums of their homogeneous parts
  ({name}`MilnorKQ.gradedAlgebra`), so a bijective graded homomorphism maps each $`\Kr_n(K)`
  onto $`\Kr_n(L)` ({name}`MilnorKQ.IsGraded.symm`); {name}`theoremD` only assumes that
  $`\varphi` is graded.
* The uniqueness statements need less than the blueprint assumes: {name}`theoremA_perfect_unique`
  only needs $`\psi \neq 0`, and {name}`theoremB_unique` and {name}`theoremC_unique` do not
  assume $`r' \neq 0`.
* In characteristic $`0` the proof of {cref "thm:A"}[] needs no reduction to a perfect field
  $`K` ({name}`theoremA_perfect_of_charZero` holds for any field $`K`).
* {cref "thm:B"}[] and {cref "thm:C"}[] only need $`L` to be perfect: as
  {name}`theoremA_perfect` allows any field $`K`, so do {name}`theoremB` and {name}`theoremC`.
* Step B needs no hypothesis beyond (H0)–(H3) ({ref "ss:stepB"}[Section 6.4]).

_Steps that can be shortened._

* {cref "lem:leading"}[] (a), (b): only the conclusions $`h_1 < h_3` and $`h_1 = h_3` are used.
* (eq:defect): $`n(1/s) \geq 0` for $`n(s) = 0` follows from the separability of $`e/a` over
  $`l(a)`, without an adapted model ({name}`CharPHyp.n_inv_nonneg_of_n_eq_zero`).
* {cref "prop:rational"}[]: the integers $`r_j` need not be compatible; of the factorization of the
  norm only one valuation is needed, and the degree (the order at $`\infty`) will do; and the
  factorization $`MN = p^\beta n'` is unnecessary ({ref "ss:stepCP"}[Section 6.6.2]).
* Representatives "with a common $`N`" are only needed in {cref "lem:gauge"}[] (appendix); in
  {cref "lem:K0"}[], {cref "lem:tauinQ"}[] and {cref "lem:theta"}[] the formal proofs use the
  chosen representatives, with different denominators.

_Tools that are avoided._

* Lemma 3.1, and with it unique factorization and Gauss' lemma in the proofs of Chapters 3–5: the
  separability criterion of {cref "ss:sepcrit"}[] replaces it.
* Gauss' lemma in the eigenvalue lemma ({cref "lem:R"}[]), which uses the minimal polynomial
  instead.
* The discrete valuation in the proof of (S3), replaced by the perfect core.
* The relative algebraic closure of $`l(a)` in the proof of {cref "lem:symbols"}[] (a).
* Unique factorization in $`l[s]` in the proof of {cref "prop:rational"}[]: the degree of a
  rational function replaces the order at $`s` ({name}`exists_dvd_sub_of_forall_pow_eq`).
* The irreducible polynomial relation of a triple in the proof of {cref "lem:gauge"}[]: normality
  is checked by the determinants of the differentials in the model of two elements
  ({name}`isNormalized_of_coords`).

So no formal proof argues with Gauss' lemma, unique factorization or the irreducible polynomial
relation of several elements; the norm of a finite extension is used once, in
{cref "prop:rational"}[].
