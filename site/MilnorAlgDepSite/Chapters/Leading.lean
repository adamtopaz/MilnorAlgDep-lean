import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep

set_option pp.rawOnError true

#doc (Manual) "The lattice of a model and leading terms" =>
%%%
tag := "sec:leading"
%%%

We keep the assumptions of {ref "sec:levels"}[Chapter 3] and put $`V = V_{L|l}`.
This chapter attaches to every $`v \in V \sm 0` a level, a height in a model $`L_A`, and a
_leading term_ in $`\Omega_A`; leading terms are additive as long as they do not cancel
({cref "lem:leading"}[]).
In characteristic $`0`, read $`L_A = L`: all heights are $`0` and the leading term is the
logarithmic derivative.

The formal statements of this chapter are made for $`p` prime, under the standing assumptions
`(p : ℕ) [Fact p.Prime] [CharP L p] [PerfectField L] [IsRelAlgClosed l L]` of
{ref "sec:levels"}[Chapter 3]; the characteristic $`0` counterparts are in
{ref "ss:model0"}[Section 6.3.1].

_Representatives and levels._
By (V2) every element of $`V` has a representative $`(N, a)` with $`N` prime to $`p`.
The formal proof fixes one for every $`v` (for $`v = 0` it is $`(1, 1)`):

{docstring MilnorAlgDep.IsVRep +hideFields +hideStructureConstructor}

Its fields are `pos : 0 < N`, `coprime : N.Coprime p` and `nsmul_eq : N • v = 〚a〛`.

For $`v \in V \sm 0` with representative $`(N, a)` we put
$`\lev(v) = \lev(a) \in \Lambda(Q_v)`.
This is well defined: if $`(N', a')` is another representative then $`a^{N'} = c\, a'^{N}` with
$`c \in l^\times`, and $`a \approx a^{N'}`, $`a' \approx a'^N` because $`N, N'` are prime to $`p`
({name}`IsVRep.sepEquiv`).
As in {ref "sec:levels"}[Chapter 3] ({cref "ss:elementwise"}[]), only differences of levels are
formalized:

{docstring MilnorAlgDep.levDiffV}

{docstring MilnorAlgDep.levDiffV_eq}

The blueprint notes $`\lev(pv) = \lev(v) + 1` and $`\lev(-v) = \lev(v)`.
The formal proof has one rule for all rational multiples, which gives these two and
$`\lev(Nv) = \lev(v)` for $`N` prime to $`p` ({name}`levDiffV_p_nsmul_left`,
{name}`levDiffV_neg_left`, {name}`levDiffV_nsmul_left`):

{docstring MilnorAlgDep.levDiffV_smul_left}

_Proof._
Write $`q = p^j A/B` with integers $`A, B` prime to $`p` ({name}`exists_eq_zpow_mul_div`, also
used for {cref "lem:unique"}[]).
If $`(M, b)` represents $`v`, then $`(BM, \Frob^j(b^A))` represents $`qv`, and
$`\lev \Frob^j(b^A) = \lev(b^A) + j = \lev(b) + j`.

Heights are treated in the same way.
For a transcendence basis $`B`, the height of $`v \neq 0` is the height of a representative
({name}`hgtV_eq`); for $`v, w` in one point, $`\hgt(v) - \hgt(w) = \lev(v) - \lev(w)`
({name}`hgtV_sub_hgtV`), and in particular $`\hgt(qv) = \hgt(v) + v_p(q)` ({name}`hgtV_smul`).

{docstring MilnorAlgDep.hgtV}


# The lattice of a model
%%%
tag := "ss:lattice"
%%%

Let $`A` be a transcendence basis of $`L|l`.
For $`v \in V \sm 0` let $`\hgt_A(v) = \hgt_A(\lev v) = \lev(v) - \lambda_A(Q_v) \in \Gamma` be
its _height_ in the model $`L_A`, and put
$$`W_A = \{0\} \cup \{ v \in V \sm 0 : \hgt_A(v) \geq 0 \}.`
(If $`\Gamma = 0` then $`L_A = L`, all heights are $`0` and $`W_A = V`.)
If $`v, w \in V \sm 0` are algebraically dependent, then $`Q_v = Q_w` and
$$`\hgt_A(v) - \hgt_A(w) = \lev(v) - \lev(w), \qquad \text{(eq:htlev)}`
which does not depend on $`A` ({name}`hgtV_sub_hgtV`).

:::lem "5.1" (tag := "lem:W")
* *(a)* $`W_A` is a subgroup of $`V`, and there is a homomorphism
  $`\dlog_A \colon W_A \to \Omega_A` such that $`\dlog_A(v) = N^{-1}\, da/a` for every
  representative $`(N, a)` of $`v \in W_A \sm 0`.
* *(b)* For $`v \in W_A \sm 0`: $`\dlog_A(v) \neq 0` if and only if $`\hgt_A(v) = 0`, and then
  $`L_A \cdot \dlog_A(v) = \omega_A(Q_v)`.
* *(c)* If $`\Gamma = 0`, then $`W_A = V` and $`\dlog_A` is injective.
  If $`\Gamma = \ZZ`, then $`\ker(\dlog_A) = pW_A`, $`V = \bigcup_j p^{-j} W_A` and
  $`\bigcap_j p^j W_A = 0`.
* *(d)* If $`v_1, \dots, v_m \in V` are algebraically independent, with representatives
  $`(N_i, a_i)`, and $`a_1, \dots, a_m \in A`, then $`\hgt_A(v_i) = 0` for all $`i` and
  $`\dlog_A(v_1), \dots, \dlog_A(v_m)` are linearly independent over $`L_A`.
:::

Here $`\omega_A(Q)` is the line of the point $`Q` in $`\Omega_A` ({cref "def:height"}[]); for
$`\Gamma = 0` it is $`L\, da` for any $`a \in Q \sm l`.
The case $`\Gamma = 0` is formalized separately, with $`\Omega_{L|l}` and the logarithmic
derivative {name}`dlog` ({ref "ss:model0"}[Section 6.3.1]).
For $`\Gamma = \ZZ` the formal statements are made for an arbitrary transcendence basis `B`
(`MilnorAlgDep/CharP/DLogA.lean`).

_The group W._
The formal definition of $`W` does not mention heights: $`W` is the set of elements of $`V` having
a representative $`(N, a)` with $`a \in L_A`.
With this definition $`W` is visibly a subgroup (if $`Nv = [a]` and $`Mw = [b]`, then
$`NM(v + w) = [a^M b^N]`), and by {cref "lem:pointsmodel"}[] (a) it is the blueprint's $`W`:

{docstring MilnorAlgDep.W}

{docstring MilnorAlgDep.mem_W_iff}

_Proof._
A transcendental element of $`L` lies in $`L_A` if and only if its height is non-negative
({name}`mem_model_iff_hgt_nonneg`).
It remains to see that if some representative $`(N, a)` of $`v` has $`a \in L_A`, then so does the
chosen one $`(N', a')` ({name}`vRep_mem_model`): by (V2), $`a'^N = c\, a^{N'}` with
$`c \in l^\times`, so $`a'` is a root of $`X^N - c\,a^{N'} \in L_A[X]`, which is separable because
$`N` is prime to $`p`; hence $`a' \in L_A` by {cref "lem:model"}[] (b).

_The logarithmic derivative._
On $`L_A` we have $`\dlog y = y^{-1}\, dy \in \Omega_A` ({name}`modelDLog`, which is $`0`
outside $`L_A` by convention), and $`\dlog_A` is defined with any representative in $`L_A`; it is
$`0` outside $`W`.

{docstring MilnorAlgDep.dlogA}

{docstring MilnorAlgDep.dlogA_eq}

_Proof of {cref "lem:W"}[] (a)–(c) for $`\Gamma = \ZZ` (as formalized)._
(a) If $`(N, a)` and $`(N', a')` are representatives of $`v` with $`a, a' \in L_A`, then
$`a^{N'} = c\, a'^{N}` with $`c \in l^\times`, so $`N' \dlog a = N \dlog a'`, as $`\dlog c = 0`.
So $`\dlog_A` is well defined ({name}`dlogA_eq`).
If $`(N, a)` and $`(M, b)` represent $`v, w \in W` with $`a, b \in L_A`, then $`(NM, a^M b^N)`
represents $`v + w`, and $`\dlog(a^M b^N) = M \dlog a + N \dlog b`; so $`\dlog_A` is additive
({name}`dlogA_add`), and it is a homomorphism $`W \to \Omega_A` ({name}`dlogAHom`).

(b) Let $`v \in W \sm 0` with chosen representative $`(N, a)`, so $`a \in L_A`.
Then $`\dlog_A(v) = N^{-1} a^{-1}\, da` is non-zero if and only if $`da \neq 0`, that is, if and
only if $`a` is a model generator, $`\hgt(v) = 0` ({cref "lem:pointsmodel"}[] (b),
{name}`hgt_eq_zero_iff`); and then $`L_A \dlog_A(v) = L_A\, da = \omega_A(Q_v)`
({name}`omega_eq_span_of_hgt_eq_zero`).

{docstring MilnorAlgDep.dlogA_ne_zero_iff}

{docstring MilnorAlgDep.span_dlogA_eq_omega}

(c) All three statements follow from $`\hgt(qv) = \hgt(v) + v_p(q)` ({name}`hgtV_smul`).
If $`v \in W \sm 0` and $`\dlog_A(v) = 0`, then $`\hgt(v) > 0` by (b), so $`p^{-1} v` has
non-negative height and lies in $`W`; conversely $`\dlog_A(pw) = p \dlog_A(w) = 0`, as $`L_A` has
characteristic $`p`.
If $`v \neq 0`, then $`p^j v \in W` as soon as $`j \geq -\hgt(v)`.
If $`v = p^j w_j` with $`w_j \in W` for every $`j`, then $`\hgt(v) = \hgt(w_j) + j \geq j` for every
$`j`, which is impossible unless $`v = 0`.

{docstring MilnorAlgDep.dlogA_eq_zero_iff}

{docstring MilnorAlgDep.exists_pow_nsmul_mem_W}

{docstring MilnorAlgDep.eq_zero_of_forall_mem_pow_nsmul_W}

(d) Each $`a_i` lies in $`A \subset L_A` and $`da_i \neq 0` by {cref "lem:model"}[] (a), so
$`\hgt_A(v_i) = 0` by {cref "lem:pointsmodel"}[] (b), and $`\dlog_A(v_i) = N_i^{-1} a_i^{-1}\, da_i`
is a non-zero multiple of the basis element $`da_i`; the $`a_i` are pairwise distinct.

Every algebraically independent subset of $`L` over $`l` is contained in a transcendence basis
(Mathlib's `exists_isTranscendenceBasis_superset`).
So by (d), for algebraically independent $`v_1, \dots, v_m \in V` there is a transcendence basis
$`A` such that all $`v_i` have height $`0` and $`\dlog_A(v_1), \dots, \dlog_A(v_m)` are linearly
independent; such an $`A` is _adapted_ to $`v_1, \dots, v_m`.
The formal statement combines (d) with this extension, for the chosen representatives:

{docstring MilnorAlgDep.exists_trBasis_dlogA}

{docstring MilnorAlgDep.exists_trBasis_pair}

# Leading terms
%%%
tag := "ss:leading"
%%%

For $`v \in V \sm 0` of height $`h = \hgt_A(v)` the element $`p^{-h} v` has height $`0`
({name}`hgtV_zpow_smul`), and we call
$$`\sigma_A(v) = \dlog_A(p^{-h} v) \in \Omega_A`
the _leading term_ of $`v` in the model $`L_A`.
(If $`\Gamma = 0` then $`h = 0` and $`\sigma_A = \dlog_A`.)
By {cref "lem:W"}[] (b),
$$`\sigma_A(v) \neq 0 \qquad \text{and} \qquad L_A\, \sigma_A(v) = \omega_A(Q_v);
  \qquad \text{(eq:sigma)}`
in particular the leading terms of algebraically dependent elements are proportional.
In Lean the leading term is {name}`symbolV`, and (eq:sigma) is stated in the form in which it is
used:

{docstring MilnorAlgDep.symbolV}

{docstring MilnorAlgDep.symbolV_ne_zero}

{docstring MilnorAlgDep.symbolV_mem_span}

:::lem "5.2" (title := "Leading terms") (tag := "lem:leading")
Let $`v_1, v_2, v_3 \in V \sm 0` with $`v_1 + v_2 = v_3`.
Let $`h_i = \hgt_A(v_i)` and $`m = \min(h_1, h_2, h_3)`, and put $`\sigma_i = \sigma_A(v_i)` if
$`h_i = m` and $`\sigma_i = 0` if $`h_i > m`.
Then $`\sigma_1 + \sigma_2 = \sigma_3`, and at least two of $`h_1, h_2, h_3` are equal to $`m`.
Moreover:

* *(a)* If $`S \subset \Omega_A` is a subspace with $`\sigma_A(v_1), \sigma_A(v_2) \in S` and
  $`\sigma_A(v_3) \notin S`, then $`h_1 = h_2 < h_3`.
* *(b)* If the line $`L_A\, \sigma_A(v_2)` is different from $`L_A\, \sigma_A(v_1)` and from
  $`L_A\, \sigma_A(v_3)`, then $`h_1 = h_3 \leq h_2`.
:::

{docstring MilnorAlgDep.ite_symbolV_add}

_Proof._
The elements $`p^{-m} v_i` have heights $`h_i - m \geq 0`, so they lie in $`W_A`
({name}`zpow_smul_mem_W`), and $`p^{-m} v_1 + p^{-m} v_2 = p^{-m} v_3`.
Apply the homomorphism $`\dlog_A`.
If $`h_i = m` then $`\dlog_A(p^{-m} v_i) = \sigma_A(v_i)`.
If $`h_i > m` then $`p^{-m} v_i` has positive height, so it lies in $`pW_A = \ker \dlog_A`
({name}`dlogA_eq_zero_of_hgtV_pos`; the formal proof uses {cref "lem:W"}[] (b) directly).
This gives $`\sigma_1 + \sigma_2 = \sigma_3` ({name}`dlogA_zpow_smul`).
By (eq:sigma), $`\sigma_i \neq 0` for every $`i` with $`h_i = m`, and there is such an $`i`; a
relation with exactly one non-zero term is impossible, so at least two of the $`h_i` are equal to
$`m`.

(a) If $`h_3 = m`, then $`\sigma_A(v_3) = \sigma_1 + \sigma_2 \in S`, which is excluded.
So $`h_3 > m` and $`h_1 = h_2 = m`.

(b) If $`h_2 > m`, then $`h_1 = h_3 = m`.
Let $`h_2 = m`, so that $`\sigma_A(v_2) = \sigma_3 - \sigma_1`.
If exactly one of $`\sigma_1, \sigma_3` were non-zero, the line of $`\sigma_A(v_2)` would be that
of $`\sigma_A(v_1)` or of $`\sigma_A(v_3)`.
Hence both are non-zero and $`h_1 = h_3 = m`.

The formal statements of (a) and (b) record the conclusions that are used, $`h_1 < h_3` and
$`h_1 = h_3`.
In (b) the hypothesis is stated with subspaces $`S_1, S_2, S_3` containing the leading terms and
meeting as $`S_1 \cap S_2 = S_2 \cap S_3 = 0`; for the lines through the (non-zero) leading terms
this says that the second line differs from the other two.
In Lean, $`m` may be any integer at most the three heights, which is the form the proofs below
need.

{docstring MilnorAlgDep.hgtV_lt_of_add_eq}

{docstring MilnorAlgDep.hgtV_eq_of_add_eq}

:::rmk "5.3" (title := "Frobenius-graded differentials") (tag := "rem:graded")
Let $`\Gamma = \ZZ`.
{cref "lem:leading"}[] can be phrased as follows.
Let $`\mathcal D = L\{\Phi, \Phi^{-1}\}` be the ring of twisted Laurent polynomials, with
$`\Phi c = c^p \Phi` for $`c \in L`; it is graded by the degree in $`\Phi`, and every non-zero
homogeneous element is a unit.
Let $`\Omega_A^\Phi = \mathcal D \otimes_{L_A} \Omega_A`, a graded left $`\mathcal D`-module which
is free on the elements $`da`, $`a \in A`, and for $`v \in V \sm 0` of height $`h` put
$`\dlog^\Phi_A(v) = \Phi^h \otimes \sigma_A(v)`, a homogeneous element of degree $`h`.
Then $`\dlog_A^\Phi(pv) = \Phi\, \dlog_A^\Phi(v)`.
If $`v, w` are algebraically dependent, then $`\dlog^\Phi_A(w) = \mu\, \dlog^\Phi_A(v)` for a
homogeneous unit $`\mu` of $`\mathcal D`, whose degree $`\lev(w) - \lev(v)` does not depend on
$`A`.
And {cref "lem:leading"}[] says that $`\dlog_A^\Phi` is additive on leading terms: if
$`v_1 + v_2 = v_3`, then the component of degree $`m = \min_i \hgt_A(v_i)` of
$`\dlog_A^\Phi(v_1) + \dlog_A^\Phi(v_2) - \dlog_A^\Phi(v_3)` vanishes.
So $`\Omega^\Phi_A` plays the role of $`\Omega_{L|l}` in characteristic $`0`: multiplication by
$`p` on the $`p`-divisible group $`V` becomes the invertible operator $`\Phi` instead of the
scalar $`p = 0`, at the price that $`\dlog^\Phi_A` is not a homomorphism.
In this language, Step A ({ref "sec:stepA"}[Section 6.2]) shows that the factor $`\mu(x)` with
$`\dlog_A^\Phi \psi(1-x) = \mu(x)\, \dlog^\Phi_A \psi(x)` has degree $`0`.
:::

The remark is not used, and not formalized.
