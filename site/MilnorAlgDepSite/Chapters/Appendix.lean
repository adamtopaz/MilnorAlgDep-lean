import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep

set_option pp.rawOnError true

#doc (Manual) "Appendix A: Level triples in a model" =>
%%%
tag := "sec:app"
number := false
%%%

This is Appendix A of the blueprint, and its statements are numbered A.1–A.6 as there.
It records further facts about levels: how the lines of collinear points in a model reflect their
level triple, and a compatibility of level triples in a plane.

*This appendix is not used in the proofs of Theorems A–D.*
All its lemmas are formalized, and the declarations that formalize Lemmas A.1–A.5 themselves
({name}`not_linearIndependent_modelD_of_not_algebraicIndependent`, the trichotomy lemmas,
{name}`quadrangle`, {name}`CharPHyp.c_eq_ν`, {name}`CharPHyp.c_add_c`) do not occur among those
that {name}`theoremA` depends on (checked by walking the dependencies of {name}`theoremA`).
Two auxiliary declarations shown below are used elsewhere: {name}`CharPHyp.ψK_add`, in
{cref "lem:K0"}[] (a), and {name}`CharPHyp.n_inv_nonneg_of_n_eq_zero`, in (eq:defect).
In an earlier version of the blueprint they were used to prove {cref "prop:levels"}[], under the
stronger hypothesis that there are three $`\psi`-independent elements; see Remark A.6.
We keep the assumptions and the notation of Chapters 3–5.

# A.1 The lax property and the trichotomy
%%%
tag := "ss:lax"
%%%

:::lem "A.1" (title := "Lax property") (tag := "lem:lax")
If $`P_1, \dots, P_m` are distinct points with $`\rk\{P_1, \dots, P_m\} < m`, then the lines
$`\omega_A(P_1), \dots, \omega_A(P_m)` are linearly dependent.
:::

The proof is that of the general fact of {cref "ss:lax-general"}[] (algebraically dependent
elements have dependent differentials), applied to $`E = L_B`; in a model it reads:

{docstring MilnorAlgDep.algebraicIndependent_of_linearIndependent_modelD}

For points:

{docstring MilnorAlgDep.not_linearIndependent_modelD_of_not_algebraicIndependent}

_Proof._
Let $`y_k^0 = \Frob^{-\hgt(y_k)}(y_k)` be the canonical model generators.
If their differentials were linearly independent in $`\Omega_B`, the $`y_k^0` would be
algebraically independent, and so would the $`y_k`, because each $`y_k` is algebraic over
$`l(y_k^0)` and conversely ({name}`algebraicIndependent_of_isAlgebraic_adjoin`).

The formal statement covers any algebraically dependent family of transcendental elements: the
points need not be distinct.
The lax property is used in the following form, which the blueprint calls _propagation_: if a
point $`X` is collinear with $`P, Q` and also with $`R, S`, where
$`\omega_A(P) \neq \omega_A(Q)`, $`\omega_A(R) \neq \omega_A(S)` and the planes
$`\omega_A(P) + \omega_A(Q)` and $`\omega_A(R) + \omega_A(S)` are distinct, then $`\omega_A(X)` is
the intersection of these two planes.

{docstring MilnorAlgDep.omega_le_sup_of_isAlgebraic}

{docstring MilnorAlgDep.omega_eq_inf_of_isAlgebraic}

_Proof._
If $`x` is algebraic over $`l(q, r)`, the family $`(x, q, r)` is algebraically dependent, so by the
lax property the differentials of the model generators of $`Q_x, Q_q, Q_r` are linearly
dependent.
Those of $`Q_q` and $`Q_r` are linearly independent, since they span distinct lines; so the first
one lies in the plane they span.
A line contained in two distinct planes is their intersection
({name}`span_singleton_eq_inf_of_le`, a dimension count).
No distinctness of $`X` from the other points is needed.
Only the first half, the inclusion, is used, in the proof of {cref "lem:quadrangle"}[].

When $`\Gamma \neq 0` the converse of {cref "lem:lax"}[] fails: if $`a, b \in A` are distinct,
then $`Q_a` and $`Q_{a + \Frob(b)}` are distinct points with the same line $`L_A\, da`.
(For $`a = b` the element $`a + a^p` lies in $`Q_a`. This example is not formalized.)
The next lemma describes exactly what happens on a collinear triple.

:::lem "A.2" (title := "Trichotomy") (tag := "lem:trichotomy")
Let $`P, Q, R` be distinct collinear points and let $`(i, j, k) \in \Gamma^3` be the heights of a
level triple $`(\alpha, \beta, \gamma)` of $`(P, Q, R)`.

* *(a)* If $`i < j`, then $`k = i` and $`\omega_A(R) = \omega_A(P)`.
* *(b)* If $`i = j` and $`\omega_A(P) \neq \omega_A(Q)`, then $`k = i`, and $`\omega_A(R)` is
  contained in $`\omega_A(P) + \omega_A(Q)` and different from $`\omega_A(P)` and $`\omega_A(Q)`.
* *(c)* If $`i = j` and $`\omega_A(P) = \omega_A(Q)`, then $`k \geq i`.
* *(d)* Conversely, if $`\omega_A(P), \omega_A(Q), \omega_A(R)` are pairwise distinct, then
  $`(\lambda_A(P), \lambda_A(Q), \lambda_A(R))` is a level triple of $`(P, Q, R)`, i.e.
  $`i = j = k`.
:::

In Lean a level triple of $`(P, Q, R)` is given by a normalized triple $`(x, y, z)`, its heights
are the heights $`(\hgt x, \hgt y, \hgt z)` of its elements, and $`\omega_A(P)` is
{name}`omega` `l p B x`.
The case $`i > j` is (a)–(c) with $`P` and $`Q` exchanged ({name}`IsNormalized.swap₁₂`).

{docstring MilnorAlgDep.IsNormalized.trichotomy_lt}

{docstring MilnorAlgDep.IsNormalized.trichotomy_eq_of_omega_ne}

{docstring MilnorAlgDep.IsNormalized.hgt_le_of_hgt_le}

The blueprint's statement of (c) is {name}`IsNormalized.trichotomy_eq_of_omega_eq`, which
is deduced from it.
Part (d) has two forms: model generators with distinct lines form a normalized triple, and the
elements of a normalized triple with distinct lines have equal heights.

{docstring MilnorAlgDep.isNormalized_of_hgt_eq_zero}

{docstring MilnorAlgDep.IsNormalized.hgt_eq_of_omega_ne}

_Proof (as formalized)._
A diagonal twist $`(x, y, z) \mapsto (\Frob^{-i} x, \Frob^{-i} y, \Frob^{-i} z)` preserves
normalized triples ({name}`IsNormalized.frobZ_iff`) and lines ({name}`omega_frobZ`), and shifts all
heights by $`-i` ({name}`hgt_frobZ`); so in (a)–(c) we may assume $`i = 0 \leq j`.
Then $`x` is a model generator, $`y \in L_B` by {cref "lem:pointsmodel"}[] (a), and $`z \in L_B` by
{cref "lem:model"}[] (b), being separable over $`l(x, y) \subset L_B`.
Since each of $`x, y, z` is separable over the field generated by the other two, (S2) in $`L_B`
shows that each of $`dx, dy, dz` lies in the span of the other two
({name}`IsNormalized.modelD_mem_sup`).
This replaces the blueprint's relation $`f_X\, dx + f_Y\, dy + f_Z\, dz = 0` with non-zero
coefficients, which came from the irreducible relation and Lemma 3.1.
By {cref "lem:pointsmodel"}[] (b), $`dx \neq 0`, and $`dy = 0` if and only if $`j > 0`.

(a) If $`j > 0`, then $`dy = 0`, so $`dx \in L_B\, dz`.
As $`dx \neq 0`, also $`dz \neq 0` and $`L_B\, dz = L_B\, dx`.
So $`z` is a model generator, $`k = 0`, and $`\omega_A(R) = L_B\, dz = L_B\, dx = \omega_A(P)`.

(b) If $`j = 0` and $`\omega_A(P) \neq \omega_A(Q)`, then $`dx, dy` are non-zero and span distinct
lines.
If $`dz = 0`, then $`dx \in L_B\, dy`, which is impossible; so $`z` is a model generator, $`k = 0`,
and $`\omega_A(R) = L_B\, dz \subset L_B\, dx + L_B\, dy`.
If $`\omega_A(R) = \omega_A(P)`, then $`dy \in L_B\, dx + L_B\, dz = L_B\, dx`, which is impossible;
similarly $`\omega_A(R) \neq \omega_A(Q)`.

(c) $`z \in L_B` means $`k \geq 0 = i`.
This only used $`j \geq 0`: so $`i \leq j` implies $`i \leq k`, and the hypotheses $`i = j` and
$`\omega_A(P) = \omega_A(Q)` of the blueprint are not needed.

(d) Let $`x, y, z` be model generators of $`P, Q, R` with pairwise distinct lines.
Then $`dx, dy, dz` are non-zero and pairwise linearly independent
({name}`linearIndependent_pair_of_span_singleton_ne`), so $`(x, y, z)` is normalized by
{name}`isNormalized_of_linearIndependent_modelD`: for instance $`z` is separable over $`l(x, y)`
by the separability criterion, because $`dx, dy` are linearly independent.
So $`(\lambda_B(P), \lambda_B(Q), \lambda_B(R))` is a level triple.
If $`(x, y, z)` is any normalized triple of the three points, compare it with the normalized triple
of canonical model generators $`(x_0, y_0, z_0)`: by {cref "lem:normalized"}[] (b),
$`\lev x - \lev x_0 = \lev y - \lev y_0 = \lev z - \lev z_0`, and these differences are
$`\hgt x, \hgt y, \hgt z`.
(The blueprint argues with Lemma 3.1 (b), (c) for the irreducible relation of $`(x, y, z)`.)

# A.2 The quadrangle lemma
%%%
tag := "sec:quadrangle"
%%%

:::lem "A.3" (title := "Quadrangle") (tag := "lem:quadrangle")
Let $`A, B, C` be non-collinear points, let $`D` be a point on $`\la A, B \ra` different from
$`A, B`, and $`E` a point on $`\la B, C \ra` different from $`B, C`.
Let $`G` be a point lying on both $`\la D, C \ra` and $`\la A, E \ra`, and let $`H` be a point lying
on both $`\la A, C \ra` and $`\la B, G \ra`.
Then there are levels $`\alpha_X \in \Lambda(X)` for $`X \in \{A, B, C, D, E, G, H\}` such that
for each of the six collinear triples
$$`(A,B,D),\ (B,C,E),\ (D,C,G),\ (A,E,G),\ (A,C,H),\ (B,H,G)`
the corresponding triple of levels $`\alpha_X` is its level triple.
:::

In Lean the seven points are given by transcendental elements $`a_0, \dots, h_0`, and the
hypotheses are translated with the dictionary of {cref "ss:elementwise"}[]: "$`A, B, C` are not
collinear" is the algebraic independence of $`(a_0, b_0, c_0)`; "$`D` lies on $`\la A, B \ra` and
differs from $`A` and $`B`" is {name}`IsCollinearTriple` `l a₀ b₀ d₀`; "$`G` lies on
$`\la D, C \ra`" is "$`g_0` is algebraic over $`l(d_0, c_0)`".
Levels $`\alpha_X` with the required property are elements $`a \in A, \dots, h \in H` such that
the six triples are normalized: then $`\alpha_X = \lev(x)`.

{docstring MilnorAlgDep.quadrangle}

{cref "lem:cocycle"}[] uses the lemma through the first entries of three of the level triples.
With the elements $`a, b, c, d, e, h` of the lemma, {cref "lem:normalized"}[] (b) computes
{name}`levelTriple` `l p a₀ b₀ d₀` as
$`(\lev b - \lev b_0 - (\lev a - \lev a_0),\ \dots)`, and similarly for $`(B, C, E)` and
$`(A, C, H)`; so the first entries add up:

{docstring MilnorAlgDep.levelTriple_fst_add_levelTriple_fst}

This is the cocycle relation $`c(u, z) = c(u, w) + c(w, z)` of {cref "lem:cocycle"}[], when
$`a_0, b_0, c_0` represent $`\psi(u), \psi(w), \psi(z)` and $`d_0, e_0, g_0, h_0` represent
$`\psi(u + w), \psi(w + z), \psi(u + w + z), \psi(u + z)`.

_Proof of {cref "lem:quadrangle"}[] (as formalized)._
The proof follows the blueprint, in coordinates.

1. _Choice of a model._
   Choose a normalized triple $`(a, b, d)` for $`(A, B, D)` with $`a = a_0`, then a normalized
   triple $`(b, c, e)` for $`(B, C, E)` with the same $`b`; both exist by
   {cref "lem:normalized"}[] (a), whose formal version keeps the first entry
   ({name}`exists_isNormalized`).
   The elements $`a, b, c` are algebraically independent; extend them to a transcendence basis
   $`\mathcal B` of $`L|l` and work in the model $`L_{\mathcal B}`, writing $`\omega` for the lines.
   Let $`f_a, f_b, f_c` be the coordinate functions of the basis $`(d\beta)_{\beta \in \mathcal B}`
   of $`\Omega_{\mathcal B}` ({name}`modelBasis`) at $`a, b, c`.
   The elements $`a, b, c` are model generators, and $`\omega(A), \omega(B), \omega(C)` are spanned
   by $`da, db, dc`.
2. _The points $`D` and $`E`._
   By {cref "lem:trichotomy"}[] (b), $`d` and $`e` are model generators, and
   $$`dd = d_a\, da + d_b\, db, \qquad de = e_b\, db + e_c\, dc, \qquad d_a, d_b, e_b, e_c \neq 0`
   ({name}`IsNormalized.coord_modelD`).
3. _The point $`G`._
   Let $`g` be the canonical model generator of $`G`.
   The lines $`\omega(D)` and $`\omega(C)` differ (look at $`f_c`), and so do $`\omega(A)` and
   $`\omega(E)` (look at $`f_a`).
   By propagation, in the form of {name}`omega_le_sup_of_isAlgebraic`,
   $`dg = s\, dd + t\, dc = s'\, da + t'\, de` for some coefficients.
   Comparing coordinates, $`s d_a = s'`, $`s d_b = t' e_b` and $`t = t' e_c`.
   If $`s = 0`, then $`t' = 0` and $`s' = 0`, so $`dg = 0`, which is impossible; so $`s \neq 0`, then
   $`t' \neq 0`, and all three coordinates $`s d_a`, $`s d_b`, $`t' e_c` of $`dg` are non-zero
   ({name}`coord_ne_zero_of_mem_sup_of_mem_sup`).
4. _The point $`H`._
   Let $`h` be the canonical model generator of $`H`.
   The lines $`\omega(A), \omega(C)` differ, and so do $`\omega(B), \omega(G)` (look at $`f_a`).
   By propagation, $`dh = s\, da + t\, dc = s'\, db + t'\, dg`.
   So $`f_b(dh) = 0`, and $`t' \neq 0`, as otherwise $`dh = s'\, db` would have
   $`s' = f_b(dh) = 0`; hence $`f_a(dh) = t' f_a(dg)` and $`f_c(dh) = t' f_c(dg)` are non-zero
   ({name}`coord_of_mem_sup_of_mem_sup`).
5. _The four remaining triples._
   For each of $`(D, C, G)`, $`(A, E, G)`, $`(A, C, H)`, $`(B, H, G)`, the three lines are pairwise
   distinct, because for each pair one of $`f_a, f_b, f_c` vanishes on exactly one of the two
   spanning vectors:

   :::table +header
   *
     * Triple
     * Pairs of lines and the coordinate that separates them
   *
     * $`(D, C, G)`
     * $`D, C`: $`f_c`; $`D, G`: $`f_c`; $`C, G`: $`f_a`
   *
     * $`(A, E, G)`
     * $`A, E`: $`f_a`; $`A, G`: $`f_b`; $`E, G`: $`f_a`
   *
     * $`(A, C, H)`
     * $`A, C`: $`f_a`; $`A, H`: $`f_c`; $`C, H`: $`f_a`
   *
     * $`(B, H, G)`
     * $`B, G`: $`f_a`; $`B, H`: $`f_b`; $`H, G`: $`f_b`
   :::

   Points with distinct lines are distinct ({name}`algebraicIndependent_pair_of_omega_ne`), so each
   of the four triples consists of three distinct collinear points
   ({name}`isCollinearTriple_of_omega_ne`), and {cref "lem:trichotomy"}[] (d)
   ({name}`isNormalized_of_hgt_eq_zero`) shows that its model generators form a normalized
   triple.

So $`\alpha_X = \lambda_{\mathcal B}(X)` has the required property.
The main step, inside the model, is:

{docstring MilnorAlgDep.quadrangle_of_isTranscendenceBasis}

Two differences from the blueprint's proof.
The blueprint first shows that $`G \notin \{A, C, D, E\}` and $`H \notin \{A, B, C, G\}`, using the
non-collinearity of $`A, B, C`.
The formal proof does not prove these incidences separately: they come out of step 5, since
distinct lines belong to distinct points (and $`G \neq B` from $`\omega(B) \neq \omega(G)` in step
4).
And the blueprint computes the lines $`\omega(G)` and $`\omega(H)` as intersections of planes;
they are spanned by
$$`d_a\, da + d_b\, db + \frac{d_b e_c}{e_b}\, dc \qquad \text{and} \qquad
  d_a\, da + \frac{d_b e_c}{e_b}\, dc;`
the formal proof only uses the inclusion half of propagation and the vanishing pattern of the
coordinates, so it never needs the planes to be distinct.

# A.3 The gauge of a sum and the cocycle lemma
%%%
tag := "ss:gauge"
%%%

Let now $`\psi \colon K^\times \to V` be as in {ref "sec:main"}[Chapter 6], with $`K` and $`L`
perfect and $`\Gamma = \ZZ`, and let $`n(s)` be as in {ref "sec:stepA"}[Section 6.2].
In Lean the setting is `H : CharPHyp K l L` ({ref "ss:notationP"}[Section 6.1.1]).

_The sum formula._
The following consequence of (A1) and (A2) is used several times: for $`x, y \in K^\times` with
$`x + y \neq 0` and $`x/y \notin k`,
$$`\psi(x + y) = \psi(y) + \psi\bigl(1 - (-x/y)\bigr), \qquad
  \psi\bigl(1 - (-x/y)\bigr) \in G_{Q_{x/y}} \sm 0. \qquad \text{(eq:sum)}`
The first part is $`\psi` applied to $`x + y = y\,(1 - (-x/y))`.
For the second, $`s = -x/y \notin k`, so $`1 - s \notin k` and $`Q_{1-s} = Q_s = Q_{x/y}` by (A2)
and $`\psi(-1) = 0`.

{docstring MilnorAlgDep.CharPHyp.ψK_add}

{docstring MilnorAlgDep.CharPHyp.pointV_ψK_one_sub_neg_div}

In particular, if $`x, y` are $`\psi`-independent, then $`\psi(x + y) \neq 0` and
$`Q_x, Q_y, Q_{x+y}` are three distinct collinear points.
Indeed $`Q_{x/y}` lies on $`\la Q_x, Q_y \ra` and is different from $`Q_y` (otherwise
$`\psi(x) = \psi(x/y) + \psi(y) \in G_{Q_y}`), so by (eq:sum) $`\psi(x + y)` is the sum of a
non-zero element of $`G_{Q_y}` and a non-zero element of $`G_{Q_{x/y}}`: it is non-zero, its point
lies on $`\la Q_x, Q_y \ra` and is not $`Q_y`; by symmetry it is not $`Q_x`.
In the language of {ref "sec:levels"}[Chapter 3], the representatives form a collinear triple:

{docstring MilnorAlgDep.CharPHyp.isCollinearTriple_add}

That a sum of non-zero elements of two distinct points is non-zero and lies in neither point is
{name}`pointV_add_ne`.
"Lies on $`\la Q_x, Q_y \ra`" is a statement about closures in the algebraic matroid: a
representative of $`mv + nw` ($`m, n \in \ZZ`) lies in the closure of representatives of $`v` and
$`w` ({name}`mem_closure_of_eq_zsmul_add_zsmul`).
The incidence part needs no hypothesis on $`x/y`, because $`\psi(x + y) = \psi(y)` if
$`x/y \in k`.
{cref "lem:cocycle"}[] uses it in this form, which saves the blueprint's argument for $`G \neq B`
there:

{docstring MilnorAlgDep.CharPHyp.isAlgebraic_ρ_add}


For $`\psi`-independent $`u, w` the points $`Q_u, Q_w, Q_{u+w}` are distinct and collinear
(by the remark after (eq:sum)), and we define $`c(u, w) \in \ZZ` by the condition that
$$`\bigl(\lev \psi(u),\ \lev \psi(w) + c(u, w),\ \ast\bigr) \text{ is the level triple of }
  (Q_u, Q_w, Q_{u+w}). \qquad \text{(eq:defc)}`
Clearly $`c(w, u) = -c(u, w)` ({name}`CharPHyp.c_swap`, from {name}`levelTriple_swap_fst`).
In Lean, $`c(u, w)` is the first entry of the level triple relative to the chosen representatives
({cref "ss:normalized"}[]):

{docstring MilnorAlgDep.CharPHyp.c}

:::lem "A.4" (title := "The gauge of a sum") (tag := "lem:gauge")
Let $`u, w` be $`\psi`-independent and $`s = -u/w`.
Then
$$`c(u, w) = \begin{cases} -n(s) & \text{if } n(s) > 0, \\
  n(1/s) & \text{if } n(s) = 0 \text{ and } n(1/s) > 0, \\
  0 & \text{if } n(s) < 0, \text{ or } n(s) = n(1/s) = 0, \end{cases}`
and these cases are exhaustive.
In particular $`c(u, w)` depends only on $`s`; we denote it by $`\nu(s)`.
:::

In Lean the right-hand side is the definition of $`\nu`, and the lemma says
$`c(u, w) = \nu(-u/w)`:

{docstring MilnorAlgDep.CharPHyp.ν}

{docstring MilnorAlgDep.CharPHyp.c_eq_ν}

_Proof (as formalized)._
_Setup._
Since $`u, w` are $`\psi`-independent, $`s = -u/w \notin k` (otherwise $`\psi(u) = \psi(w)`;
{name}`CharPHyp.notMem_neg_div`), and $`s, w` are $`\psi`-independent.
Choose representatives with a common denominator $`N` (the product of the chosen ones,
{name}`exists_isVRep₃`): $`N\psi(s) = [a]`, $`N\psi(w) = [y]`, $`N\psi(1-s) = [e]`.
Then $`a, e \in Q_s`, the elements $`a, y` are algebraically independent, and, since $`u = -sw`
and $`u + w = w(1 - s)`,
$$`N\psi(u) = [ay], \qquad N\psi(u + w) = [ye], \qquad \lev(e) = \lev(a) + n(s).`
So $`c(u, w)` can be computed from any normalized triple $`(X, Y, Z)` of the three points
$`(Q_u, Q_w, Q_{u+w}) = (Q_{ay}, Q_y, Q_{ye})`: by {cref "lem:normalized"}[] (b),
$$`c(u, w) = \bigl(\lev Y - \lev y\bigr) - \bigl(\lev X - \lev(ay)\bigr).`

{docstring MilnorAlgDep.CharPHyp.gauge_setup}

In each case we exhibit a normalized triple.
The blueprint checks the separability conditions with the irreducible polynomial relation of
$`(X, Y, Z)` and {cref "lem:sepcrit"}[].
The formal proof checks all three at once, with the separability criterion of
{cref "ss:sepcrit"}[]: in the model of an algebraically independent pair $`(b_1, b_2)`, where
$`db_1, db_2` is a basis of the differentials, three elements whose differentials are pairwise
linearly independent form a normalized triple.
In coordinates, the three $`2 \times 2` determinants must be non-zero:

{docstring MilnorAlgDep.isNormalized_of_coords}

Two facts are used to compute the differentials: $`d(y^{p^m}) = 0` for $`m > 0`
({name}`modelD_pow_pow_of_pos`), and if $`t \approx t'` with $`dt' \neq 0`, then $`dt = c\, dt'`
with $`c \neq 0` ({name}`SepEquiv.exists_modelD_eq_smul`, from {cref "lem:pointsmodel"}[] (c)).

_Case $`i = n(s) > 0`._
Then $`e \approx a'` for $`a' = \Frob^i(a)` (called $`A` in the blueprint and in the docstring
below).
Work in the model of $`(a', y)`; it contains $`e`, and $`de = c\, da'` with $`c \neq 0`.
Take
$$`(X, Y, Z) = \bigl(a'\, y^{p^i},\ y,\ ye\bigr) = \bigl(\Frob^i(ay),\ y,\ ye\bigr).`
Then $`dX = y^{p^i}\, da'`, $`dY = dy` and $`dZ = yc\, da' + e\, dy`.
The determinants are $`y^{p^i}` for $`(X, Y)`, $`y^{p^i} e` for $`(X, Z)` and $`-yc` for
$`(Y, Z)`, all non-zero.
So $`(X, Y, Z)` is normalized, with $`\lev X = \lev(ay) + i` and $`\lev Y = \lev y`; hence
$`c(u, w) = -i`.

{docstring MilnorAlgDep.CharPHyp.c_eq_neg_n_of_pos}

_Case $`n(s) = -j < 0`._
Put $`\alpha = \Frob^{-j}(a)` and $`\eta = \Frob^{-j}(y)`; then $`e \approx \alpha`.
Work in the model of $`(\alpha, \eta)`; it contains $`e`, and $`de = c\, d\alpha` with
$`c \neq 0`.
Take
$$`(X, Y, Z) = \bigl(\alpha\eta,\ \eta,\ \eta^{p^j} e\bigr) = \bigl(\Frob^{-j}(ay),\ \Frob^{-j}(y),\ ye\bigr).`
Then $`dX = \eta\, d\alpha + \alpha\, d\eta`, $`dY = d\eta` and $`dZ = \eta^{p^j} c\, d\alpha`.
The determinants are $`\eta`, $`-\alpha\eta^{p^j} c` and $`-\eta^{p^j} c`, all non-zero.
The levels are $`\lev X = \lev(ay) - j` and $`\lev Y = \lev y - j`, so $`c(u, w) = 0`.

{docstring MilnorAlgDep.CharPHyp.c_eq_zero_of_n_neg}

_Case $`n(s) = 0`._
Then $`e \approx a`, so $`g = e/a` is separable algebraic over $`l(a)`, and hence
$`\lev(g) \geq \lev(a)` ({name}`levDiff_nonneg_iff`).
Since $`(N, g)` represents $`\psi(1 - s) - \psi(s)`, this says $`n(1/s) \geq 0`; so the cases of
the lemma are exhaustive.

{docstring MilnorAlgDep.CharPHyp.n_inv_nonneg_of_n_eq_zero}

Suppose first $`n(1/s) = 0`, so $`g \approx a` as well.
Work in the model of $`(a, y)`: it contains $`e` and $`g`, with $`de = c\, da` and
$`dg = c'\, da`, where $`c, c' \neq 0`; differentiating $`e = ga` gives $`c = g + ac'`.
Take $`(X, Y, Z) = (ay, y, ye)`: $`dX = y\, da + a\, dy`, $`dY = dy`, $`dZ = yc\, da + e\, dy`.
The determinants are $`y` for $`(X, Y)`, $`-yc` for $`(Y, Z)`, and
$$`ye - ayc = y\,(e - ag - a^2 c') = -a^2 y\, c' \neq 0 \qquad \text{for } (X, Z).`
So the triple is normalized and $`c(u, w) = 0`.
(This is the blueprint's computation $`e - a e_a = -a^2 (e/a)_a`, with $`c' = (e/a)_a`.)

{docstring MilnorAlgDep.CharPHyp.c_eq_zero_of_n_eq_zero}

Suppose finally $`n(s) = 0` and $`n(1/s) > 0`.
The first case, applied to the pair $`(w, u)`, for which $`-w/u = 1/s`, gives
$`c(w, u) = -n(1/s)`, so $`c(u, w) = n(1/s)`.

:::lem "A.5" (title := "Cocycle") (tag := "lem:cocycle")
If $`u, w, z \in K` are $`\psi`-independent, then $`c(u, z) = c(u, w) + c(w, z)`.
:::

{docstring MilnorAlgDep.CharPHyp.c_add_c}

_Proof._
Apply {cref "lem:quadrangle"}[] to the points
$$`A = Q_u,\quad B = Q_w,\quad C = Q_z,\quad D = Q_{u+w},\quad E = Q_{w+z},\quad
  G = Q_{u+w+z},\quad H = Q_{u+z}.`
The points $`A, B, C` are not collinear.
$`D` lies on $`\la A, B \ra` and $`E` on $`\la B, C \ra`, and they differ from $`A, B` and from
$`B, C` respectively, by the remark after (eq:sum); for the same reason $`u + z \notin k`,
so $`H` is a point.
$`G` is a point because $`u + w` and $`z` are again $`\psi`-independent
({name}`CharPHyp.vAlgIndep_add_of_vAlgIndep₃`), so that $`u + w + z \notin k`.
By (eq:sum), applied to $`(u + w) + z` and to $`u + (w + z)`, the point $`G` lies on
$`\la D, C \ra` and on $`\la A, E \ra`; applied to $`u + z` and to $`(u + w + z) + (-w)`, it shows
that $`H` lies on $`\la A, C \ra` and on $`\la B, G \ra`.
The formal proof uses the incidence form {name}`CharPHyp.isAlgebraic_ρ_add` of (eq:sum) for these
four incidences.
The blueprint also shows $`G \neq B`, which the line $`\la B, G \ra` requires; the formal
quadrangle lemma does not need it ({ref "sec:quadrangle"}[Appendix A.2]).
So there are levels $`\alpha_A, \alpha_B, \alpha_C` which are the first two entries of level
triples of $`(A, B, D)`, of $`(B, C, E)` and of $`(A, C, H)`.
By (eq:defc) this means
$$`\alpha_B - \lev \psi(w) = \alpha_A - \lev \psi(u) + c(u, w), \qquad
  \alpha_C - \lev \psi(z) = \alpha_B - \lev \psi(w) + c(w, z),`
and $`\alpha_C - \lev \psi(z) = \alpha_A - \lev \psi(u) + c(u, z)`.
The claim follows.
In Lean this computation is {name}`levelTriple_fst_add_levelTriple_fst`
({ref "sec:quadrangle"}[Appendix A.2]).

:::rmk "A.6" (title := "The original proof of Proposition 6.1") (tag := "rem:oldproof")
Assume that there are three $`\psi`-independent elements $`z_1, z_2, z_3 \in K`.
Then {cref "prop:levels"}[] also follows from {cref "lem:cocycle"}[], as follows.
Let $`\nu` be the function of {cref "lem:gauge"}[], and let $`s, s'` be $`\psi`-independent.
One of $`z_1, z_2, z_3`, say $`z`, is such that $`s, s', z` are $`\psi`-independent.
Put $`w = -s'z` and $`u = ss'z`; then $`u, w, z` are $`\psi`-independent, $`-u/w = s`,
$`-w/z = s'` and $`-u/z = -ss'`, so {cref "lem:cocycle"}[] gives
$$`\nu(-ss') = \nu(s) + \nu(s') \qquad \text{for all } \psi\text{-independent } s, s'.
  \qquad \text{(eq:nu)}`
From this one shows that $`\nu(ss') = \nu(s) + \nu(s')` for all $`\psi`-independent $`s, s'`,
and that $`\nu` extends to a homomorphism $`\chi \colon K^\times \to \ZZ`.
Since $`K` is perfect of positive characteristic by (A4), the group $`K^\times` is divisible by
its characteristic, so every homomorphism $`K^\times \to \ZZ` is trivial.
Hence $`\nu = 0`, which excludes $`n(s) > 0` by {cref "lem:gauge"}[]; since
$`n(1 - s) = -n(s)`, we conclude $`n = 0`.
:::

This argument is not part of the formalization.
(An earlier version of the formalization did formalize it, when Theorem A was stated with three
elements in positive characteristic; it was replaced by the proof of
{ref "sec:stepA"}[Section 6.2].)
The triviality of homomorphisms $`K^\times \to \ZZ` is formalized:

{docstring MilnorAlgDep.nohom}
