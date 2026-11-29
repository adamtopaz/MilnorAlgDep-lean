import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep
open MilnorAlgDep.Heights

set_option pp.rawOnError true

#doc (Manual) "Number fields with a height" =>
%%%
tag := "sec:height"
shortTitle := "Number fields with a height"
%%%

In this section $`K,L` are number fields. Write $`\mu(K)` for the roots of unity in $`K^\times`
and $`G_K=K^\times/\mu(K)`. Height will first recover the finite and infinite places from
the group $`G_K`, and then, together with the integral Steinberg relations, recover the field
isomorphism. The height is the normalized absolute logarithmic height on a single element.

# Logarithmic coordinates and realification

Let $`d_K=[K:\QQ]`. A finite place $`v` is a nonzero prime ideal of $`\mathcal O_K`, with
normalized additive valuation $`v:K^\times\to\ZZ`, positive on the nonzero elements of
that ideal. Its valuation ring is the localization $`\mathcal O_{K,v}` in $`K`. Write
$`Nv=|\kappa(v)|=|\mathcal O_K/v|` and $`|x|_v=(Nv)^{-v(x)}`. An infinite place is a complex
embedding $`j_v` modulo complex conjugation. Write $`|x|_v=|j_v(x)|` and let $`n_v=1` for a
real embedding and $`n_v=2` for a conjugate pair. Set $`n_v=1` at finite places. On their
disjoint union $`M_K` put
$$`\ell_v(x)=\frac{n_v}{d_K}\log|x|_v,\qquad h_K(x)=h(1:x)=\sum_{v\in
M_K}\max(0,\ell_v(x))\qquad(x\in K^\times).`
Thus the local contributions use $`\exp(\ell_v(x))` as the degree-normalized sizes.
In particular $`h_K(q)=\log q` for every positive rational prime $`q`. Under a finite extension
$`E/K`, the sum of the $`\ell_w(x)` above $`v` equals $`\ell_v(x)`, and the terms have its sign.
Indeed at a finite place $`w|v` the order gains $`e(w/v)` and the log norm gains $`f(w/v)`,
with $`\sum_{w|v}ef=[E:K]`. At infinity each embedding extends in $`[E:K]` ways before
grouping conjugates. This proves independence of the ambient number field.

:::lem "13.1" (title := "Height and kernel") (tag := "lem:heightkernel")
The logarithm is a homomorphism into
$`X_{M_K}=\{a:M_K\to_0\mathbb{R}:\sum_v a_v=0\}` with kernel $`\mu(K)`, and
$`h_K(x)=p(\ell(x))` for $`p(a)=\frac12\sum_v|a_v|`.
:::

See {name}`coord_support_sum`, {name}`coord_kernel`, {name}`log_mass` and
{name}`height_mk`. The field-degree normalization is {name}`abs_height_eq`.

:::proof
The fractional ideal $`(x)` has finite factorization, there are finitely many
infinite places, and local logs turn products into sums. The product formula
$`\prod_v|x|_v^{n_v}=1` gives the sum-zero condition. On this hyperplane positive and
negative mass agree, so either equals $`p`. A zero vector gives $`(x)=\mathcal O_K`, and
Dirichlet's unit theorem identifies the kernel of the unit logarithm with the roots of unity.
Conversely all absolute values of a root of unity are one. This also proves descent to every
quotient by $`H\le\mu(K)`. Inversion sends $`\ell` to $`-\ell` and preserves the unary height.
Consequently the grading involution preserves the specified enrichment.
:::

:::lem "13.2" (title := "Image after realification") (tag := "lem:heightrealification")
The induced real-linear map
$`\mathbb{R}\otimes_{\ZZ}G_K\to X_{M_K}` is bijective. We use additive notation
for the group in a tensor product.
:::

See {name}`log_realification`.

:::proof
Consider the divisor sequence
$$`0\longrightarrow \mathcal O_K^\times/\mu(K)\longrightarrow G_K
\xrightarrow{(v(x))_v}\bigoplus_{v\ {\rm finite}}\ZZ \longrightarrow {\rm Cl}(\mathcal
O_K)\longrightarrow 0 .`
It is exact because fractional ideals factor uniquely into primes and the class group is their
quotient by principal ideals. Tensor with $`\mathbb{R}`. This preserves exactness by flatness
(factor
through the localization $`\QQ` and then a vector space over $`\QQ`). The finite
class group tensors to zero. Projection of the log map onto the finite coordinates is now
surjective, since its extra factors $`-\log Nv/d_K` are nonzero. Its kernel in the domain is
the realified unit group modulo roots. Dirichlet gives a full lattice of weighted unit logs
in the sum-zero archimedean hyperplane. Deleting one coordinate gives a full lattice
in $`\mathbb{R}^{r_1+r_2-1}`.
Restore the missing coordinate by the negative sum of the others. Dividing
by $`d_K` preserves this property. A lattice basis is a real basis there, including the
rank-zero case. Thus the map on the kernel is a bijection onto that hyperplane. To hit any
given vector, match its finite coordinates first and correct the difference by this kernel.
A vector in the domain mapping to zero already belongs to the kernel of the finite projection
and maps injectively there. All direct sums and tensors here are algebraic.
:::

# Similarities and the places

Write $`X_I` for the real vector space of finitely supported families on $`I` of sum zero,
with norm $`p(x)=\frac12\sum_i |x_i|`.

:::lem "13.3" (title := "Extension") (tag := "lem:heightextension")
Let $`u:G_K\xrightarrow{\sim}G_L` be a group isomorphism
and $`c>0` a real number with $`h_L(ux)=c h_K(x)` on $`G_K`.
Then $`u` extends uniquely, in the logarithmic coordinates of {cref "lem:heightrealification"}[],
to a real-linear similarity of ratio $`c`.
:::

Lean's {name}`extend_similarity` gives the real-linear equivalence and norm identity.
The spanning argument gives uniqueness.

:::proof
Tensor $`u` and its inverse with $`\mathbb{R}`. On a rational linear combination of
log vectors, multiplication by a positive common denominator gives the log of a single
element of $`G_K`, and likewise for its image. Homogeneity of $`p` proves the
norm identity on these combinations. For any fixed finite list of group elements the two
masses on real combinations are continuous in the coefficients, being finite sums of
absolute values of linear forms on the union of the supports on each side. Density of the
rational coefficients gives the result on all combinations. The log vectors span by
{cref "lem:heightrealification"}[], giving uniqueness.
:::

:::lem "13.4" (title := "Extreme points") (tag := "lem:heightextreme")
For an infinite set $`I`, the extreme points of the ball
$`B_I=\{a\in X_I:p(a)\le1\}` are precisely $`r_{ij}=e_i-e_j` for $`i\ne j`.
:::

See {name}`extreme_iff`.

:::proof
Write $`P,N` for the finite positive and negative supports of $`a`. Their common
mass is $`t=p(a)\le1`. If $`t>0`, give $`r_{ij}` coefficient $`a_i(-a_j)/t` for $`i\in P,j\in N`.
The row and column totals are $`a_i` and $`-a_j`, respectively. The coefficients sum to $`t`,
so adding weight $`1-t` at zero expresses $`a` as a convex combination. Zero itself is the
midpoint of opposite roots. An extreme point in a finite convex combination must equal
every term of positive weight (separate that term from the others). Conversely the coordinates
of every point of $`B_I` lie in $`[-1,1]`. In a strict convex combination equal to $`r_{ij}`,
each endpoint must attain $`1` at $`i` and $`-1` at $`j`. This exhausts both masses and forces
each endpoint to equal $`r_{ij}`.
:::

:::thm "13.5" (title := "Similarities of the zero-sum space") (tag := "thm:heightsimilarity")
Let $`I,J` be infinite sets.
An additive isomorphism $`A:X_I\to X_J` with $`p(Ax)=c p(x)` for a real $`c>0`
satisfies $`(Ax)_{\pi i}=\epsilon c x_i` for a unique bijection $`\pi:I\to J` and
a unique sign $`\epsilon\in\{1,-1\}`.
:::

{docstring MilnorAlgDep.Heights.additive_similarity}

:::proof
The identity on differences makes $`A` injective and Lipschitz in the mass norm.
Additivity gives rational homogeneity. Approximate a real $`t` by rationals $`s` and use
$`p((s-t)x)=|s-t|p(x)` to obtain $`A(tx)=tA(x)`. Divide by $`c`. The resulting linear
bijection and its inverse carry the balls onto each other and therefore permute their roots.

Join two distinct roots when their difference is a root. In
$`e_i-e_j-e_k+e_l` cancellation of a positive and a negative term requires $`i=k` or $`j=l`,
since $`i\ne j` and $`k\ne l`. Either cancellation suffices for distinct roots. Define the
head and tail stars $`H_i=\{r_{ij}:j\ne i\}` and $`T_i=-H_i`. Two roots of a head star have
different tails. A third root adjacent to both must have the same head, since otherwise its
tail would equal two different labels. The tail case follows by negation. Hence each star
is maximal. Every maximal clique contains an adjacent pair, since a singleton extends,
and such a pair already determines its star. Infinitude supplies the extra labels on both sides.

The isometry bijects maximal cliques and commutes with negation. Different head stars are
disjoint. If two of them mapped to $`H_a,T_b` with $`a\ne b`, their images would meet at
$`r_{ab}`. If $`a=b`, injectivity and negation would make one source head star the negative of
the other, which is impossible since a head star has varying tails. Thus every head star
maps to the same type. After one common sign change they all map to head stars. The labels
give a bijection (use surjectivity on stars and the images of the tails). Now
$`H_i\cap T_j=\{r_{ij}\}` for $`i\ne j`, so every root has the asserted image. Fixing $`o\in I`
gives $`x=\sum_{i\ne o}x_i r_{io}`, a finite sum. This proves the formula on all vectors.
The images of the head stars determine both their type and their labels, proving uniqueness.
:::

:::thm "13.6" (title := "Places from the height") (tag := "thm:heightplaces")
Let $`u:G_K\xrightarrow{\sim}G_L`
be a group isomorphism and $`c>0` a real number with $`h_L(ux)=c h_K(x)` for all $`x\in G_K`.
There are unique bijections of the finite and infinite places and a unique common sign
$`\epsilon\in\{1,-1\}`. Writing $`\pi` for their disjoint union, the coordinate identity is
$`\ell_{\pi v}(ux)=\epsilon c\,\ell_v(x)` for every $`v,x`. At finite places
$`\log N(\pi v)/d_L=c\log Nv/d_K` and $`(\pi v)(y)=\epsilon v(x)` for representatives with
$`[y]=u[x]`.
:::

{docstring MilnorAlgDep.Heights.places_of_height}

{docstring MilnorAlgDep.Heights.matched_orders}

:::proof
Each rational prime has a prime above it by
lying over. The fibers are disjoint, giving infinitely many places. Apply
{cref "lem:heightextension"}[] and {cref "thm:heightsimilarity"}[].
Evaluate each coordinate on the original group. At $`v` finite its image is exactly
$`(\log Nv/d_K)\ZZ` because a uniformizer in the DVR $`\mathcal O_{K,v}` belongs to $`K` and has
order one. At $`v` infinite the image contains $`(n_v/d_K)\log\QQ_{>0}`. This is dense since
$`\log:(0,\infty)\to\mathbb{R}` is a homeomorphism and $`n_v/d_K>0`. Multiplying by $`\epsilon c`
preserves this distinction. At matched finite places
the least positive generators of the images give the weight equality. Cancelling the weights
in the log identity gives the order equality. At infinity the identity is precisely that of
the normalized logarithmic absolute values. Uniqueness on $`G_K` follows by real span.
A signed, scaled coordinate permutation induces a group isomorphism $`G_K\to G_L` exactly
when it carries the embedded source group onto the embedded target group.
:::

:::rmk "13.7" (title := "The scale") (tag := "rem:heightscale")
The following argument is not formalized. For $`t=c\,d_L/d_K`, matched weights and unique
factorization of nonzero integral ideals give a bijection taking norm $`n` to norm $`n^t`.
Writing $`A_K(X)` for the number of nonzero integral ideals of norm at most $`X`
and similarly for $`L`, we have $`A_K(X)=A_L(X^t)`. The ideal-counting asymptotic
(formalized in Mathlib as {name}`NumberField.Ideal.tendsto_norm_le_div_atTop₀`)
gives positive finite limits for $`A_K(X)/X` and $`A_L(X^t)/X^t` as $`X\to\infty`, since
$`t>0`. The ratio $`(A_L(X^t)/X^t)/(A_K(X)/X)` is $`X^{1-t}`, forcing $`t=1`.
Choose a prime $`p` completely split in a common finite Galois field as in
{cref "lem:heightsplit"}[]. In each field the ideals
of norm $`p` are the primes over $`p`, whose number is the degree. The counts agree, so
$`d_K=d_L` and $`c=1`.
:::

# Integral reconstruction

Let $`R(K,H)=\KM_*(K/H)` as in {cref "def:relativeintegral"}[]. For $`H\le\mu(K)`
its degree-one group $`K^\times/H` has the function $`[x]\mapsto h_K(x)`, since all local
logs of roots of unity vanish.

:::thm "13.8" (title := "Reconstruction with height") (tag := "thm:heightreconstruction")
Let $`K,L` be number fields, $`H\le\mu(K)` and $`H'\le\mu(L)`. Every graded ring isomorphism
$`\Phi:R(K,H)\to R(L,H')` preserving the normalized absolute logarithmic height in
degree one is $`\epsilon^{\deg}\circ\tau_*` for a unique pair of a field isomorphism
$`\tau:K\to L` with $`\tau H=H'` and a sign $`\epsilon\in\{1,-1\}`.
Conversely every such pair induces a height-preserving graded isomorphism.
:::

{docstring MilnorAlgDep.Heights.numberField_reconstruction}

Given a signed field isomorphism carrying $`H` onto $`H'`, {name}`MilnorKRel.mapEquiv` and
the grading involution construct the ring isomorphism $`\phi`. With this inducing pair and
both root inclusions, {name}`inducing_preserves` proves that $`\phi` is graded and preserves
height.

Start with $`H=\mu(K)` and $`H'=\mu(L)`. Write $`\psi` for the induced degree-one group map.
Apply {cref "thm:heightplaces"}[] at $`c=1`, composing on the target with $`(-1)^{\deg}`
if necessary to make the sign positive.

:::lem "13.9" (title := "Norms, degrees and split primes") (tag := "lem:heightsplit")
For the place correspondence of a height-preserving group
isomorphism $`G_K\to G_L`, matched finite places lie over the same rational prime, the
field degrees agree, and matched finite places have equal norms. A common finite Galois
extension of $`\QQ` containing copies of $`K,L` has infinitely many completely split rational
primes.
:::

For {name}`degree_norms` the group isomorphism has ratio one, and the fields embed in a
number field with a split prime. The common Galois field from {name}`common_normal`
and the split primes of {name}`infinite_split` supply this premise.

:::proof
For $`w=\pi v`, {cref "thm:heightplaces"}[] gives $`d_L\log Nv=d_K\log Nw`. Write $`Nv=p^f`,
$`Nw=q^g` with $`f,g>0`, since the residue fields
are finite extensions of their prime fields. Exponentiation gives $`p^{fd_L}=q^{gd_K}`,
so $`p=q` by unique factorization. This is where the actual normalized height is used.
In {cref "thm:heightplaces"}[] with a real ratio $`c`, the second exponent comparison would involve
$`c` and
this prime-factorization argument would require more information.

Embed both fields into a common finite Galois extension $`N/\QQ`, for example the
splitting field of the product of minimal polynomials of primitive generators. Infinitely
many rational primes split completely in $`N`. To see this, take a nonzero integral primitive
generator $`\theta` of $`N` (clear a rational denominator in a primitive element, choosing
$`1` for $`N=\QQ`). Its monic minimal polynomial $`P\in\ZZ[X]` has $`A=P(0)\ne0`.
Include in any finite set $`S` the primes dividing the discriminant of $`N` or the finite
index of $`\ZZ[\theta]` in $`\mathcal O_N` (its powers through degree $`d_N-1` form a
rational basis). Choose $`n` a multiple of $`A\prod_{p\in S}p` of sufficiently large
absolute value. Then $`P(n)/A` is an integer congruent to $`1` modulo each $`p\in S`, because
$`P(n)-A` is divisible by $`n`. Its absolute value exceeds one. Any prime divisor $`p` lies
outside $`S`, and $`P` has the root $`n\bmod p`. As $`p` avoids the index,
$`\mathcal O_N/p\mathcal O_N\simeq\FF_p[X]/(\bar P)` (localize the finite-index
inclusion at $`p`). Evaluation at the root gives a prime of residue degree one.
Moreover $`\bar P` is squarefree, since $`\operatorname{disc}(P)` is the field discriminant
times the square of the index. Thus the quotient is reduced. In the factorization of
$`p\mathcal O_N`, an exponent greater than one would give a nonreduced local factor, so
each ramification index is one.

The Galois group is transitive on the primes above $`p`. Indeed, if $`W` is outside the orbit
of $`V`, ideal CRT gives $`a\in W` congruent to $`1` at every conjugate of $`V`. The product
of all Galois conjugates of $`a` is a rational integer in $`W`, hence a multiple of $`p`,
yet it is $`1` modulo $`V`. This contradiction proves transitivity. Conjugation identifies
residue fields, so all residue degrees equal the one computed by evaluation. Thus $`p`
splits completely, and enlarging $`S` gives infinitely many such primes.

Every prime of either subfield over such a $`p` lifts to $`N`. Multiplicativity of ramification
indices and residue degrees in towers gives both indices one downstairs. Take any $`v|p` in
$`K`. Its match also lies over $`p`, so $`Nv=Nw=p` and the equality of normalized logs gives
$`d_K=d_L`. Now the weight equality gives equality of norms at every matched finite place.
:::

:::lem "13.10" (title := "Rational inputs and weights") (tag := "lem:heightrational")
For the positively oriented $`\psi`, call a rational prime
good if it is unramified in $`K` and $`L`. For each good $`q` and each representative $`b_q`
of $`\psi[q]`, the ratio $`b_q/q` is in $`\mu(L)`. Moreover the archimedean multiplicities
satisfy $`n_{\pi v}=n_v`.
:::

See {name}`rational_primes`.

:::proof
The bad primes form a finite set, contained in the divisors of the discriminants.
Choose a good prime $`q`.
For $`w=\pi v`, the positive orientation in {cref "thm:heightplaces"}[] gives
$`w(b_q)=v(q)`. {cref "lem:heightsplit"}[] matches the places over $`q`, and $`q` is
unramified in both fields, so $`v(q)=w(q)`. Hence $`w(b_q/q)=0` at every finite $`w`,
and $`(b_q/q)=\mathcal O_L`. At each infinite $`w=\pi v`, equality of the weighted
logs and degrees yields
$$`\log|b_q/q|_w=(n_v/n_w-1)\log q .`
For the integral unit $`u=b_q/q`, both $`|u|_w^2` and $`|u^{-1}|_w^2` are algebraic
integers, since the square is the product of the image of a unit under $`j_w` and its
complex conjugate. If $`(n_v,n_w)=(1,2)`, the displayed formula gives $`|u|_w^2=1/q`.
If $`(n_v,n_w)=(2,1)`, it gives $`|u^{-1}|_w^2=1/q^2`. Each is a nonintegral rational
number, which is impossible for an algebraic integer. Thus the multiplicities agree.
Now for every good $`q`, the unit $`b_q/q` has zero logarithmic coordinates, so
{cref "lem:heightkernel"}[] gives $`b_q/q\in\mu(L)`. Multiplicativity fixes the
class of every positive integer supported on good primes.
:::

:::lem "13.11" (title := "The integral principal-unit test") (tag := "lem:heighttame")
Let $`v,w` be surjective discrete valuations
on fields $`F,E`. Let $`B,C` be subgroups of valuation units and let
$`\phi:R(F,B)\simeq R(E,C)` be graded. Suppose $`w(y)=sv(x)` whenever
$`\phi_1[x]=[y]` for a fixed $`s\in\{1,-1\}`.
Put $`U_v^1=\{x\in F^\times:x-1\in\mathfrak m_v\}`, and similarly
at $`w`. Then $`\phi_1` takes the quotient image of $`U_v^1` in $`F^\times/B` onto the quotient
image of $`U_w^1` in $`E^\times/C`.
:::

See {name}`tame_first_units`.

:::proof
We use the integral tame with convention
$$`\partial_w\{a,b\} =\overline{(-1)^{w(a)w(b)} a^{w(b)} b^{-w(a)}}\ \in\kappa(w)^\times .`
The expression reduced has order zero. Adding orders and multiplying residues proves
bimultiplicativity.
For a Steinberg pair,
$`w(a)>0` gives $`1-a` of residue one, and $`w(1-a)>0` gives $`a` of residue one.
When both orders are zero the formula is one. In the remaining case $`w(a)=w(1-a)=k<0`,
$`a/(1-a)` has residue $`-1`, and $`(-1)^{k^2+k}=1`. It therefore factors through integral
degree two. With an entry $`h\in C` its value is a power of $`\bar h`, so it factors on
relative degree two with target $`\kappa(w)^\times/\bar C`, where $`\bar C` is the image under
reduction.

For $`t` of order one, take lifts $`a,b` of $`\phi_1[t],\phi_1[1-t]`. The relation
$`\{a,b\}=0` holds in the target relative ring by graded transport. Here $`w(a)=s` and
$`w(b)=0`. Its projected tame is $`\bar b^{-s}=1` modulo $`\bar C`. Since $`s=\pm1`, one may
divide $`b` by an element of $`C` with the same residue. The resulting lift is in $`U_w^1`.
This proves the inclusion for principal units $`u` of depth $`v(1-u)=1`. The group identity
is automatic. For $`v(1-u)\ge2` choose $`v(t)=1`. Then $`1-u(1-t)=(1-u)+ut` has order one
by the unequal orders of the summands. Both $`u(1-t)` and $`1-t` have been treated, hence
so has their quotient $`u`. Apply the same argument to $`\phi^{-1}`, whose order sign is
also $`s`, for equality. This argument permits residue characteristic two. An arbitrary lift has
residue in $`\bar C`, and the corrected lift has residue one.
:::

:::lem "13.12" (title := "A power lift and one Galois automorphism") (tag := "lem:heightpower")
Let $`m=|\mu(L)|`. There is a
homomorphism $`T:K^\times\to L^\times` with $`T(x)=b^m` for each lift $`b` of $`\psi[x]`.
In the common normal field $`N` of {cref "lem:heightsplit"}[] there exists
$`\sigma\in{\rm Gal}(N/\QQ)` such that $`T(x)=(\sigma x)^m` for every $`x\in K^\times`.
:::

See {name}`power_lift` and
{name}`fixed_conjugate`.

:::proof
Roots of unity and their inverses are integral. Dirichlet gives finiteness, and every
finite subgroup of the multiplicative group of a field is cyclic.
Changing $`b` multiplies it by an $`m`th root of unity, so $`b^m` is independent of the lift.
Products of lifts prove multiplicativity. {cref "lem:heightrational"}[] gives
$`T(n)=n^m` for positive integers prime to the bad primes. By {cref "lem:heighttame"}[], an element
of $`U_v^1`
has an image class with a lift in $`U_{\pi v}^1`. Raising that lift to $`m` shows that
$`T(U_v^1)\subseteq U_{\pi v}^1`.

For every good rational prime $`p` totally split in $`N`, choose a prime $`v` of $`K` over
$`p`, set $`w=\pi v`, and extend $`v,w` to primes $`V,W` of $`N`. Both are over $`p`.
Galois transitivity gives $`\sigma_p V=W`. By {cref "lem:heightsplit"}[] there are infinitely many
choices of
$`p` and only finitely many group elements. Fix $`\sigma` and an infinite set of distinct
$`p` with $`\sigma_p=\sigma`, together with all the chosen primes. These choices precede $`x`.

Now fix $`x\in K^\times`. Discard the finitely many $`p` for which $`x` is a nonunit at $`v`.
Since $`\kappa(v)=\FF_p` via the canonical prime-field map, the nonzero residue of
$`x` has an integer representative. Choose a positive integer $`n_p` in that class modulo $`p`
which is $`1` modulo each bad rational prime. CRT applies to distinct primes, and adding a
multiple of their product ensures positivity. Hence $`x/n_p\in U_v^1` and
$`T(x)/n_p^m\in U_w^1`. Localization at $`V` preserves the first congruence, and transport by
$`\sigma` gives $`\sigma x\equiv n_p\bmod\mathfrak m_W`, as $`\sigma` fixes integers. The
second congruence holds also at $`W`. Thus $`T(x)-(\sigma x)^m` belongs to $`\mathfrak m_W`.
The infinitely many $`W` lie over distinct rational primes. A nonzero element of $`N` has
positive order at only finitely many primes by fractional ideal factorization. The difference
is zero. This works for every $`x` with the same $`\sigma`, without identifying any two
residue fields in advance.
:::

:::lem "13.13" (title := "Interpolation and descent") (tag := "lem:heightinterpolation")
The restriction of $`\sigma` induces an isomorphism
$`\tau:K\simeq L`, and $`\psi[x]=[\tau x]` for every $`x\in K^\times`.
:::

See {name}`translates_descend` and
{name}`full_roots_in_normal`.

:::proof
For $`x\in K` consider $`F(Z)=(\sigma x+Z)^m`. At each $`j=0,\ldots,m` the value
belongs to $`L` by {cref "lem:heightpower"}[] when $`x+j\ne0` and by $`0^m=0` otherwise. The
Vandermonde matrix at these nodes is rational with nonzero determinant
$`\prod_{i<j}(j-i)` and hence a rational inverse. Thus the coefficients belong to $`L`. The
coefficient of $`Z^{m-1}` is $`m\sigma x`, and $`m>0` is invertible in $`L`. This proves
$`\sigma K\subseteq L`. {cref "lem:heightsplit"}[] gives equality by degree. For any lift $`b` of
$`\psi[x]`,
$`b^m=(\tau x)^m` now holds in $`L`, so $`b/\tau x\in\mu(L)`. Equality on degree one
determines the ring map. Undoing the possible grading involution proves full-root existence.
:::

:::lem "13.14" (title := "Smaller root subgroups") (tag := "lem:heightsubgroups")
Full-root reconstruction implies existence in {cref "thm:heightreconstruction"}[]
for every $`H\le\mu(K)` and $`H'\le\mu(L)`.
:::

See {name}`quotient_roots`,
{name}`subgroups_match` and
{name}`relative_no_twist`.

:::proof
In $`K^\times/H` the torsion is exactly $`\mu(K)/H`, since if $`x^n\in H` for $`n>0`,
a further positive power is one. Its ideal in $`R(K,H)` is intrinsic to the grading.
Quotienting by that ideal adds precisely the remaining root generators to the relations,
giving $`R(K,\mu(K))` by the presentation. Thus $`\Phi` induces a full-root graded isomorphism
preserving height, since all root translates have equal height. {cref "lem:heightinterpolation"}[]
and the orientation
give $`(\tau,\epsilon)` on these quotients. Degree-one torsion groups upstairs are isomorphic,
so $`|\mu(K)|/|H|=|\mu(L)|/|H'|`. The field isomorphism identifies the two full root groups.
Equal-order subgroups of a finite cyclic group coincide, hence $`\tau H=H'`.

Compose with the inverse of the signed field map. The remaining graded automorphism
of $`R(K,H)` acts identically on degree one modulo all roots. Its degree-one action is
$`[x]\mapsto[x]\chi([x])` for a homomorphism $`\chi:K^\times/H\to\mu(K)/H` (take the ratio
in the abelian group). Consequently it preserves the order at *each individual* finite
prime $`v`. By {cref "lem:heighttame"}[] it preserves the image of $`U_v^1` there.

At a prime of residue characteristic prime to $`|\mu(K)|=m_K`, reduction is injective on
$`\mu(K)`. Indeed $`Z^{m_K}-1` factors into the linear factors of these integral units,
and its reduction is separable since the derivative is $`m_K Z^{m_K-1}`. It follows that
$`\mu(K)/H\to\kappa(v)^\times/\bar H` is injective. For $`u\in U_v^1`, both $`[u]` and its
image have principal-unit representatives. Their ratio $`\chi([u])` thus has trivial residue
modulo $`\bar H` and is trivial by injectivity.

For any fixed $`x\in K^\times` choose distinct primes $`P,Q` outside the prime divisors of
$`x` and $`m_K`. In $`\mathcal O_K` choose $`a\equiv1\bmod P` and
$`a\equiv\overline{x^{-1}}\bmod Q`. The latter lies in $`\mathcal O_K/Q` because even for
fractional $`x`, reduction of the localization at $`Q` has this same residue field (invert
denominators outside $`Q`). Lift it to $`\mathcal O_K` and use ideal CRT, since $`P+Q=(1)`.
The first congruence ensures $`a\ne0`. Then $`a\in U_P^1` and $`ax\in U_Q^1`. We have
$`\chi([x])=\chi([ax])/\chi([a])=1`. Generation by degree one proves the assertion on
the entire ring.
:::

:::lem "13.15" (title := "Uniqueness and converse") (tag := "lem:heightunique")
The inducing signed field isomorphism is unique.
Conversely every signed field isomorphism of the pairs induces a height-preserving graded
ring isomorphism.
:::

Given two inducing pairs for the same map, {name}`unique_inducing` assumes the target
subgroup lies in the roots of unity and proves equality of the pairs. The converse
{name}`inducing_preserves` assumes both root inclusions and an inducing pair.

:::proof
Both field maps fix $`2` and $`[2]\ne[1/2]` modulo roots since $`4` has infinite
order. Thus two inducing pairs have the same sign. Passing to full roots, the maps $`\tau,\nu`
then agree up to a root on every nonzero input. Their $`m`th powers agree, $`m=|\mu(L)|`.
On translates $`x+j` the equality holds also when $`x+j=0`. Interpolating as in
{cref "lem:heightinterpolation"}[]
gives $`m\tau x=m\nu x` for each $`x`, hence $`\tau=\nu`. Conversely a field isomorphism
takes Steinberg relations and the specified root subgroup to their counterparts, bijects
prime ideals preserving residue cardinalities, and transports embeddings preserving their
multiplicities. Hence it preserves each weighted contribution after reindexing. The grading
sign preserves the height by {cref "lem:heightkernel"}[].
:::

:::proof
Proof of {cref "thm:heightreconstruction"}[].

{cref "lem:heightinterpolation"}[] gives the signed field map on the quotient by all roots.
{cref "lem:heightsubgroups"}[] recovers the inducing pair for the original
isomorphism modulo the specified subgroups.
{cref "lem:heightunique"}[] gives uniqueness and the converse.
:::

:::cor "13.16" (title := "Trivial and full root subgroups") (tag := "cor:heightreconstruction")
For number fields, a height-preserving graded isomorphism of the absolute integral Milnor
rings, or of the integral Milnor rings modulo all roots of unity on both sides, is induced
by a unique field isomorphism and a unique degree sign. A height-preserving graded
isomorphism of the full-root quotients exists exactly when the number fields are isomorphic.
:::

{docstring MilnorAlgDep.Heights.numberField_reconstruction_absolute}

{docstring MilnorAlgDep.Heights.numberField_reconstruction_full_roots}

{docstring MilnorAlgDep.Heights.height_preserving_full_roots_iff}

:::proof
Take both subgroups trivial, or both full, respectively, in
{cref "thm:heightreconstruction"}[]. A field isomorphism carries the full root subgroup
onto its counterpart and induces a height-preserving graded map by the converse.
:::

# The Gaussian example

:::prop "13.17" (title := "Gaussian rational degree two") (tag := "prop:gaussiansquarezero")
For $`K=\QQ(i)`, all rational degree-two symbols in the absolute ring $`\Kr_*(K)` vanish.
:::

{docstring MilnorAlgDep.Heights.gaussian_square_zero}

:::proof
A written argument uses the finite kernel of the integral tame map for number fields.
Bass–Tate record this finiteness after Theorem 2.1 and attribute it to Garland and Dennis.
[Bass–Tate, II, Section 2][bass-tate]
Every symbol has finite tame support and the residue unit groups are finite. Hence
degree two is torsion and vanishes after rationalizing. Lean verifies the Gaussian
case by a separate proof. Induction on the maximum of the Gaussian norms reduces the
symbols to those of bounded residues against a prime. The Euclidean remainder has norm
at most half the divisor norm. The Steinberg relation for $`r/z` and $`\pi q/z` with
$`z=r+\pi q` makes the reduced symbols additive on the finite residue unit group,
using the smaller-norm symbols to cancel the extra terms. A homomorphism from that
finite group into rational degree two vanishes. Bilinearity then treats quotients of
Gaussian integers.
:::

:::ex "13.18" (title := "The Gaussian exchange") (tag := "ex:heightexchange")
In the fourth cyclotomic field $`K` over $`\QQ` there is a primitive fourth root $`i`
with the following property. For $`a=2+i` and $`b=2-i` there are distinct finite places
$`v,w` with $`v(a)=w(b)=1`. The formula
$$`u([x])=[x(b/a)^{v(x)-w(x)}]`
gives a height-preserving automorphism of the group $`G_K`. A graded $`\QQ`-algebra
automorphism of the rational Milnor ring modulo all roots of unity agrees with $`u` on
the classes of field units. No graded automorphism of the integral ring $`R(K,\mu(K))`
induces $`u` on $`G_K`.
:::

{docstring MilnorAlgDep.Heights.gaussian_exchange}

:::proof
The Euclidean ring $`\ZZ[i]` is factorial, so choosing one generator of each
prime ideal gives a basis of $`\QQ(i)^\times/\mu_4`. Exchange $`\pi=2+i` and
$`\pi'=2-i` and fix the other basis elements. Both have norm $`5` and are prime. The ratio
$`(3+4i)/5` is outside $`\ZZ[i]`, so they are nonassociate. Their finite log coordinates are
exchanged with equal weights ($`N\pi=N\pi'=5`). The unique infinite coordinate is fixed
because their complex moduli agree. The same permutation acts on the log vectors of
every input and preserves the unary height.

{cref "prop:gaussiansquarezero"}[] also gives square-zero positive degree in the
rational quotient by all roots of unity. Its degree-one space is $`\QQ\otimes_\ZZ G_K`.
The linear extension of $`u` therefore gives the required graded rational automorphism.

For an integral test set $`\lambda=3+2i`, $`P=(\lambda)` and work modulo all roots.
Since $`N\lambda=13`, the
residue field has order $`13`, and $`i\equiv-3/2=5\bmod P`. Use the explicit Steinberg pair
$$`x=2\pi=4+2i,\qquad 1-x=-\lambda .`
The exchange takes $`[x]` to $`[2\pi']` and fixes $`[-\lambda]`. At $`P` the former has order
zero and residue $`4-2\cdot5=7\bmod13`, and the latter has order one. The tame of the ordered
image pair is therefore $`7` modulo $`\bar\mu_4=\{1,5,8,12\}`. This class is nonidentity,
whereas the source symbol is zero. The inverse convention for the tame gives $`2=7^{-1}`
and the same obstruction.
:::

The Lean proof of {cref "lem:heightrealification"}[] constructs the realified logarithm
using generators for powers of prime ideals and the archimedean unit lattice.
{cref "lem:heightinterpolation"}[] uses Lagrange interpolation, and the uniqueness
proof in {cref "lem:heightunique"}[] compares polynomials on infinitely many integer
translates. In {cref "ex:heightexchange"}[] Lean applies the principal-unit test at
$`(3+2i)`: $`2(2+i)` is a principal unit there, while the residue of $`2(2-i)` has fourth
power $`9` modulo $`13`. See `notes/heights.md`.

This example distinguishes the actions on the rational and integral rings modulo all roots.
For number fields it remains open here whether graded isomorphisms of the integral rings
with the specified root subgroups automatically preserve the normalized height in degree one.

[bass-tate]: https://doi.org/10.1007/BFb0073733
