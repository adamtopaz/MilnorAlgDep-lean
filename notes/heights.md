# Number fields from the height on Milnor degree one

Blueprint Theorems 13.6 and 13.8 (A1 and A2 below) are machine-checked as
`Heights.places_of_height` and `Heights.numberField_reconstruction`. See also
`Heights.matched_orders` for the finite orders and
`Heights.inducing_preserves` for height preservation of the induced signed ring isomorphism.
Lemma 14 is machine-checked as `Heights.gaussian_exchange`, using `Heights.gaussian_square_zero`.
General number-field rational degree-two vanishing and the tuple-height calculation are
outside the formalization.
The reconstruction theorems here concern number fields. Global function fields are outside
their scope.

**A1.** Write $G_K=K^\times/\mu(K)$ for a number field $K$. Its realification is the space of
finite-support real families of sum zero on the places of $K$. In logarithmic coordinates the
height is half the $\ell^1$ norm. If $u:G_K\to G_L$ is a group isomorphism and
$h_L(ux)=c h_K(x)$ with $c>0$, there are a unique bijection $\pi:M_K\to M_L$ and a unique
$\epsilon\in\{1,-1\}$ with $\ell_{\pi v}(ux)=\epsilon c\,\ell_v(x)$ for all $v,x$.
The bijection matches finite places with finite places, preserving primitive orders up to
$\epsilon$, and infinite places with infinite places, matching their weighted logarithms.

**A2.** Put $R(K,H)=K_*^M(K)/\langle[h]:h\in H\rangle$ with integral coefficients,
where $H\le\mu(K)$. Give its degree-one group the function $[x]\mapsto h_K(x)$. Every unital
graded isomorphism $\Phi:R(K,H)\simeq R(L,H')$ preserving this function comes from a unique
pair $(\tau,\epsilon)$ with $\tau:K\simeq L$ a field isomorphism, $\tau H=H'$ and
$\epsilon=\pm1$. In degree $n$ the map is $\epsilon^n\tau_*$. Every such pair works.
Taking the trivial subgroups gives the assertion for the integral Milnor rings themselves.

## The logarithmic embedding

Let $d_K=[K:\mathbb Q]$. A finite place $v$ is a nonzero prime ideal of $\mathcal O_K$, with
normalized additive valuation $v:K^\times\to\mathbb Z$, positive on the nonzero elements of
that ideal. Its valuation ring is the localization $\mathcal O_{K,v}$ in $K$. Write
$Nv=|\kappa(v)|=|\mathcal O_K/v|$ and $|x|_v=(Nv)^{-v(x)}$. An infinite place is a complex
embedding $j_v$ modulo complex conjugation. Write $|x|_v=|j_v(x)|$ and let $n_v=1$ for a
real embedding and $n_v=2$ for a conjugate pair. Set $n_v=1$ at finite places. On their
disjoint union $M_K$ put
$$
 \ell_v(x)=\frac{n_v}{d_K}\log|x|_v,\qquad
 h_K(x)=h(1:x)=\sum_{v\in M_K}\max(0,\ell_v(x))\qquad(x\in K^\times).
$$
Thus the local contributions use $\exp(\ell_v(x))$ as the degree-normalized sizes.
In particular $h_K(q)=\log q$ for every positive rational prime $q$. Under a finite extension
$E/K$, the sum of the $\ell_w(x)$ above $v$ equals $\ell_v(x)$, and the terms have its sign.
Indeed at a finite place $w|v$ the order gains $e(w/v)$ and the log norm gains $f(w/v)$,
with $\sum_{w|v}ef=[E:K]$. At infinity each embedding extends in $[E:K]$ ways before
grouping conjugates. This proves independence of the ambient number field. Mathlib's
`Height.logHeight₁` gives $d_K h_K$ in its number-field instance. The construction of
`NumberField.absLogHeight₁` computes the normalized expression in $\mathbb Q(x)$, hence
gives $h_K$ by this extension calculation. A common positive multiple in both fields cancels
from an isometry hypothesis. Preserving the two ambient log sums instead would give a ratio
$d_K/d_L$ between absolute heights, which is unknown at the start of reconstruction.

**Lemma 1 (height and kernel).** The logarithm is a homomorphism into
$X_{M_K}=\{a:M_K\to_0\mathbb R:\sum_v a_v=0\}$ with kernel $\mu(K)$, and
$h_K(x)=p(\ell(x))$ for $p(a)=\frac12\sum_v|a_v|$.

Lean uses `abs_height_eq` and `height_mk` to relate the absolute API to the local sum and
to descend height to any root subgroup. The group logarithm is `logVector`, evaluated by
`logVector_mk`, with finite support and coordinate sum in `coord_support_sum`, kernel in
`coord_kernel` and mass in `log_mass`.

**Proof.** The fractional ideal $(x)$ has finite factorization, there are finitely many
infinite places, and local logs turn products into sums. The product formula
$\prod_v|x|_v^{n_v}=1$ gives the sum-zero condition. On this hyperplane positive and
negative mass agree, so either equals $p$. A zero vector gives $(x)=\mathcal O_K$, and
Dirichlet's unit theorem identifies the kernel of the unit logarithm with the roots of unity.
Conversely all absolute values of a root of unity are one. This also proves descent to every
quotient by $H\le\mu(K)$. Inversion sends $\ell$ to $-\ell$ and preserves the unary height.
Consequently the grading involution preserves the specified enrichment.

**Lemma 2 (image after realification).** The induced real-linear map
$\mathbb R\otimes_{\mathbb Z}G_K\to X_{M_K}$ is bijective. We use additive notation
for the group in a tensor product.

Lean's `log_realification` constructs the unique linear equivalence with the prescribed
values on pure tensors. It uses `principal_powers` and `unit_kernel` to span the domain
by pure tensors of prime-power generators and fundamental units, and constructs splittings
of the coordinate projections using those generators. It does not tensor the divisor
sequence displayed below.

**Proof.** Consider the divisor sequence
$$
 0\longrightarrow \mathcal O_K^\times/\mu(K)\longrightarrow G_K
 \xrightarrow{(v(x))_v}\bigoplus_{v\ {\rm finite}}\mathbb Z
 \longrightarrow {\rm Cl}(\mathcal O_K)\longrightarrow 0 .
$$
It is exact because fractional ideals factor uniquely into primes and the class group is their
quotient by principal ideals. Tensor with $\mathbb R$. This preserves exactness by flatness (factor
through the localization $\mathbb Q$ and then a vector space over $\mathbb Q$). The finite
class group tensors to zero. Projection of the log map onto the finite coordinates is now
surjective, since its extra factors $-\log Nv/d_K$ are nonzero. Its kernel in the domain is
the realified unit group modulo roots. Dirichlet gives a full lattice of weighted unit logs
in the sum-zero archimedean hyperplane. Deleting one coordinate gives a full lattice
in $\mathbb R^{r_1+r_2-1}$.
Restore the missing coordinate by the negative sum of the others. Dividing
by $d_K$ preserves this property. A lattice basis is a real basis there, including the
rank-zero case. Thus the map on the kernel is a bijection onto that hyperplane. To hit any
given vector, match its finite coordinates first and correct the difference by this kernel.
A vector in the domain mapping to zero already belongs to the kernel of the finite projection
and maps injectively there. All direct sums and tensors here are algebraic.

## Similarities of the zero-sum space

**Lemma 3 (extension).** An isomorphism $u:G_K\to G_L$ with the height identity of A1
extends uniquely, in the coordinates of Lemma 2, to a real-linear similarity of ratio $c$.

Lean's `extend_similarity` gives existence under the height-scaling identity, without
needing positivity for the extension itself. The span of the group logarithms is used
in A1 to transfer the uniqueness of the signed coordinate action to the original group.

**Proof.** Tensor $u$ and its inverse with $\mathbb R$. On a rational linear combination of
log vectors, multiplication by a positive common denominator gives the log of a single
element of $G_K$, and likewise for its image. Homogeneity of $p$ proves the
norm identity on these combinations. For any fixed finite list of group elements the two
masses on real combinations are continuous in the coefficients, being finite sums of
absolute values of linear forms on the union of the supports on each side. Density of the
rational coefficients gives the result on all combinations. The log vectors span by
Lemma 2, giving uniqueness.

**Lemma 4 (extreme points).** For an infinite set $I$, the extreme points of the ball
$B_I=\{a\in X_I:p(a)\le1\}$ are precisely $r_{ij}=e_i-e_j$ for $i\ne j$.

Lean's `extreme_iff` uses the infinite index type and the mass-one ball defined by
`mass` in `Space.lean`.

**Proof.** Write $P,N$ for the finite positive and negative supports of $a$. Their common
mass is $t=p(a)\le1$. If $t>0$, give $r_{ij}$ coefficient $a_i(-a_j)/t$ for $i\in P,j\in N$.
The row and column totals are $a_i$ and $-a_j$, respectively. The coefficients sum to $t$,
so adding weight $1-t$ at zero expresses $a$ as a convex combination. Zero itself is the
midpoint of opposite roots. An extreme point in a finite convex combination must equal
every term of positive weight (separate that term from the others). Conversely the coordinates
of every point of $B_I$ lie in $[-1,1]$. In a strict convex combination equal to $r_{ij}$,
each endpoint must attain $1$ at $i$ and $-1$ at $j$. This exhausts both masses and forces
each endpoint to equal $r_{ij}$.

**Lemma 5 (isometry lemma).** Let $I,J$ be infinite sets. A surjective additive map
$A:X_I\to X_J$ with $p(Ax)=c p(x)$, $c>0$, satisfies
$(Ax)_{\pi i}=\epsilon c x_i$ for a unique bijection $\pi:I\to J$ and sign $\epsilon$.

Lean's `additive_similarity` takes an additive equivalence between spaces on infinite
index sets. It uses `similarity_smul` for real homogeneity and `extreme_iff` for preservation
of roots, which have distinct labels. `root_difference` and `maximal_stars` give the clique
classification on infinite sets, and `root_stars` gives the unique signed permutation for
infinite source and target index sets.

**Proof.** The identity on differences makes $A$ injective and Lipschitz in the mass norm.
Additivity gives rational homogeneity. Approximate a real $t$ by rationals $s$ and use
$p((s-t)x)=|s-t|p(x)$ to obtain $A(tx)=tA(x)$. Divide by $c$. The resulting linear
bijection and its inverse carry the balls onto each other and therefore permute their roots.

Join two distinct roots when their difference is a root. In
$e_i-e_j-e_k+e_l$ cancellation of a positive and a negative term requires $i=k$ or $j=l$,
since $i\ne j$ and $k\ne l$. Either cancellation suffices for distinct roots. Define the
head and tail stars $H_i=\{r_{ij}:j\ne i\}$ and $T_i=-H_i$. Two roots of a head star have
different tails. A third root adjacent to both must have the same head, since otherwise its
tail would equal two different labels. The tail case follows by negation. Hence each star
is maximal. Every maximal clique contains an adjacent pair, since a singleton extends,
and such a pair already determines its star. Infinitude supplies the extra labels on both sides.

The isometry bijects maximal cliques and commutes with negation. Different head stars are
disjoint. If two of them mapped to $H_a,T_b$ with $a\ne b$, their images would meet at
$r_{ab}$. If $a=b$, injectivity and negation would make one source head star the negative of
the other, which is impossible since a head star has varying tails. Thus every head star
maps to the same type. After one common sign change they all map to head stars. The labels
give a bijection (use surjectivity on stars and the images of the tails). Now
$H_i\cap T_j=\{r_{ij}\}$ for $i\ne j$, so every root has the asserted image. Fixing $o\in I$
gives $x=\sum_{i\ne o}x_i r_{io}$, a finite sum. This proves the formula on all vectors.
The images of the head stars determine both their type and their labels, proving uniqueness.

**Lemma 6 (recognition of finite places and orders, A1).** Finite places correspond under
the permutation of Lemma 5. Writing $\alpha_v=\log Nv/d_K$ there, we have
$\alpha_{\pi v}=c\alpha_v$ and $(\pi v)(y)=\epsilon v(x)$ whenever $[y]=u[x]$.

Lean separates the two kinds of places using `finite_coord`, `infinite_coord` and
`places_infinite`. `places_of_height` returns the unique `PlaceAction` for a given positive
ratio, and `matched_orders` extracts the finite-place weights and primitive orders.
`places_of_height_preserving` is the case of ratio one.

**Proof.** Each rational prime has a prime above it by
lying over. The fibers are disjoint, giving infinitely many places. Apply Lemmas 3 and 5.
Evaluate each coordinate on the original group. At $v$ finite its image is exactly
$\alpha_v\mathbb Z$ because a uniformizer in the DVR $\mathcal O_{K,v}$ belongs to $K$ and has
order one. At $v$ infinite the image contains $(n_v/d_K)\log\mathbb Q_{>0}$. This is dense since
$\log:(0,\infty)\to\mathbb R$ is a homeomorphism and $n_v/d_K>0$. Multiplying by $\epsilon c$
preserves this distinction. At matched finite places
the least positive generators of the images give the weight equality. Cancelling the weights
in the log identity gives the order equality. At infinity the identity is precisely that of
the normalized logarithmic absolute values. Uniqueness on $G_K$ follows by real span.
A signed, scaled coordinate permutation induces a group isomorphism $G_K\to G_L$ exactly
when it carries the embedded source group onto the embedded target group.

**Remark (not formalized).** With $t=c\,d_L/d_K$, matched weights and unique prime ideal
factorization give a bijection of nonzero integral ideals sending norm $n$ to norm $n^t$,
so their counting functions satisfy $A_K(X)=A_L(X^t)$. By Mathlib's
`NumberField.Ideal.tendsto_norm_le_div_atTop₀`, the quotient $(A_L(X^t)/X^t)/(A_K(X)/X)=X^{1-t}$
has a positive finite limit, so $t=1$.
For a rational prime $p$ completely split in a common Galois field, the ideals of norm $p$ in
each field are exactly its primes above $p$, and their number is the field degree by the
ramification and inertia degree formula, so the equal counts give $d_K=d_L$ and hence $c=1$.

## Recovering the field

The ring $R(K,H)$ is the tensor algebra over $\mathbb Z$ on the additive group $K^\times/H$
modulo the products $[x][1-x]$ for $x\ne0,1$. This follows by first imposing $[h]=0$ in
the absolute presentation. In particular the degree-one group is $K^\times/H$ (all remaining
relations have degree at least two), and a unital map on the ring is determined on that group.
The sign in A2 acts on it by identity or inversion. We first treat $H=\mu(K)$, $H'=\mu(L)$
and write $\psi$ for the induced degree-one map. Apply A1 with $c=1$, composing $\Phi$ with
the target grading involution if necessary so the place sign is positive.

**Lemma 7 (norms, degrees and split primes).** Matched primes lie above the same rational
prime, $d_K=d_L$, and $Nv=N(\pi v)$ for every finite $v$.

Lean's `common_normal` supplies the common finite Galois field and `infinite_split`
supplies infinitely many split primes there. The latter uses `prime_values`, the
discriminant criterion in `prime_good`, the integral generator's conductor exponent,
Kummer–Dedekind and Mathlib's Galois invariance of inertia degree. The formal degree
comparison `degree_norms` uses `split_down` at one split prime of the common field.
The comparison takes `Matches u 1 a` and works for either sign.

**Proof.** For $w=\pi v$, Lemma 6 gives $w(\psi[x])=v(x)$ on representatives and
$d_L\log Nv=d_K\log Nw$. Write $Nv=p^f$, $Nw=q^g$ with $f,g>0$, since the residue fields
are finite extensions of their prime fields. Exponentiation gives $p^{fd_L}=q^{gd_K}$,
so $p=q$ by unique factorization. This is where the actual normalized height is used.
In A1 with a real ratio $c$, the second exponent comparison would involve $c$ and
this prime-factorization argument would require more information.

Embed both fields into a common finite Galois extension $N/\mathbb Q$, for example the
splitting field of the product of minimal polynomials of primitive generators. Infinitely
many rational primes split completely in $N$. To see this, take a nonzero integral primitive
generator $\theta$ of $N$ (clear a rational denominator in a primitive element, choosing
$1$ for $N=\mathbb Q$). Its monic minimal polynomial $P\in\mathbb Z[X]$ has $A=P(0)\ne0$.
Include in any finite set $S$ the primes dividing the discriminant of $N$ or the finite
index of $\mathbb Z[\theta]$ in $\mathcal O_N$ (its powers through degree $d_N-1$ form a
rational basis). Choose $n$ a multiple of $A\prod_{p\in S}p$ of sufficiently large
absolute value. Then $P(n)/A$ is an integer congruent to $1$ modulo each $p\in S$, because
$P(n)-A$ is divisible by $n$. Its absolute value exceeds one. Any prime divisor $p$ lies
outside $S$, and $P$ has the root $n\bmod p$. As $p$ avoids the index,
$\mathcal O_N/p\mathcal O_N\simeq\mathbb F_p[X]/(\bar P)$ (localize the finite-index
inclusion at $p$). Evaluation at the root gives a prime of residue degree one.
Moreover $\bar P$ is squarefree, since $\operatorname{disc}(P)$ is the field discriminant
times the square of the index. Thus the quotient is reduced. In the factorization of
$p\mathcal O_N$, an exponent greater than one would give a nonreduced local factor, so
each ramification index is one.

The Galois group is transitive on the primes above $p$. Indeed, if $W$ is outside the orbit
of $V$, ideal CRT gives $a\in W$ congruent to $1$ at every conjugate of $V$. The product
of all Galois conjugates of $a$ is a rational integer in $W$, hence a multiple of $p$,
yet it is $1$ modulo $V$. This contradiction proves transitivity. Conjugation identifies
residue fields, so all residue degrees equal the one computed by evaluation. Thus $p$
splits completely, and enlarging $S$ gives infinitely many such primes.

Every prime of either subfield over such a $p$ lifts to $N$. Multiplicativity of ramification
indices and residue degrees in towers gives both indices one downstairs. Take any $v|p$ in
$K$. Its match also lies over $p$, so $Nv=Nw=p$ and the equality of normalized logs gives
$d_K=d_L$. Now the weight equality gives equality of norms at every matched finite place.

**Lemma 8 (rational inputs and archimedean multiplicities).** Call a rational prime good if
it is unramified in $K$ and $L$. For each good $q$, every lift $b_q$ of $\psi[q]$ satisfies
$b_q/q\in\mu(L)$. Moreover $n_{\pi v}=n_v$ at infinity.

Lean's `rational_primes` uses one prime unramified in both fields to determine the
infinite multiplicities. A mismatch would make the square of the absolute value of an
integral unit or its inverse a positive power of the reciprocal of that prime. The
square is an algebraic integer, so the mismatch is impossible. This replaces the
two-prime Dirichlet discreteness argument below. The theorem assumes positive sign,
unit scale, equal degrees and matching primes below the finite places.

**Proof.** The bad primes form a finite set, contained in the divisors of the discriminants.
Choose a good prime $q$. For $w=\pi v$, the positive orientation in Lemma 6 gives
$w(b_q)=v(q)$. Lemma 7 matches the places over $q$, and $q$ is
unramified in both fields, so $v(q)=w(q)$. Hence $w(b_q/q)=0$ at every finite $w$,
and $(b_q/q)=\mathcal O_L$. At each infinite $w=\pi v$, equality of the weighted
logs and degrees yields
$$
 \log|b_q/q|_w=(n_v/n_w-1)\log q .
$$
The vector of coefficients $C=(n_{\pi^{-1}w}/n_w-1)_w$ is independent of $q$.
The unweighted log vectors of global units form a discrete subgroup in the real vector
space at infinity since unweighting the Dirichlet lattice is an invertible diagonal change.
For two distinct good primes $q,r$, $\log q/\log r$ is irrational by unique factorization.
The group $\mathbb Z\log q+\mathbb Z\log r$ has nonzero elements arbitrarily close to zero
(pigeonhole the fractional parts of multiples of $\log q/\log r$). If $C\ne0$, their
multiples by $C$ would be such elements in a discrete group. Hence $C=0$ and the unit
$b_q/q$ has zero log. Lemma 1 finishes the proof. Multiplicativity now fixes the class of
every positive integer supported on good primes.


**Lemma 9 (the integral principal-unit test).** Let $v,w$ be normalized discrete valuations
on fields $F,E$. Let $B,C$ be subgroups of valuation units and let
$\phi:R(F,B)\simeq R(E,C)$ be graded. Suppose its degree-one map matches the two orders
up to a fixed sign $s$. Put $U_v^1=\{x\in F^\times:x-1\in\mathfrak m_v\}$, and similarly
at $w$. Then $\phi_1$ takes the quotient image of $U_v^1$ in $F^\times/B$ **onto** the quotient
image of $U_w^1$ in $E^\times/C$.

For surjective discrete valuations and subgroups of their valuation units, a graded integral
isomorphism matching primitive orders up to sign transports the quotient image of the
principal units onto its counterpart. See `tame_first_units`.

**Proof.** We use the integral tame with convention
$$
 \partial_w\{a,b\}
   =\overline{(-1)^{w(a)w(b)} a^{w(b)} b^{-w(a)}}\ \in\kappa(w)^\times .
$$
The expression reduced has order zero. Adding orders and multiplying residues proves
bimultiplicativity.
For a Steinberg pair,
$w(a)>0$ gives $1-a$ of residue one, and $w(1-a)>0$ gives $a$ of residue one.
When both orders are zero the formula is one. In the remaining case $w(a)=w(1-a)=k<0$,
$a/(1-a)$ has residue $-1$, and $(-1)^{k^2+k}=1$. It therefore factors through integral
degree two. With an entry $h\in C$ its value is a power of $\bar h$, so it factors on
relative degree two with target $\kappa(w)^\times/\bar C$, where $\bar C$ is the image under
reduction. These are the tame and vanishing implication in
[Relative/Tame.lean](../MilnorAlgDep/Kronecker/Integral/Relative/Tame.lean).

For $t$ of order one, take lifts $a,b$ of $\phi_1[t],\phi_1[1-t]$. The relation
$\{a,b\}=0$ holds in the target relative ring by graded transport. Here $w(a)=s$ and
$w(b)=0$. Its projected tame is $\bar b^{-s}=1$ modulo $\bar C$. Since $s=\pm1$, one may
divide $b$ by an element of $C$ with the same residue. The resulting lift is in $U_w^1$.
This proves the inclusion for principal units $u$ of depth $v(1-u)=1$. The group identity
is automatic. For $v(1-u)\ge2$ choose $v(t)=1$. Then $1-u(1-t)=(1-u)+ut$ has order one
by the unequal orders of the summands. Both $u(1-t)$ and $1-t$ have been treated, hence
so has their quotient $u$. Apply the same argument to $\phi^{-1}$, whose order sign is
also $s$, for equality. This argument permits residue characteristic two. An arbitrary lift has
residue in $\bar C$, and the corrected lift has residue one.

**Lemma 10 (a power lift and one Galois automorphism).** Let $m=|\mu(L)|$. There is a
homomorphism $T:K^\times\to L^\times$ with $T(x)=b^m$ for each lift $b$ of $\psi[x]$.
In the common normal field $N$ of Lemma 7 there exists
$\sigma\in{\rm Gal}(N/\mathbb Q)$ with $T(x)=(\sigma x)^m$ for all $x\in K^\times$.

Lean's `power_lift` removes dependence on the choice of representative using
`NumberField.Units.torsionOrder`. `aligned_lifts` uses common contraction to transport
the valuation ideals along a Galois automorphism. `split_residue_CRT` finds a positive
representative coprime to the specified nonzero modulus when the input is a unit at a
split prime away from the modulus. `fixed_conjugate` takes the power map and the local
preservation and integer hypotheses explicitly and chooses its automorphism before
the input. The proof chooses a prime away from the supports of both the input and an
alleged nonzero difference.

**Proof.** Roots of unity and their inverses are integral. Dirichlet gives finiteness, and every
finite subgroup of the multiplicative group of a field is cyclic.
Changing $b$ multiplies it by an $m$th root of unity, so $b^m$ is independent of the lift.
Products of lifts prove multiplicativity. Lemma 8 gives
$T(n)=n^m$ for positive integers prime to the bad primes. By Lemma 9, an element of $U_v^1$
has an image class with a lift in $U_{\pi v}^1$. Raising that lift to $m$ shows that
$T(U_v^1)\subseteq U_{\pi v}^1$.

For every good rational prime $p$ totally split in $N$, choose a prime $v$ of $K$ over
$p$, set $w=\pi v$, and extend $v,w$ to primes $V,W$ of $N$. Both are over $p$.
Galois transitivity gives $\sigma_p V=W$. By Lemma 7 there are infinitely many choices of
$p$ and only finitely many group elements. Fix $\sigma$ and an infinite set of distinct
$p$ with $\sigma_p=\sigma$, together with all the chosen primes. These choices precede $x$.

Now fix $x\in K^\times$. Discard the finitely many $p$ for which $x$ is a nonunit at $v$.
Since $\kappa(v)=\mathbb F_p$ via the canonical prime-field map, the nonzero residue of
$x$ has an integer representative. Choose a positive integer $n_p$ in that class modulo $p$
which is $1$ modulo each bad rational prime. CRT applies to distinct primes, and adding a
multiple of their product ensures positivity. Hence $x/n_p\in U_v^1$ and
$T(x)/n_p^m\in U_w^1$. Localization at $V$ preserves the first congruence, and transport by
$\sigma$ gives $\sigma x\equiv n_p\bmod\mathfrak m_W$, as $\sigma$ fixes integers. The
second congruence holds also at $W$. Thus $T(x)-(\sigma x)^m$ belongs to $\mathfrak m_W$.
The infinitely many $W$ lie over distinct rational primes. A nonzero element of $N$ has
positive order at only finitely many primes by fractional ideal factorization. The difference
is zero. This works for every $x$ with the same $\sigma$, without identifying any two
residue fields in advance.

**Lemma 11 (interpolation and descent).** The restriction of $\sigma$ induces an isomorphism
$\tau:K\simeq L$, and $\psi[x]=[\tau x]$ for every $x$.

Lean's `translates_descend` uses Lagrange interpolation over the subfield, with the
nodes `0, …, m`. `full_roots_in_normal` obtains the signed field isomorphism from a
height-preserving graded isomorphism modulo all roots, given embeddings into a common
Galois field and infinitely many split primes there. After embedding both fields into a
common normal field, the full-root degree-one map is $[x]\mapsto[(\sigma x)^\epsilon]$
for one $\sigma$ and one sign $\epsilon$.

**Proof.** For $x\in K$ consider $F(Z)=(\sigma x+Z)^m$. At each $j=0,\ldots,m$ the value
belongs to $L$ by Lemma 10 when $x+j\ne0$ and by $0^m=0$ otherwise. The
Vandermonde matrix at these nodes is rational with nonzero determinant
$\prod_{i<j}(j-i)$ and hence a rational inverse. Thus the coefficients belong to $L$. The
coefficient of $Z^{m-1}$ is $m\sigma x$, and $m>0$ is invertible in $L$. This proves
$\sigma K\subseteq L$. Lemma 7 gives equality by degree. For any lift $b$ of $\psi[x]$,
$b^m=(\tau x)^m$ now holds in $L$, so $b/\tau x\in\mu(L)$. Equality on degree one
determines the ring map. Undoing the possible grading involution proves full-root existence.

**Lemma 12 (smaller root subgroups).** Full-root reconstruction implies existence in A2
for every $H\le\mu(K)$ and $H'\le\mu(L)$.

Lean constructs the descended isomorphism on generators in `quotient_roots` and
recovers the subgroups with `subgroups_match`. The proof of `relative_no_twist` uses
`faithful_roots` and `two_prime_CRT`, choosing distinct places over primes prime to
the root group order and requiring the input to be a local unit at the second place.

**Proof.** In $K^\times/H$ the torsion is exactly $\mu(K)/H$, since if $x^n\in H$ for $n>0$,
a further positive power is one. Its ideal in $R(K,H)$ is intrinsic to the grading.
Quotienting by that ideal adds precisely the remaining root generators to the relations,
giving $R(K,\mu(K))$ by the presentation. Thus $\Phi$ induces a full-root graded isomorphism
preserving height, since all root translates have equal height. Lemma 11 and the orientation
give $(\tau,\epsilon)$ on these quotients. Degree-one torsion groups upstairs are isomorphic,
so $|\mu(K)|/|H|=|\mu(L)|/|H'|$. The field isomorphism identifies the two full root groups.
Equal-order subgroups of a finite cyclic group coincide, hence $\tau H=H'$.

Compose with the inverse of the signed field map. The remaining graded automorphism
of $R(K,H)$ acts identically on degree one modulo all roots. Its degree-one action is
$[x]\mapsto[x]\chi([x])$ for a homomorphism $\chi:K^\times/H\to\mu(K)/H$ (take the ratio
in the abelian group). Consequently it preserves the order at *each individual* finite
prime $v$. By Lemma 9 it preserves the image of $U_v^1$ there.

At a prime of residue characteristic prime to $|\mu(K)|=m_K$, reduction is injective on
$\mu(K)$. Indeed $Z^{m_K}-1$ factors into the linear factors of these integral units,
and its reduction is separable since the derivative is $m_K Z^{m_K-1}$. It follows that
$\mu(K)/H\to\kappa(v)^\times/\bar H$ is injective. For $u\in U_v^1$, both $[u]$ and its
image have principal-unit representatives. Their ratio $\chi([u])$ thus has trivial residue
modulo $\bar H$ and is trivial by injectivity.

For any fixed $x\in K^\times$ choose distinct primes $P,Q$ outside the prime divisors of
$x$ and $m_K$. In $\mathcal O_K$ choose $a\equiv1\bmod P$ and
$a\equiv\overline{x^{-1}}\bmod Q$. The latter lies in $\mathcal O_K/Q$ because even for
fractional $x$, reduction of the localization at $Q$ has this same residue field (invert
denominators outside $Q$). Lift it to $\mathcal O_K$ and use ideal CRT, since $P+Q=(1)$.
The first congruence ensures $a\ne0$. Then $a\in U_P^1$ and $ax\in U_Q^1$. We have
$\chi([x])=\chi([ax])/\chi([a])=1$. Generation by degree one proves the assertion on
the entire ring.

**Lemma 13 (uniqueness and converse, A2).** The inducing signed field isomorphism is unique.
Conversely every signed field isomorphism of the pairs induces a height-preserving graded
ring isomorphism.

Lean's `unique_inducing` assumes the target subgroup lies in the roots of unity.
It uses the class of two and equality of polynomials from infinitely many evaluations
at natural-number translates. `inducing_preserves` uses both root-subgroup inclusions
and the `Induces` relation, reindexing the local height sums for the field map.
`reconstruction_in_normal` assembles these steps with relative descent, and
`numberField_reconstruction` supplies the common field and the infinite split-prime set.

**Proof.** Both field maps fix $2$ and $[2]\ne[1/2]$ modulo roots since $4$ has infinite
order. Thus two inducing pairs have the same sign. Passing to full roots, the maps $\tau,\nu$
then agree up to a root on every nonzero input. Their $m$th powers agree, $m=|\mu(L)|$.
On translates $x+j$ the equality holds also when $x+j=0$. Interpolating as in Lemma 11
gives $m\tau x=m\nu x$ for each $x$, hence $\tau=\nu$. Conversely a field isomorphism
takes Steinberg relations and the specified root subgroup to their counterparts, bijects
prime ideals preserving residue cardinalities, and transports embeddings preserving their
multiplicities. Hence it preserves each weighted contribution after reindexing. The grading
sign preserves the height by Lemma 1.

## The rational obstruction and an integral test

**Lemma 14 (Gaussian exchange).** In the fourth cyclotomic field $K$ over $\mathbb Q$ there
exists a primitive fourth root $i$ with the following property.
For $a=2+i$ and $b=2-i$, there are distinct finite places $v,w$ with $v(a)=w(b)=1$.
The exchange
$$
 u([x]) = [x (b/a)^{v(x)-w(x)}]
$$
is an automorphism of $G$, the group $K^\times/\mu(K)$.
The exchange preserves the height on $G$. A graded $\mathbb Q$-algebra automorphism of the
rational Milnor ring modulo all roots of unity agrees with it on the classes of field units.
No graded integral automorphism modulo all roots of unity induces the exchange on $G$.

Lean's `gaussian_exchange` gives the witnesses, the quotient formula, the height identity,
the action on rational degree-one generators and the integral obstruction. It uses the
norm induction of `gaussian_square_zero`, which uses bounded Gaussian remainders and
finite residue-unit groups. The formal integral obstruction applies `tame_first_units`
at the place of $3+2i$: $2a$ is a principal unit there, but the fourth power of $2b$
has nontrivial residue modulo $13$. Taking fourth powers removes the choice of a lift
modulo Gaussian roots of unity.

**Proof.** The Euclidean ring $\mathbb Z[i]$ is factorial, so choosing one generator of each
prime ideal gives a basis of $\mathbb Q(i)^\times/\mu_4$. Exchange $\pi=2+i$ and
$\pi'=2-i$ and fix the other basis elements. Their finite log coordinates are exchanged
with equal weights ($N\pi=N\pi'=5$), and the unique infinite coordinate is fixed because their
complex moduli agree. The same permutation acts on the log vectors of every input, hence
preserves the unary height. The same coordinate calculation works for projective tuple
heights by taking the local maximum before summing, and rational linear extension
preserves the resulting identities after clearing denominators. These extensions of the
height calculation are outside the formalization.

Over the Gaussian field, `gaussian_square_zero` shows that the rational degree-two
symbols vanish. Since the ring is generated in degree one over $\mathbb Q$, the
Gaussian exchange extends to a graded automorphism using the vanishing of products
of degree-one elements. Rational degree-two vanishing is also formalized for
$\mathbb Q$ in `MilnorKQ.grade_rat_eq_bot` in `Kronecker/Tate.lean`. The general
number-field argument uses finiteness of the tame kernel and lies outside the Lean
development. [Bass–Tate, II §2][BT]

For an integral test set $\lambda=3+2i$, $w=(\lambda)$ and work modulo all roots. The
residue field has order $13$, and $i\equiv-3/2=5\bmod w$. Use the explicit Steinberg pair
$$
 x=2\pi=4+2i,\qquad 1-x=-\lambda .
$$
The exchange takes $[x]$ to $[2\pi']$ and fixes $[-\lambda]$. At $w$ the former has order
zero and residue $4-2\cdot5=7\bmod13$, and the latter has order one. The tame of the ordered
image pair is therefore $7$ modulo $\bar\mu_4=\{1,5,8,12\}$. This class is nonidentity,
whereas the source symbol is zero. The inverse convention for the tame gives $2=7^{-1}$
and the same obstruction.

[BT]: https://doi.org/10.1007/BFb0073733

## How the formalization is organized

The Stage I modules depend only on Mathlib and each other. Stage II combines their place
correspondence with the relative integral Milnor ring and its tame symbol. The file and
declaration map is in [the Heights README](../MilnorAlgDep/Heights/README.md). The
corollaries `numberField_reconstruction_absolute` and
`numberField_reconstruction_full_roots` cover the trivial and full subgroups. The
full-root existence criterion is `height_preserving_full_roots_iff`.
