# Places and integral Milnor reconstruction over finite constant fields

Lean checks F1 (`Heights.FunctionField.places_of_height`), F2
(`Heights.FunctionField.reconstruction`) and the converse
(`Heights.FunctionField.inducing_isometry`). The numbered steps give the written argument
and its Lean counterparts. The geometric derivations of the imported arithmetic facts,
the marked-base normalization discussion and the examples in **Tests** are written
arguments outside this formalization, except where a Lean result is named.

Lean names below are in `MilnorAlgDep.Heights.FunctionField` unless otherwise qualified.
The module guide lists the imports and declarations for each stage.
[Module guide](../MilnorAlgDep/Heights/FunctionField/README.md)

Let $k=\mathbb F_q$ and let $K/k$ be a finitely generated field extension of transcendence degree
one. Assume $k$ is algebraically closed **in** $K$. Thus $k$ consists of exactly the elements
algebraic over the prime field. Write $L/k'$, $k'=\mathbb F_Q$, for a second such extension. A
place $P$ is a closed point of the smooth projective curve with function field $K$, equivalently
a normalized surjective discrete valuation trivial on $k^\times$. The local ring is a discrete
valuation ring (DVR) $\mathcal O_P$ with maximal ideal $\mathfrak m_P$, residue field $\kappa(P)$
and positive residue degree $d_P=[\kappa(P):k]$. Its order $v_P:K^\times\to\mathbb Z$ is positive
at a zero and takes value one on a uniformizer in $K$. On the target use $v'_W,d'_W$.

Write $g_K$ for the genus of the smooth projective curve. Write $G_K=K^\times/k^\times$, and
$[x]$ for a multiplicative class. Our height is
$$
 h_K([x])=\sum_P d_P\max(0,-v_P(x)).
$$
For $H\le k^\times$, regard $H$ as a subgroup of $K^\times$ via the constant embedding.
Use the pullback of $h_K$ on $K^\times/H$. Put
$R(K,H)=K^M_*(K)/\langle\{a\}:a\in H\rangle$, the quotient of the **integral** Milnor ring
by the homogeneous two-sided ideal generated in degree one. Ring maps below are unital.

**F1.** Suppose $u:G_K\simeq G_L$ is a group isomorphism and $h_L(uz)=c h_K(z)$ for all $z$,
where $c>0$ is real. There is a unique pair $(\pi,\epsilon)$ of a bijection of places and
$\epsilon\in\{1,-1\}$ such that $v'_{\pi P}(uz)=\epsilon v_P(z)$ for all $z,P$.
Moreover $d'_{\pi P}=d_P$ for every $P$, $q=Q$, $g_K=g_L$, and $c=1$.

**F2.** Let $H\le k^\times$ and $H'\le k'^\times$, and let $\Phi:R(K,H)\simeq R(L,H')$ be a
graded ring isomorphism. Write $\Phi_1$ for its map on degree one, written multiplicatively.
If $h_L(\Phi_1 z)=c h_K(z)$ for some $c>0$ and all $z$, then $c=1$. There is a unique pair
$(\sigma,\epsilon)$ with $\sigma:K\simeq L$ a field isomorphism, $\sigma H=H'$ and
$\epsilon=\pm1$ such that in degree $n$, $\Phi_n=\epsilon^n\sigma_*$. Conversely, each signed
field isomorphism carrying $H$ onto $H'$ induces a graded ring isomorphism whose degree-one
action preserves height. The restriction $\sigma:k\simeq k'$ follows from `field_constants`.
Taking $c=1$ gives the height-preserving formulation.

## Stage I. Divisors and sizes of spaces of sections

**Lemma 1 (normalization).** Let $\operatorname{div}(x)=\sum_P v_P(x)P$, and let its positive
and negative parts be the effective zero and pole divisors. Both have degree $h_K([x])$.
For nonconstant $x$ this degree is $[K:k(x)]$, including the inseparable factor.
The kernel of the divisor map is $k^\times$.

Lean declarations are `poleHeight_mk`, `poleHeight_eq_finrank`, `poleHeight_tower`,
`lattice` and `TauCeti.Divisor.degree_zeros_eq_degree_poles`.

**Proof.** A nonconstant $x$ is transcendental over the exact constants. It gives a finite
surjective morphism to $\mathbb P^1_k$ of degree $[K:k(x)]$. Indeed the curve is the
normalization of $\mathbb P^1_k$ in this finite extension. Over the local DVR at $0$ or
$\infty$, the finite integral closure is torsion-free and hence free of rank $[K:k(x)]$.
Reduction modulo a base uniformizer has this dimension over $k$. Its local Artinian factors
at the places over the base point have filtrations with $e_P$ successive copies of
$\kappa(P)$, where $e_P$ is the order of the base uniformizer. At zero the uniformizer is
$x$, at infinity it is $1/x$. Thus each fibre has degree $\sum_P e_P d_P=[K:k(x)]$.
These two finite fibres contain all the zeros and poles. Constants have every order zero,
and a nonconstant has a pole. This proves the kernel claim and the product formula
$\sum_P d_P v_P(x)=0$. It also proves that a function regular everywhere is constant.

For an embedding of such fields identify the source with its image, let $d=[L:K]$ and
$f_0=[k':k]$. A $k$-basis of $k'$ stays independent over $k(x)$ by clearing denominators
and comparing coefficients of the transcendental $x$ over $k'$. It spans $k'(x)$, since
its $k(x)$-span is a finite-dimensional domain containing $k'$ and $k(x)$, hence a field.
By the tower law,
$$
 h_L(x)=\frac{d}{f_0}\,h_K(x).
$$
This also holds for constants. In particular pole degree is intrinsic over the exact
constants. For a *marked* base $B=k_0(t)$ the tower-invariant quantity is
$[k_F:k_0]h_F/[F:B]$, or $(\log |k_F|)h_F/[F:B]$ in logarithmic units. In the pure
constant extension $\mathbb F_q(t)\subset\mathbb F_{q^2}(t)$ the raw degree of $t$ is one
on both sides. Dividing it by ambient degree alone gives $1$ and $1/2$. Multiplying by
$\log|k_F|$ alone doubles its value. Even on one field, marking $k(t)$ on one side and
$k(t^n)$ on the other changes the base-normalized height of $t$ by $1/n$. More generally, for
positive normalization factors $a_K,a_L$, choosing heights $a_K h_K,a_L h_L$ changes the
similarity ratio in F1 to $a_L/a_K$ once F1 for pole degree is proved.

**Lemma 2 (the integral lattice).** Put $D_K=\bigoplus_P\mathbb Z P$,
$\deg D=\sum_P d_P D(P)$, $D_K^0=\ker\deg$ and $B_K=\operatorname{div}(K^\times)$.
Then $G_K\simeq B_K\subset D_K^0$, and $D_K^0/B_K$ is finite. There are infinitely many
places, and finitely many of any bounded degree.

Lean declarations are `divMap_mk`, `lattice`, `lattice_index`, `principalMultiples`,
`TauCeti.Place.infinite` and `TauCeti.Place.finite_setOf_degree_le`.

**Proof.** The injection and the zero degree follow from Lemma 1. Choose any transcendental
$t\in K$. Every irreducible in $k[t]$ gives a point below a nonempty fibre of the finite
map given by $t$. The product of any finite list of monic irreducibles plus one has a fresh
irreducible factor (start with a nonempty list). Thus there are infinitely many places.
A closed point of degree $e$ gives a geometric point rational over $\mathbb F_{q^e}$. A
finite affine cover of the curve has finitely many points over any fixed finite extension,
since each affine chart has finitely many coordinate generators. Summing over $e\le n$
proves the bounded-degree assertion. An effective divisor of degree $m$ consequently has
finite choice of support and each coefficient is at most $m$.

Write $\mathcal L(D)=\{0\}\cup\{x\ne0:v_P(x)\ge-D(P)\ \forall P\}$ and
$\ell(D)=\dim_k\mathcal L(D)$. Riemann–Roch gives
$\ell(D)=\deg D+1-g_K+\ell(C-D)$ for a canonical divisor $C$ of degree $2g_K-2$.
Negative degree gives no nonzero section by the product formula. In particular
$\ell(D)\ge\deg D+1-g_K$, with equality for $\deg D\ge 2g_K-1$. Fix a place $P_0$ and an
integer $n\ge0$ with $m=n d_{P_0}\ge g_K$. For every $D\in D_K^0$ a nonzero section of
$D+nP_0$ gives an effective representative $A$ of that class. Thus every degree-zero
class is represented by $A-nP_0$ with $\deg A=m$. The preceding finiteness proves the
claim. This is exactly the kernel of degree on the **divisor class group**, since sending
$D\in D_K^0$ to its class surjects onto that kernel with kernel $B_K$.

**Lemma 3 (realification).** Write $X_I$ for the real space of finitely supported families
of sum zero on $I$, and $p(a)=\tfrac12\sum_i|a_i|$. For $I$ the set of places of $K$, the map
$\lambda_K([x])_P=-d_Pv_P(x)$ induces an isomorphism
$\mathbb R\otimes_{\mathbb Z}G_K\simeq X_I$, with the group written additively in the tensor.
Moreover $p(\lambda_K z)=h_K(z)$.

Lean declarations are `logVector_apply`, `mass_logVector` and `realification`.

**Proof.** Tensor the inclusion $B_K\hookrightarrow D_K^0$ with $\mathbb R$. It stays injective
because $\mathbb R$ is torsion-free, hence flat over the PID $\mathbb Z$. Every cokernel element
is killed by some $n>0$, so $r\otimes z=(r/n)\otimes nz=0$. Thus the inclusion becomes an
isomorphism. Flatness also preserves exactness at $D_K$ in
$0\to D_K^0\to D_K\xrightarrow{\deg}\mathbb Z$ independently of the image of degree. The tensor
of the free divisor group is the real algebraic direct sum. Multiplying its $P$-coordinate by
$-d_P$ takes the kernel of weighted degree bijectively to $X_I$ (divide by $-d_P$ for the
inverse). This gives the asserted pure-tensor formula. The positive and negative coordinates of a
zero-sum vector have equal total absolute mass. Its positive mass here is precisely the pole
degree. In particular inversion preserves height.

Lean uses flatness for the inclusion into all divisors and spans the real zero-sum space
by two-place roots. With a reference place $O$, a positive principal multiple of
$d_O P-d_P O$ gives a nonzero multiple of $e_P-e_O$ for each $P\ne O$. These roots span
the zero-sum space.

**Lemma 4 (one permutation and one sign).** Under the similarity hypothesis there is a
unique pair matching the primitive orders up to its sign, and $d'_{\pi P}=c d_P$.

Lean declarations are `Heights.mass_on_span`, `Heights.additive_similarity`,
`extend_mass` and `scaled_places`.

**Proof.** Tensor the group equivalence and its inverse and conjugate by Lemma 3. The resulting
real-linear equivalence $A:X_I\to X_J$ sends $\lambda_K z$ to $\lambda_L(uz)$. The mass identity
holds on these vectors. Multiplying a rational combination by a positive common denominator gives
a single group vector since the group is closed under integer combinations. Homogeneity of $p$
then gives the identity on the combination. For a fixed finite list of vectors, both masses of a
combination are continuous functions of its real coefficients, being finite sums of absolute
values of linear forms on the respective unions of supports. Density of rational tuples and Lemma
3 give $p(Aa)=c p(a)$ on all of $X_I$.

Apply `Heights.additive_similarity` to the additive equivalence underlying $A$. Both place sets
are infinite by Lemma 2. The theorem gives a unique $(\pi,\epsilon)$ with
$(Aa)_{\pi P}=\epsilon c\,a_P$ for every $a,P$. The proof uses the extreme points $e_i-e_j$ of
the closed unit ball and the stars of roots with common first or last index. Apply the formula to
$\lambda_K z$. Each $v_P$ takes every integer value on $G_K$ since powers of a local uniformizer
belong to $K^\times$. Since $u$ is onto, the absolute values of the coordinate images have least
positive elements $d'_{\pi P}$ and $c d_P$, which therefore agree. Cancel these positive factors
to obtain $v'_{\pi P}(uz)=\epsilon v_P(z)$.

For uniqueness even among candidates required only to match orders, their matching places for a
fixed $P$ have equal coordinate kernels on $\lambda_L(G_L)$ because both pull back under $u$ to
$\ker v_P$. More explicitly the two target coordinates there are fixed nonzero scalar multiples
of each other, using their degrees and signs. The proportionality extends to $X_J$ by spanning.
For $i\ne j$ a third index $r$ gives a test vector $e_i-e_r$ on which one of these coordinates
vanishes and the other does not. This fixes the permutation. Evaluation on an element of order
one fixes the sign.

Lean proves uniqueness directly by weak approximation. If two candidates disagree on the
image of $P$, choose a target function of order one at one candidate and zero at the other
using `TauCeti.Place.exists_ord_eq_one_and_forall_mem_ord_eq_zero`. Pulling the class back
along $u$ contradicts the two signed order equalities.

**Lemma 5 (projective Riemann–Roch counts).** The order correspondence determines
$q=Q$, all the matched degrees, the genus and $c=1$.

Lean declarations are `sections_equiv`, `sections_card`, `count_tail`,
`count_invariants` and `places_of_height`.

**Proof.** Replace $u$ by $z\mapsto u(z)^\epsilon$ so that orders match positively. Transport any
divisor coefficient by coefficient along $\pi$. The inequalities defining $\mathcal L(D)$
identify its projective points, i.e. nonzero sections modulo $k^\times$, with the corresponding
set for $\pi D$. The inverse gives surjectivity using the same order inequalities. A space of
dimension $r$ has $(q^r-1)/(q-1)$ projective points since each orbit of a nonzero vector has
$q-1$ elements.

Fix one $P$, put $d=d_P,d'=d'_{\pi P}$, and denote the two genera by $g,g'$. For
$D=jP$ take $j$ so large that both Riemann–Roch equalities apply with positive dimensions.
For this and every larger integer,
$$
 C_j=\frac{q^{jd+1-g}-1}{q-1}=\frac{Q^{jd'+1-g'}-1}{Q-1}.
$$
The successive differences are positive. The ratio of the difference at $j+1$ to the one
at $j$ gives $B=q^d=Q^{d'}>1$. Now
$$
 C_{j+1}-B C_j=\frac{B-1}{q-1}=\frac{B-1}{Q-1}.
$$
Cancellation gives $q=Q$, and injectivity of exponentiation to base $q>1$ gives $d=d'$.
Lemma 4 gives $c=1$ and hence equality of degrees for **every** match. The count at the
chosen $j$ now gives $g=g'$. This completes F1. Conversely, a common signed match of orders
and degrees preserves height, by summing the half-absolute coordinates of Lemma 3.

Lean uses the integer recurrence $C_{j+1}=q^d C_j+(1+q+\cdots+q^{d-1})$, and its
target analogue, at three consecutive large multiples. Subtracting the recurrence at
successive indices gives the common multiplier, and the integer constant term then gives
$q=Q$ by the geometric-sum identity. The chosen place can have any positive degree.

## Stage II. Residues, incidence and the field map

**Lemma 6 (descending to all constants).** A graded isomorphism as in F2 induces a graded
isomorphism for $H=k^\times,H'=k'^\times$ with the same similarity factor.

Lean declarations are `constUnits_eq_mu`, `Heights.quotient_roots` and the private
`Main.descend`. The orientation in degree one is part of `signed_lines`.

**Proof.** The presentation of the integral Milnor ring gives $R(K,H)_1=K^\times/H$ because its
Steinberg relations have degree two and the added degree-one relations are exactly $H$.
Its torsion is $k^\times/H$. Indeed $x^n\in H$ for $n>0$ implies $x^{n(q-1)}=1$,
so $x$ is algebraic over $k$, hence constant. Conversely constant classes have finite order.
The ideal generated by this torsion is intrinsic and quotienting by it adds exactly the
remaining constant generators. The resulting isomorphism acts in degree one by the map
on full-constant classes of any matched representatives. Heights factor through these
quotients and every full-constant class has a lift. F1 now gives $c=1$ and $(\pi,\epsilon)$.
Compose with the target grading automorphism multiplying degree $n$ by $\epsilon^n$.
This changes degree one by $z\mapsto z^\epsilon$. Denote the resulting positively oriented
full-constant group isomorphism by $\psi$.

**Lemma 7 (integral first-unit test).** For a discrete normalized valuation $v$ write
$U_v^1=1+\mathfrak m_v$. Suppose an integral graded isomorphism modulo subgroups $H,H'$
of valuation units matches $v$ and $w$ on representatives up to a sign $s$. It carries
the image of $U_v^1$ onto the image of $U_w^1$ in the respective degree-one quotients.

Lean declarations are `Heights.tame_first_units`, `firstUnits_of_orders` and
`matching_residues`.

**Proof.** With $m=w(a), n=w(b)$ the integral tame sends $\{a,b\}$ to the reduction of
$(-1)^{mn}a^n/b^m$, which has order zero. It is multiplicative in each entry. For
$b=1-a$, if one order is positive, the other entry has residue one. If both are zero the
formula gives one. If either is negative then $m=n<0$ and $a/b$ reduces to $-1$, giving
$(-1)^{m^2+m}=1$. This verifies the Steinberg relation and defines the tame on degree two.
An entry in $H'$ contributes a power of its residue, so the tame factors through relative
degree two with values in $\kappa(w)^\times/\overline{H'}$.

For $z\in U_v^1$ with $v(1-z)=1$, lift the images of $1-z,z$ to $a,b$ of orders $s,0$. Their
symbol vanishes since it is the image of the Steinberg relation. The tame therefore gives
$\bar b^{-s}=1\bmod\overline{H'}$. As $s=\pm1$, multiply $b$ by the inverse of an element of $H'$
with residue $\bar b$ to get a first-unit representative. For $z\ne1$ of depth greater than one
choose a uniformizer $t$. Both $1+t$ and $z(1+t)$ have depth one because $(z-1)+zt$ has summands
of distinct orders, the smaller being one. Their quotient is $z$. The identity case is immediate.
Apply the inclusion also to the inverse graded isomorphism, which has order sign $s^{-1}=s$. This
proves equality, including residue characteristic two.

It follows that if units $x,z$ have the same residue at $W$, any lifts $y,b$ of
$\psi[x],\psi[z]$ at $\pi W$ have residues differing by a factor in $k'^\times$. Indeed
$x/z\in U_W^1$ and a representative of the image of its class can be made a first unit by
multiplying by a constant. Only residues *within* each field have been compared.

**Lemma 8 (a single simple pole).** If $z\in\mathcal L(P)$ is nonconstant and $b,b_1$ are
representatives of $\psi[z],\psi[1+z]$, then $b_1=\lambda b+\eta$ for some
$\lambda,\eta\in k'^\times$.

`simple_pole` proves the affine relation given a section of order −1 at $P$. In
`Lines.sample_at`, regularity away from $P$ and exactness of the constants show that the
chosen nonconstant section has this order.

**Proof.** By Lemma 1, $z$ must have a pole. Its only pole is at $P$, of order one. The same is
true of $1+z$, since addition of a regular function leaves a pole's order unchanged. Positive
order matching gives only simple poles at $\pi P$ for the two target functions. The ratio
$(1+z)/z=1+1/z$ is a first unit at $P$. Thus $b_1/b$ has residue $\lambda\in k'^\times$ at
$\pi P$. Since $b$ has order $-1$, multiplication by $b$ gives $b_1-\lambda b$ regular there
(including the case of zero difference). It is regular at every other place as well, hence
constant. If this constant were zero, injectivity of $\psi$ would give $[1+z]=[z]$, hence
$1+z=a z$ with $a\in k^\times$, impossible for a nonconstant $z$.

**Lemma 9 (evaluation at a second place).** For $P\ne W$, evaluation at $W$ on
$\mathcal L(P)$, the space of functions regular away from $P$ with at most a simple pole
there, has kernel $\mathcal L(P-W)$. It is onto $\kappa(W)$ provided $d_P-d_W\ge 2g_K-1$
as **integers**. Such $P$ exist for every $W$.

Lean declarations are `evalAt`, `ker_evalAt`, `evalAt_surjective_of_dim`,
`evalAt_surjective` and `large_auxiliary`.

**Proof.** The bound at $W$ gives regularity there. For a nonzero section, its residue under this
$k$-linear map is zero exactly when $v_W\ge1$. This changes precisely the inequality at $W$ and
gives the stated kernel, also containing the zero section. Both $P$ and $P-W$ have degree at
least $2g_K-1$. The difference of their Riemann–Roch dimensions is $d_W$, the dimension of the
target, so rank–nullity proves surjectivity. Lemma 2 supplies places outside $\{W\}$ of
arbitrarily large degree. Truncated natural subtraction would make the test accept $P=\infty$
over $\mathbb F_2(t)$ and $W$ cut out by $t^3+t+1$. The dimensions would be $2$ and $3$ for
source and target.

**Lemma 10 (all translates).** For any nonconstant $x\in K$ choose representatives $y,y_1$
of $\psi[x],\psi[1+x]$. There are $A,B\in k'^\times$ with $y_1=Ay+B$.

The Lean declaration is `sampled_translates`, using the private `Lines.sample_at`.

**Proof.** Discard the poles of $x$ and the zeros of all $x-a$, $a\in k$. The discarded set
is finite since $k$ is finite and each difference is nonzero. At every remaining $W$, the
residue $x(W)$ lies outside the image of $k$. Choose $P\ne W$ as in Lemma 9 and lift
$x(W)$ to $z\in\mathcal L(P)$. A constant cannot have this residue. The equalities
$z(W)=x(W)$ and $(1+z)(W)=(1+x)(W)$ have nonzero values since $0,-1\in k$. Thus all
four inputs are units there. Choose $b,b_1$ as in Lemma 8. At $W'=\pi W$ all four outputs
are units. Lemma 7 gives $y(W')=\alpha b(W')$, $y_1(W')=\beta b_1(W')$ with
$\alpha,\beta\in k'^\times$. Substituting $b_1=\lambda b+\eta$ gives
$$
 y_1(W')=(\beta\lambda/\alpha)y(W')+\beta\eta .
$$
The auxiliary $P,z$ and all four constants may depend on $W$. There are only finitely
many possible pairs of final coefficients and infinitely many distinct $W'$. One pair
$(A,B)$ occurs infinitely often. Then $y_1-Ay-B$ has infinitely many zeros unless it is
zero, by Lemma 1. This proves the assertion. When $q=2$ the one nonzero constant gives
exactly $A=B=1$, and the excluded places still form a finite union of finite fibres.

Lean uses a finite-union argument. It also discards the preimages of the target places
of positive order of $y_1-Ay-B$ for every candidate pair. Each positive-order locus
is finite, and the order of the zero function is defined as zero. Sampling at a place
outside the union gives an affine relation in the residue field. Its difference must
vanish identically, since otherwise that place would have been discarded.

**Lemma 11 (projective lines).** The point bijection $\psi:\mathbb P_k(K)\to\mathbb P_{k'}(L)$
takes each projective line onto the line through the images of any two of its distinct points.

The Lean declaration is `lines_of_translates`. The predicate `Lines` also permits
coincident endpoints.

**Proof.** The points are precisely the nonzero vectors up to constant multiples. Let
$a,b\in K$ be linearly independent over $k$. A point of their line different from $[a],[b]$
has a representative $a(1+t b/a)$ with $t\in k^\times$. Apply Lemma 10 to the nonconstant
$x=t b/a$. For representatives $a',b'$ of the endpoint images, $b'/a'$ represents
$\psi[x]$ by multiplicativity. Thus the new image has representative
$a'(A b'/a'+B)=A b'+B a'$ and lies on the required line. Endpoints are immediate.
Lemmas 7–10 also apply to the inverse, using $\pi^{-1}$ and the transported first-unit
equality. This gives equality of lines.

**Lemma 12 (lifting incidence and multiplication).** A multiplicative bijection of these
projective spaces preserving lines in both directions is induced by a unique field
isomorphism.

Lean declarations are `affine_chart_lift`, `semilinear_lift` and `field_of_lines`.

**Proof.** A set of projective points closed under joining distinct points is the
projectivization of a vector subspace. Its cone together with zero is closed under scaling.
Closure under addition follows from joining for independent vectors and scaling for
dependent vectors. This includes the empty set. Thus the bijection and its
inverse identify the lattices of subspaces. Choose a vector hyperplane $U\subset K$,
for example by deleting one element of a basis. Its image corresponds to a hyperplane
$U'\subset L$ by maximality among proper subspaces. Choose $e\notin U$ and $e'\notin U'$
representing the image of $[e]$ in the target. Off the hyperplane, every point has a unique
representative $e+u$, $u\in U$, and similarly in the target. This defines a bijection
$f:U\to U'$ by $[e+u]\mapsto[e'+f(u)]$, with $f(0)=0$. For $v\ne0$, the projective closure
of the affine line through $0,v$ meets the hyperplane at $[v]$, so $[v]$ maps to $[f(v)]$.
Hence each line $a+kv$ maps onto $f(a)+k'f(v)$ by its unique point at infinity. This observation
distinguishes parallel directions even when an affine line has only two points.

If $u,v$ are independent then so are $f(u),f(v)$, by distinctness of their directions. The point
$u+v$ is the intersection of $u+kv$ and $v+ku$. The intersection of their images is $f(u)+f(v)$,
proving additivity on independent pairs. For dependent nonzero $u,v$, choose $w$ outside their
line. This is possible since the independent powers of a transcendental element give $K$, and
hence its hyperplane $U$, infinite dimension. The pairs $(v,w)$ and $(u,v+w)$ are independent.
Expanding $f(u+(v+w))$ therefore gives $f(u)+f(v)+f(w)$. Expanding $f((u+v)+w)$ gives
$f(u+v)+f(w)$ also when $u+v=0$. Cancel $f(w)$ to get additivity. Pairs involving zero use
$f(0)=0$.

On a nonzero direction write $f(tu)=\theta_u(t) f(u)$. The map $\theta_u:k\to k'$
is bijective since the lines through zero map onto lines. It is additive and
$\theta_u(1)=1$. For independent $u,v$, expand $f(t(u+v))$ by additivity to obtain
$\theta_u=\theta_v=\theta_{u+v}$ by independence. Dependent directions can
both be compared to a third. The common $\theta$ satisfies
$\theta(st)=\theta(s)\theta(t)$ by applying the scalar rule twice (zero is immediate).
It is a field isomorphism. Define
$$
 S(ae+u)=\theta(a)e'+f(u).
$$
This is a bijective $\theta$-semilinear map. For $a\ne0$, divide by $a$ to use the affine
chart. At $a=0$ use the directions. Thus $S$ induces the whole point bijection.
Its value at $1$ lies in $k'^\times$ because $\psi[1]=[1]$. Divide $S$ by that scalar
to achieve $S(1)=1$ without changing any projective point.

Here is the scalar comparison used twice below. For additive bijections $T_1,T_2$ with
the same projective action and with distinct source directions mapping to distinct target
directions, write $T_2(x)=a_x T_1(x)$ for $x\ne0$, $a_x\in k'^\times$. For independent
$x,y$ compare the equality at $x+y$ with the sum of those at $x,y$. This forces
$a_x=a_y=a_{x+y}$. For dependent nonzero vectors, compare each with a vector outside their
common line. Thus $a_x$ is a single scalar, even for maps with unspecified companions.

Fix $b\ne0$. Apply the comparison to $T_1(x)=S(bx)$ and $T_2(x)=S(b)S(x)$. They are
additive bijections with the same projective action by multiplicativity of $\psi$,
and both preserve distinctness of directions. At $x=1$ they agree, so the scalar is one.
Consequently $S$ preserves multiplication, also at zero, and is a field isomorphism.
A second field isomorphism inducing the same point map is additive and normalized at $1$.
The same comparison with $S$ proves equality. This proves the lemma in arbitrary
characteristic with no separability condition on a chosen function.

Lean takes $[1]$ as the origin of both charts. It chooses a hyperplane complementary to
the line of $1$ and uses its image as the target hyperplane. The semilinear lift sends
$1$ to $1$ by construction.

**Lemma 13 (arbitrary subgroups).** The signed field isomorphism found on full-constant
quotients carries $H$ to $H'$ and induces $\Phi$ on the original relative rings.

Lean declarations are `Heights.subgroups_match_finite`, `two_place_factor`,
`no_twist` and `reconstruction`.

**Proof.** Apply Lemma 12 to the oriented $\psi$ of Lemma 6. Undoing the orientation
gives $[x]\mapsto[(\sigma x)^\epsilon]$ on the full quotient. Both full constant groups
are exactly the multiplicative torsion, so $\sigma$ identifies them. The degree-one map
upstairs identifies the torsion groups $k^\times/H$ and $k'^\times/H'$. Since $q=Q$,
their cardinalities give $|H|=|H'|$. In the finite cyclic group $k'^\times$ there is
a unique subgroup of this order, hence $\sigma H=H'$. Compose $\Phi$ with the inverse
of the signed map of rings so obtained. Its remaining action on $K^\times/H$ has the
form $z\mapsto z\chi(z)$ with $\chi$ valued in $k^\times/H$, by taking the quotient
of the image by the original class. Commutativity makes $\chi$ a homomorphism.

At every place the remaining map preserves orders with sign $+1$. By Lemma 7 it preserves the
image of $U_P^1$ modulo $H$. For $z$ in that image its ratio $\chi(z)$ therefore has first-unit
image as well. Reduction embeds $k$ in $\kappa(P)$, so a constant whose residue belongs to
$\bar H$ lies in $H$. Thus $\chi$ kills every first-unit image.

For $x\in K^\times$ choose distinct $P,W$ where $x$ is a unit. We can prescribe
$a(P)=1$ and $a(W)=x(W)^{-1}$ simultaneously. Indeed take a third place $T$ and $n$
so large that $nT-P-W$ and $nT$ have degree at least $2g_K-1$. Evaluation on
$\mathcal L(nT)$ to $\kappa(P)\oplus\kappa(W)$ has kernel $\mathcal L(nT-P-W)$
by the two order inequalities. Riemann–Roch gives rank $d_P+d_W$, hence surjectivity.
The prescribed $a$ is nonzero and satisfies $a\in U_P^1$, $ax\in U_W^1$. Dividing
their character values gives $\chi([x])=1$. The ring is generated by degree one over
$\mathbb Z$, so the remaining ring automorphism is the identity.

Lean gets the two principal-unit factors by weak approximation
(`TauCeti.Place.exists_forall_valuation_sub_lt_one`), prescribing closeness to $1$ at
$P$ and to $x^{-1}$ at $W$.

**Lemma 14 (uniqueness and converse).** The inducing pair for a given $\Phi$ in F2 is unique.
Every signed isomorphism of these pairs gives the asserted graded height isometry.

Lean declarations are `field_constants`, `full_reconstruction`,
`reconstruction` and `inducing_isometry`.

**Proof.** Any abstract field isomorphism sends the algebraic elements over the prime
field onto their counterparts. It therefore restricts to an isomorphism of exact
constant fields. Transport of the valuation ring and its normalized order gives a place
bijection with positive order matching. The induced residue field isomorphism is
semilinear over the constant isomorphism, so residue degrees agree. For a signed field
map this same place bijection matches orders with its asserted sign. The full-constant
degree-one map of $\Phi$ thus forces the sign by the uniqueness in Lemma 4. With that sign
removed, Lemma 12 gives the unique field map. Conversely a field isomorphism of pairs
respects the integral Steinberg relations and the additional constant relations. It gives
a graded isomorphism with inverse induced by the inverse field map. The transported orders
and degrees preserve pole degree, and the grading sign acts on degree one by identity or
inversion, both height isometries by Lemma 3. This proves F2.

In Lean, `full_reconstruction` uses `field_constants` to transport places for
each candidate inducing map, which lets F1 identify the sign before the field map
is compared on projective points.

## Tests

- On $\mathbb F_q(t)$ the places are the monic irreducibles and infinity. The rational
  places number $q+1$. A pure quadratic constant extension preserves heights on the
  embedded group by Lemma 1 but has $q^2+1$ rational places. A surjective similarity
  would match degrees and constant cardinalities by F1
  (`ratFunc_no_scales_of_card_ne`). Explicitly, for
  $a\in\mathbb F_{q^2}\setminus\mathbb F_q$ the class of $t-a$ has no representative
  in $\mathbb F_q(t)$, since an old function vanishing at $a$ also vanishes at $a^q$.
- Absolute Frobenius $x\mapsto x^p$ multiplies every order and pole degree by $p$ in
  its ambient field. A uniformizer class cannot lie in its image even modulo constants,
  since its order is one. As a map *onto the field $K^p$ with its own primitive orders*
  Frobenius is an isomorphism. Those orders take $x^p$ to the old order of $x$ at the
  corresponding place. Coefficient Frobenius on $k(t)$ instead fixes $t$ and acts by
  $p$-power on coefficients. It is invertible since $k$ is finite. It permutes
  irreducibles of the same degree and has scale one. F2 allows this action on constants.
- A smooth projective genus-zero curve with exact finite constants has a rational point.
  For example its anticanonical system realizes it as a plane conic. For a ternary
  quadratic form $F$ defining it, count affine zeros in $k^3$ modulo the characteristic
  by summing $1-F^{q-1}$. Since its total degree is $2(q-1)<3(q-1)$, each monomial of $F^{q-1}$
  has some exponent $<q-1$.
  Summing over that variable gives zero in $k$. For positive exponent this follows by
  summing over the cyclic group $k^\times$, and for exponent zero the sum is $q=0$ in $k$.
  The initial $1$ sums to zero as well. Thus the zero count is divisible by $p$,
  so the origin cannot be the only zero. A smooth conic with a rational point is rational
  by projection from the point. Over other fields an anisotropic conic can have no
  rational point. Neither the divisor shift, the one-place counts, nor residue sampling
  needs a rational point. Each uses closed points of unrestricted degree.
  [Genus-zero curves and the conic model](https://stacks.math.columbia.edu/tag/0C6L)
- On $k(t)$ an automorphism, after removing its action on $k$, sends $t$ to a generator
  $A(t)/B(t)$ in reduced form. Its pole degree is $\max(\deg A,\deg B)$ by counting
  finite poles and the possible pole at infinity. It must equal one. Thus the generator
  is $(a t+b)/(c t+d)$ with $ad-bc\ne0$, and the inverse matrix gives the converse.
  F2 therefore allows $\mathrm{PGL}_2(k)$ and the coefficient automorphisms, together
  with the grading sign. Substitution $t\mapsto 1/t$ is a field automorphism with positive
  order orientation. The grading sign acts by inversion on *every* degree-one class.
- F1 alone allows more permutations. On $\mathbb F_2(t)$ interchange the irreducible
  cubics $a=t^3+t+1$, $b=t^3+t^2+1$ in the free group on monic irreducibles (neither
  has a root in $\mathbb F_2$). Keep the other generators fixed. Infinity retains its
  order since the two degrees agree, so this is a height isometry. For $x=t^2a$,
  $1+x=(t+1)^3(t^2+t+1)$ is fixed. At $W=(t^2+t+1)$ it has order one while the
  exchanged $t^2b$ reduces to $t\ne1$ (use $t^3=1$ there). Thus the transported
  Steinberg pair has nontrivial tame in $\mathbb F_4^\times$. No graded integral map
  induces this exchange, even for this smallest constant field.
