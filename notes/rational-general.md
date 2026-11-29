# Rational Milnor reconstruction in characteristic zero

The proofs of Targets A and B are machine-checked in Lean 4. See the Lean names below each
numbered heading and the [module map](../MilnorAlgDep/Kronecker/Rational/README.md).

**Target A.** Suppose $K$ and $L$ have transcendence degree one over $\mathbb Q$.
For each graded $\mathbb Q$-algebra isomorphism $\Phi:A(K)\to A(L)$ of absolute rational
Milnor rings, there is a unique pair $(\tau,r)$ consisting of a field isomorphism $K\to L$
and $r\in\mathbb Q^\times$ such that $\Phi$ in degree $d$ is $r^d\tau_*$.

**Target B.** The same conclusion holds for any two characteristic-zero fields
nonalgebraic over $\mathbb Q$. This is Kronecker dimension at least two in characteristic zero.
In both statements every such pair gives a graded isomorphism.

Sections 1–11 follow the numbering of the eleven lemmas of the curve proof. Section 6
replaces finite support on a curve with a bound on exceptional parameter values. Neither
target requires finite generation, even over the full constant fields. See Blueprint
Theorems 12.1 and 12.6. [Curve proof](rational-curves.md)

Write $A(F)=K^M_*(F)\otimes\mathbb Q$ and $V(F)=F^\times\otimes_{\mathbb Z}\mathbb Q$.
The presentation `MilnorKQ ⊥` has $V(F)$ in degree one and the Steinberg relations
$[x][1-x]=0$ for $x\ne0,1$. A graded isomorphism induces a linear equivalence
$\psi:V(K)\simeq V(L)$. Its inverse is graded by uniqueness of homogeneous components.
Tensoring abelian groups with $\mathbb Q$ is localization, hence exact. Every vector in $V(F)$
has the form $[a]/N$ with $a\in F^\times$ and $N>0$, and $[a]=[b]$ iff $a/b$ is a root of
unity. These are also the denominator and kernel lemmas for `VOf`. Maps of fields induce
injections on $V$. We only take classes of nonzero representatives, apart from the harmless
Lean convention `ratCls 0 = 0`.

Through §11 assume the hypotheses of Target A. Take $k\subset K$ and $l\subset L$ to be the
elements algebraic over $\mathbb Q$. They are relatively algebraically closed by transitivity.
Then $[a]\in V(k)$ implies $a\in k$, since some positive power of $a$ belongs to $k$ after
clearing a denominator and raising a torsion factor to its order. If $f\notin k$, then $f$ is
transcendental and $K/k(f)$ is algebraic. Indeed $k/\mathbb Q$ is algebraic, so a second
transcendental over $k(f)$ would give an independent pair over $\mathbb Q$.

## 1. Points, constants and evaluation

The Lean names below are relative to `MilnorAlgDep`. In this section the declarations
`Point`, `exists_over`, `value_commensurable`, `coordinate_nonempty`, `residue_algebraic`,
`constants_iff`, `residue_exact`, `tame_symbol`, `prime_constants`, `point_under`,
`horizontal_of_graded` and `fibre_rule` are in `Kronecker.RationalGeneral`.
The computation with full constants uses `MilnorKQ.full_constants_trdeg`.

Replace the discrete places and normalized integer orders of Lemma 1 with proper valuation
rings containing the full constants. We write $X(K)$ for this set. Use additive values,
positive at a zero, with $v(0)=+\infty$. For $Q\in X(K)$ write $O_Q$ for its ring,
$\mathfrak m_Q$ for its maximal ideal, $U_Q=O_Q^\times$, $U_Q^1=1+\mathfrak m_Q$,
$\Gamma_Q=K^\times/U_Q$ with its valuation order, and $\kappa_Q=O_Q/\mathfrak m_Q$.
Every nonzero constant is a unit, so reduction embeds $k$ in $\kappa_Q$. Use the same
notation on $L$.

**The value line and the residue field.** Pick $t\ne0$ of positive value $d$ at $Q$.
Such a $t$ exists by properness, taking the inverse of an element outside $O_Q$.
It is transcendental over $k$. For a polynomial in $t$ its lowest nonzero term has strictly
least value. Thus each element of $k(t)^\times$ is a power of $t$ times a unit of residue
in $k^\times$, by factoring the lowest powers from numerator and denominator.
The restricted group is $\mathbb Z d$ and the restricted residue field is $k$.
In a polynomial equation for $x\in K^\times$ over $k(t)$ at least two nonzero terms have
the least value. Comparing them gives $n v_Q(x)=m d$ with $n>0$ and $m\in\mathbb Z$.
The assignment $v_Q(x)\mapsto m/n$ is well-defined, additive, injective and
order-preserving, by multiplying two such equalities by common denominators in the ordered
group. It sends $d$ to $1$. In particular $G_Q=\Gamma_Q\otimes\mathbb Q$ is a rational line.
Any two positive coordinates on this line differ by a positive rational factor.

For a unit $x$ divide its polynomial equation by a coefficient of least value. All resulting
coefficients are regular, their residues lie in $k$, and one coefficient is $1$. Reduction
gives a nonzero polynomial annihilating $\bar x$. Every nonzero residue lifts to a unit.
Thus $\kappa_Q/k$ is algebraic. Neither the index of $\mathbb Z d$ nor the degree of the
residue field needs to be finite.

**All constant fibres occur.** For $f\notin k$ and $e\in k$, the local ring
$k[f]_{(f-e)}\subset K$ has a dominating valuation ring in $K$. Recall the argument.
Among local subrings of $K$ dominating the given one, ordered by domination, choose a maximal
one $B$ by Zorn's lemma. A union of a chain is local with maximal ideal the union of the
maximal ideals. Write $\mathfrak m$ for that of $B$. If both $x$ and $x^{-1}$ are missing
for some $x\ne0$, then $\mathfrak m B[x]=B[x]$ and $\mathfrak m B[x^{-1}]=B[x^{-1}]$.
Otherwise localization at a maximal ideal containing the extended ideal strictly enlarges $B$
and dominates it. The second equality expresses $1=\sum_{j=0}^n b_j x^{-j}$ with
$b_j\in\mathfrak m$. Multiplication by $x^n$ and division by the unit $1-b_0$ makes $x$
integral over $B$. Now $B[x]$ is a nonzero finite $B$-module and the first equality
contradicts Nakayama's lemma. Thus $B$ is a valuation ring. In the application $f-e$ lies in
its maximal ideal, so it is proper and belongs to $X(K)$. We say that $Q$ is *over* $f=e$
when $f-e\in\mathfrak m_Q$. A given $Q$ lies over at most one such $e$ because $k$ injects
into its residue field. In particular, using any positive coordinates,

$$
                  V(k)=\bigcap_{Q\in X(K)}\ker(v_Q:V(K)\to\mathbb Q).
$$

Indeed a representative of a multiple of any class outside $V(k)$ is nonconstant and has
a zero. Conversely all constants have value zero.

**The rational tame symbol.** Put $W_P=(L^\times/U_P^1)\otimes\mathbb Q$ and let
$q_P:V(L)\to W_P$ be the quotient. Reduction on units is surjective with kernel $U_P^1$.
Exactness of rationalization gives

$$
          0\longrightarrow V(\kappa_P)\longrightarrow W_P
            \longrightarrow G_P\longrightarrow 0 .
$$

Under this identification $q_P[u]$ is $[\bar u]$ for $u\in U_P$, and $q_P$ is injective
on $V(l)$ by the injection of fields $l\to\kappa_P$. Choose a positive coordinate on $G_P$,
write $v_P$ for the composite value form on $V(L)$, and set

$$
                 B_P(a,b)=v_P(b)q_P(a)-v_P(a)q_P(b).
$$

It lands in the kernel $V(\kappa_P)$ and is alternating and rational bilinear. For a
Steinberg pair with $v_P(x)>0$, $1-x$ is a principal unit. When $v_P(1-x)>0$ interchange
the entries. When $v_P(x)<0$, $(1-x)/(-x)=1-1/x$ is a principal unit and $[-1]=0$,
so the entries have identical images in $W_P$ and identical values. In the remaining case
both values vanish. Thus $B_P$ factors through $A_2(L)$. It is onto, since a lifted unit
paired with a nonzero-value element gives a nonzero rational scalar times its residue class.
Tensoring the formula with the vector of coordinate $1$ gives an intrinsic symbol in
$V(\kappa_P)\otimes_{\mathbb Q}G_P$. Rescaling the coordinate cancels between the two factors.

**The prime-field bootstrap.** For each target point $P$ put
$m_P(x)=v_P(\psi[x])$ and $u_P(x)=q_P(\psi[x])$ on $K^\times$. They are additive on
products. Applying the tame symbol to the image of the Steinberg relation gives

$$
                 m_P(1-x)u_P(x)=m_P(x)u_P(1-x)\qquad(x\ne0,1).
$$

Here $m_P$ is nonzero on some ordinary element by properness, surjectivity of $\psi$ and
denominator clearing. To use the places theorem we must first locate the prime field.

Let $M=\{0\}\cup\{x\in K^\times:\psi[x]\in V(l)\}$. Its nonzero elements form a group
containing $\mu(K)$. For $x\in M^\times$ of infinite order, $\psi[x]\ne0$.
At every $P$ we have $m_P(x)=0$ and $u_P(x)\ne0$, by injectivity on constant classes.
The determinant then gives $m_P(1-x)=0$ for every $P$, hence $1-x\in M$ by the intersection
formula on $L$. Choose $[z]=N\psi^{-1}[2]$ with $N>0$. Then $z\in M^\times$ has infinite
order, since $2$ has infinite order in characteristic zero.

For $\zeta\ne1$ a root of unity, the elements

$$
                      y_j=(1-\zeta z^j)/(1-z^j),\quad j\ge1,
$$

lie in $M^\times$ by the infinite-order case and are distinct by cross multiplication.
There are only finitely many roots of unity in $\mathbb Q(\zeta,z)$. If $z$ is algebraic,
this is a number field of degree $d$. Minimal polynomials of roots of unity have degree
at most $d$ and integral coefficients bounded in modulus by $2^d$, by their complex roots.
If $z$ is transcendental, a nonconstant rational function of $z$ over $\mathbb Q(\zeta)$
is transcendental over that field, since $z$ is algebraic over the field generated by the
function and the base. Thus the roots of unity already lie in $\mathbb Q(\zeta)$.
Choose $j$ for which $y_j$ has infinite order. Then
$1-y_j=(\zeta-1)z^j/(1-z^j)\in M$, which gives $1-\zeta\in M$. The endpoints $0,1$ also
have complements in $M$. The identity $a-b=a(1-b/a)$ for $a\ne0$, and $-1\in M$, now
give closure under subtraction. Consequently $M$ is a field containing $\mathbb Q$.

**A source ring for each target ring.** Apply the characteristic-zero `TamePair` theorem
over the copy of $\mathbb Q$ in $K$. Its constant conditions are $m_P(c)=0$ for rational
units and $u_P(c)=0$ only for torsion rational units. Both follow from $\mathbb Q\subset M$,
injectivity of $q_P$ on $V(l)$, and injectivity of $\psi$. The determinant gives its remaining
condition. Part (a) supplies a valuation ring $R$ containing $\mathbb Q$, proper because
$m_P\ne0$, with $m_P$ zero on $R^\times$. These are `TamePair.valuationSubring`,
`subring_le_valuationSubring`, `valuationSubring_eq_top_iff` and
`m_eq_zero_of_valuation_eq_one` in [Places.lean](../MilnorAlgDep/Kronecker/Places.lean).

Every $c\in k$ belongs to $R$, since it satisfies a monic polynomial over $\mathbb Q$.
If $c$ had negative value, its leading power would have uniquely least value in that equation.
Apply this also to $c^{-1}$ when $c\ne0$. Thus $R$ is a
point $Q$ over $k$, and $m_P$ factors through $\Gamma_Q$. Its rationalization is a nonzero
functional on $G_Q$, which is a line. In positive coordinates we therefore have

$$
                  v_P\psi=r_P v_Q,\qquad r_P\in\mathbb Q^\times .                 \tag{1}
$$

Part (b), `TamePair.exists_sign_valuation`, applies directly as well. There is no independent
pair over the prime field by the transcendence degree, and $m_P$ is nonzero on some element
of $K^\times$. It gives $\epsilon=\pm1$ such that $\epsilon m_P$
is trivial on the prime field and satisfies the additive valuation inequality on nonzero
sums. The ring of nonnegative value together with zero is proper and contains $k$ by the
monic-equation argument above. Its unit kernel is exactly $\ker m_P$. The sign in this
theorem pertains to one fixed $P$.

This also proves $\psi V(k)\subset V(l)$ by intersection of the target kernels. Applying
the argument to the inverse gives equality and the restricted equivalence
$\alpha:V(k)\simeq V(l)$.

The kernel of $m_P$ on $K^\times$ is exactly $U_Q$. To recover the ring from its units,
take $x\ne0$ outside this subgroup. By the unequal-value sum rule, $1+x$ is a unit exactly
when $x$ has positive value. This proves uniqueness of $Q$ independently of coordinates.
Write $Q=\pi P$. Applying (1) in the two directions shows that the composites recover the
original unit kernels, hence the original rings. Thus $\pi:X(L)\simeq X(K)$ is bijective.
Equation (1) identifies rational value lines. The comparison of signs at *different* points
comes in §11.

**Rational residues.** For $y\ne0$ of positive value at $Q$, (1) gives
$m_P(y)\ne0$ and $m_P(1-y)=0$. The determinant forces $u_P(1-y)=0$. The case $y=0$ is
immediate. By exactness $\psi$ carries the rationalization of $U_Q^1$ into that of $U_P^1$.
The inverse yields equality, as it does for the ordinary unit subspaces by (1). Quotienting
the two nested subspaces gives an equivalence
$\rho_P:V(\kappa_Q)\simeq V(\kappa_P)$. It takes reduced constant classes through $\alpha$,
because all constants are units and the two constant inclusions commute with $\psi$.
In particular, for $e\in k^\times$, $Q=\pi P$ over $f=e$, $N>0$, and $[g]=N\psi[f]$,

$$
                 g\in U_P,\qquad [\bar g]=N\,(\iota_P)_*\alpha[e] .                \tag{2}
$$

Here $\iota_P:l\hookrightarrow\kappa_P$. Indeed $f/e\in U_Q^1$ and $v_Q(f)=0$.
This is equality of rational residue classes, allowing a different torsion error at each point.

## 2. A polynomial for constant pairs

The Lean declarations are `Kronecker.RationalGeneral.phase_of_tests` and
`Kronecker.RationalGeneral.phase_of_horizontal`.

Retain the primitive polynomial construction of Lemma 2. Replace its existence of points and
residue embeddings as follows. Fix $i:l\hookrightarrow D=\overline{\mathbb Q}$. Each
$\kappa_P$ embeds in $D$ over $i$ by algebraicity. Indeed a maximal partial embedding
extends across any missing algebraic element by a root of its transported minimal polynomial.
Unions supply upper bounds for chains. The same argument gives $i$ itself.

Fix $f\notin k$ and clear a common positive denominator to get
$[g]=N\psi[f]$, $[h]=N\psi[1-f]$. Then $g$ is transcendental over $l$ by the
constant-space equivalence. Since $h$ is algebraic over $l(g)$, there is a nonzero
$J\in l[U,V]$ with $J(g,h)=0$. Divide its coefficients in $l[U]$, as a polynomial in $V$,
by their gcd. This preserves vanishing because the removed polynomial is nonzero at $g$.
The resulting coefficients generate $l[U]$, so for every $z\in D$ the polynomial
$J(z,V)$ is nonzero (coefficients are transported by $i$). Set $F(U,V)=J(U^N,V^N)$.
Positive powers preserve distinct monomials, and every vertical specialization of $F$ has a
nonzero evaluation since $D$ is infinite.

The fibre tests in `phase_of_tests` require the fibre rule at every base value $e\in k$.
For $x+y=1$ in $k^\times$, take $Q$ over $f=x$ and $P=\pi^{-1}Q$. Apply (2) also to
$1-f$, with residue $y$. Reducing $J(g,h)=0$ at $P$, embedding the residues in $D$, and
taking $N$-th roots gives nonzero $a,b$ with $F(a,b)=0$, $[a]=i_*\alpha[x]$ and
$[b]=i_*\alpha[y]$. This verifies every clause of `PhaseRelation`. The polynomial is common
to all pairs, though the representatives may depend on the pair.

## 3. Two independent images in an ultrapower

The Lean declaration is `Kronecker.RationalCurve.independent_scales`.

Lemma 3 applies unchanged. For a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$ put
$\Omega=D^{\mathbb N}/\mathcal U$, with $D$ diagonal. Let $M_{\mathcal U}$ be the group
of germs of sequences of roots of unity, and $H$ the relative algebraic closure of
$D(M_{\mathcal U})$ in $\Omega$. Membership in $M_{\mathcal U}$ permits unbounded orders.
Its diagonal elements are roots of unity, by testing one coordinate in a large set of
agreement. The group is saturated because if a fixed positive power is a root of unity,
so is its base, pointwise on a large set. Write “large” for belonging to $\mathcal U$.

For each positive integer $b$, $(2^{bn}),(2^{bn^2})$ are algebraically independent over $H$
(`independent_scales`). Recall why this still controls unbounded torsion. After clearing
denominators over $D(M_{\mathcal U})$, coefficients are sums of fixed algebraic integers times
phases, up to one common integer multiplier. Their conjugate absolute values are uniformly
bounded. For a nonzero leading coefficient choose at each index a complex embedding giving
modulus at least one, using the nonzero integer norm. Order the finitely many exponents
$b(in+jn^2)$ by $(j,i)$ and restrict to a large set where the leading term survives and
higher zero germs vanish. Its gap over each lower exponent tends to infinity, contradicting
a relation. Independence passes through the algebraic extension to $H$. In particular
$t=(2^n)$ is transcendental over $H$.

## 4. The multiplicative Theorem A on the constants

The Lean declarations are `Kronecker.RationalCurve.phaseTheoremA` and `theoremA_perfect`.

Lemma 4 applies unchanged inside the ultrapowers. Here the multiplicative Theorem A is
the existing blueprint theorem. For clarity, choose representatives $a(x)\in D^\times$
of $i_*\alpha[x]$ for $x\in k^\times$, using divisibility of $D^\times$. Write
$S=k^{\mathbb N}/\mathcal U$ and $A_x$ for the germ of coordinatewise representatives
of $x\in S^\times$, filling exceptional coordinates by $1$. Modulo $H^\times$ this gives
a homomorphism since all multiplicative defects lie in $M_{\mathcal U}$. The preimage of
$H^\times$, with $0$ added, is a field $E$ containing diagonal $k$. Indeed the equation of
§2 holds on each unit sum-one pair up to two phases. If $A_x\in H$, the nonvanishing of the
vertical specialization makes $A_{1-x}$ algebraic over $H$, hence in $H$. The group and
complement argument of §1 gives a field.

The relative multiplicative group modulo $H^\times$ is torsion-free by relative algebraic
closedness. This identifies the kernel after rationalization. Sum-one pairs have dependent
images by their nonzero polynomial equation over $H$. Choose $[z]=b\alpha^{-1}[2]$ in
$V(k)$ with $b>0$. The germs of $z^n,z^{n^2}$ have independent images by §3, since their
representatives differ from the two scales only by phases. In particular $E$ is proper.
The characteristic condition is automatic and $\Omega$ is perfect. These are the hypotheses
of `theoremA_perfect` used by `phaseTheoremA`. It gives a field embedding
$\theta:S\to\Omega$ and $s=p/q\ne0$, with $p\in\mathbb Z$, $q>0$ integral, such that
$\theta^{-1}(H)=E$ and $C_x=A_x^q/\theta(x)^p\in H^\times$. Its class modulo
$M_{\mathcal U}$ is multiplicative. The independent pair used here lives in the ultrapower.

## 5. Descent to the constants

The Lean declaration is `Kronecker.RationalCurve.phaseConstants`.

Lemma 5, `phaseConstants`, takes precisely the equivalence $\alpha$, the embedding $i$,
`PhaseRelation`, and a characteristic-zero source $k$ algebraic over $\mathbb Q$. Thus
there exist $\sigma:k\simeq l$ and $s_0\in\mathbb Q^\times$ with
$\alpha[c]=s_0[\sigma(c)]$. Here is the descent in these hypotheses.

Pass the equation of §2 through coordinatewise $q$-th powers using `exists_relation_pow`,
obtaining one nonzero polynomial $G$. For $x\notin E$, put $T=\theta(x)$, transcendental
over $H$. The equation for $x,1-x$ now reads $G(A T^p,B(1-T)^p)=0$, with
$A=\xi^q C_x$, $B=\eta^q C_{1-x}$ for phases $\xi,\eta$. The possible first scalings
form a finite set. For $p<0$ invert both variables and clear monomial denominators.
For positive exponent remove the common power of the second variable from $G$ and specialize
the polynomial identity at $T=1$. Its boundary $G_0(U,0)$ is nonzero and vanishes at the
first scaling (or its inverse). Thus $C_x M_{\mathcal U}$ has finite range off $E$.
For diagonal $c\in k^\times$ all $c^j x$ stay off $E$. Two values coincide, forcing a
positive power of $C_c$ and by saturation $C_c$ itself into $M_{\mathcal U}$.

Now $\theta(c)$ is diagonal since its rational polynomial splits over diagonal $D$.
Writing $\sigma$ initially for the resulting embedding into $D$, we have
$q\,i_*\alpha[c]=p[\sigma(c)]$ by intersection of phases with the diagonal. To see that
$z=\sigma(c)$ lies in $i(l)$, take any conjugate $z'$ over $i(l)$. For every integer $j$
except a possible zero of $z+j$, apply the same equality to $c+j$. Some positive power
of $z+j$ belongs to $i(l)^\times$ by denominator and torsion clearing. Hence
$(z'+j)/(z+j)$ is a root of unity in the fixed number field $\mathbb Q(z,z')$.
Two ratios coincide, giving $z=z'$ by cross multiplication. Separability gives $z\in i(l)$.
Finally, surjectivity of $\alpha$ implies that some positive power of every $y\in l^\times$
belongs to $\sigma(k)$ by the same clearing. The characteristic-zero Kaplansky theorem
`subfield_eq_top_of_forall_pow_mem` gives surjectivity of $\sigma$. [Kaplansky’s lemma][kap]

Orient $\Phi$ by composing with degree scaling by $\delta=\operatorname{sgn}(s_0)$.
For the oriented map use the notation $\psi,\alpha$ again, and $s=\delta s_0>0$.
The same $\pi$ works since the value and principal-unit kernels are unchanged, and the maps
on the quotients are multiplied by $\delta$. This choice uses only the scale on constants.

## 6. Specialization along transported fibres

The declarations in `Kronecker.RationalGeneral` are `finite_bad_fibres`,
`transported_units`, `specialize_of_eventually_mem` and `sample_exists`.

Given a transcendental parameter $f$ and a nonzero element $a$, `finite_bad_fibres` says
that $a$ is a unit at every point over all but finitely many values of $f$.

The conclusion of Lemma 6 for arbitrary distinct places fails. For example, let
$k=\overline{\mathbb Q}$ and $K=\overline{k(t)}$. For every $d>0$ choose $s$ with $s^d=t$.
In $k(s)$ the $d$ places at $s=\zeta$, $\zeta^d=1$, are distinct and lie over $t=1$.
Dominate each valuation ring in $K$ by the argument of §1. Its contraction is the original
ring because the inverse of each excluded nonzero element of $k(s)$ lies in the original
maximal ideal and remains a nonunit. Thus there are at least $d$ points of $X(K)$ over $t=1$ for
every $d$. Along a sequence of distinct such points all residues of $t-1$ are zero.
A unital field embedding cannot send $t-1$ to zero.

Here is a replacement for any injective sequence $e_n$ in $k$. Fix $f\notin k$. Choose
*any* $Q_n$ over $f=e_n$, set $P_n=\pi^{-1}Q_n$, and choose any
$j_n:\kappa_{P_n}\hookrightarrow D$ over the fixed $i$. For $a\in K^\times$, write monic
equations for both $a$ and $a^{-1}$ over $k(f)$. Clear the denominators of their coefficients
by a single nonzero $b(f)$, $b\in k[X]$. For any $Q$ over $f=e$ with $b(e)\ne0$, the element
$f$ is regular and $b(f)$ is a unit, so all the original coefficients lie in $O_Q$.
The monic equations imply $a,a^{-1}\in O_Q$, hence $a\in U_Q$. The zeros of $b$ form a finite
set of exceptional **base values**, simultaneously for every branch above a good value.

Given $z\in L^\times$, take $[a]=N\psi^{-1}[z]$ with $N>0$. Then

$$
                  N v_{P_n}(z)=r_{P_n} v_{Q_n}(a).
$$

The right side vanishes cofinitely since $e_n$ is injective. Thus each $z$ is a unit at
cofinitely many $P_n$. Define $\operatorname{ev}_P$ to be reduction on $O_P$ and zero
elsewhere. For the ultrafilter of §3 define

$$
                    J(z)=\big(j_n(\operatorname{ev}_{P_n}z)\big)_{\mathcal U}.
$$

For any two elements, their regularity sets have cofinite intersection, including when an
element is zero. There both their sum and their product are regular and evaluate by the
residue ring homomorphism. Hence $J$ is a ring map, unital by evaluation of $1$, and injective
since $L$ is a field. Its restriction to $l$ is diagonal $i$. This embeds the whole target
using a single sequence of points and residue embeddings. Each field operation uses only
finitely many regularity conditions.

For the sequence used below, there is also a verification from (2) alone once the branches
are supplied. Choose $[g]=N\psi[f]$. At $e_n=2^n$ the embedded residues of $g$ have classes
$nN i_*\alpha[2]$ in $V(D)$, pairwise distinct since $i_*\alpha[2]\ne0$. Thus the residues
themselves are distinct. As $g$ is transcendental over $l$, any $z,z^{-1}\in L^\times$
satisfy monic equations over $l(g)$. A common nonzero polynomial denominator in $g$ vanishes
at only finitely many of these embedded residues. The same integrality argument on $L$
gives cofinite units. The order-kernel proof above also works when distinct $e_n$ have the
same rational class, for example a sequence of roots of unity.

## 7. A field generated by two powers

The Lean declaration is `Kronecker.RationalCurve.mem_adjoin_power_pair`.

Lemma 7 (`mem_adjoin_power_pair`) applies unchanged. If $T$ is transcendental over a
characteristic-zero field $l_0$, $u,v$ are roots of unity in the overfield and $m>0$,
then

$$
                     l_0(uT^m,v(1-T)^m)=l_0(u,v,T).
$$

Adjoining $u,v$ and then $T$ to the left field gives a finite separable extension, since
the roots of unity are algebraic and then $T^m$ is known. Under any embedding fixing the left
field, denote images by primes. The ratios $a=T'/T$, $b=(1-T')/(1-T)$ have powers
$u/u',v/v'$, so are algebraic over $l_0$. The equality $(a-b)T=1-b$ forces $a=b=1$,
since otherwise $T$ would be algebraic over $l_0$. This fixes all three generators. The
number of embeddings of a finite separable extension into an algebraic closure equals its
degree, which is therefore one.

## 8. Recovery inside the field generated by the representatives

The Lean declarations are `Kronecker.RationalGeneral.recover_in_adjoin` and
`Kronecker.RationalGeneral.pairLift_of_sample`.

Use the two boundary specializations of Lemma 8 with the embedding of §6. Fix $f\notin k$.
Clear the denominators of $s,\psi[f],\psi[1-f]$ simultaneously, getting $N>0$,
$m=Ns\in\mathbb Z_{>0}$ and $g,h\in L^\times$ with $[g]=N\psi[f]$, $[h]=N\psi[1-f]$.
As in §2, $g$ is transcendental and $E=l(g,h)$ is finite over $l(g)$. The pencil lift uses
the sample at $e_n=2^n$.
For $n\ge1$, (2) applies to $f$ and $1-f$ at the same places. Since $\sigma$ fixes the
rationals, the ratios of the embedded residues of $g,h$ to $(2^n)^m,(1-2^n)^m$ have zero
class in $V(D)$ and are roots of unity. Consequently

$$
             Jg=u t^m,\qquad Jh=v(1-t)^m,\qquad u,v\in M_{\mathcal U}.
$$

Take a nonzero relation $R(g,h)=0$ over $l$. Remove the common coordinate powers $U^aV^b$
from its terms. Both elements are nonzero, so the relation still holds, and both $R(U,0)$
and $R(0,V)$ are nonzero polynomials. The polynomial $R(uZ^m,v(1-Z)^m)$ with coefficients
in $H$ vanishes at $t$, so vanishes identically by §3. Setting $Z=1,0$ gives
$R(u,0)=R(0,v)=0$. The boundary polynomials split over diagonal $D$, so $u,v$ are diagonal.
Their membership in $M_{\mathcal U}$ now gives finite order in the field $\Omega$ itself.

Apply §7 with $l_0=J(l)$ to put all of $t,u,v$ in $J(l)(Jg,Jh)=J(E)$.
Write their respective preimages in $E$ as $T_f,u_0,v_0$. Injectivity gives

$$
                    g=u_0 T_f^m,\qquad h=v_0(1-T_f)^m .
$$

The factors $u_0,v_0$ are roots of unity, hence belong to $l$. The element $T_f$ is transcendental
over $l$ because $J(T_f)=t$. In particular $T_f,1-T_f$ are nonzero. Dividing classes by $N$
now gives

$$
                   \psi[f]=s[T_f],\qquad \psi[1-f]=s[1-T_f].                      \tag{3}
$$

This recovers an element in the specific finitely generated field $E$ without requiring
$\psi$ to take the classes of an entire finite-type subfield onto those of another.

## 9. Uniqueness of the lift and translation

The Lean declaration is `Kronecker.RationalGeneral.translate_of_sample`. Translation by zero
gives uniqueness for a sampled parameter.

Lemma 9 uses the same embedding for two proposed lifts. To see uniqueness directly, take
two solutions $T,T'$ of (3). Then $T'=\xi T$ and $1-T'=\eta(1-T)$ with $\xi,\eta\in\mu(l)$.
Each solution is transcendental by the constant-space criterion. Thus
$(\xi-\eta)T=1-\eta$ gives $\xi=\eta=1$. Put $T_c=\sigma(c)$ for all constants.

For translation, fix $c\in k$ and take a single $J$ on $L$ sampled at $f=2^n$.
For $F=f,f+c$ the sampled residues are respectively $e_n=2^n,2^n+c$ at the same source
points. Their transported diagonal-value germs $z=(i\sigma(e_n))$ are $t,t+i\sigma(c)$,
both transcendental over $H$. Omit the finitely many indices where $e_n=0,1$.
For the lift $T_F$, choose $N>0$ with $m=Ns$ a positive integer. Apply (2) to
$T_F^m,(1-T_F)^m$ using (3) for $F,1-F$. The evaluation formula for $J$ gives

$$
         \big(J(T_F)/z\big)^m\in M_{\mathcal U},\qquad
         \big((1-J(T_F))/(1-z)\big)^m\in M_{\mathcal U}.
$$

Write $a,b$ for the respective ratios. They are algebraic over $H$, and
$(a-b)z=1-b$ forces $a=b=1$. Hence $J(T_f)=t$ and $J(T_{f+c})=t+i\sigma(c)$, even if
these lifts were first constructed with different samples. Injectivity and diagonal evaluation
on $l$ give $T_{f+c}=T_f+\sigma(c)$. For constant $f$ this follows from $\sigma$ itself.

## 10. Gluing

The Lean declarations are `Kronecker.RationalGeneral.positive_lift` and
`Kronecker.RationalCurve.glue`.

Lemma 10 (`glue`) applies unchanged. Indeed $T(a)=T_a$ extends
$\sigma$, commutes with translations by constants, preserves nonvanishing, satisfies
$\psi[a]=s[T(a)]$ for every $a\ne0$, and takes nonconstants to transcendentals.

Here is the argument. For $a,b\ne0$, taking classes gives
$T(ab)=w T(a)T(b)$ with $w\in\mu(l)$. Also

$$
                    T(a+b)=u T(a)+v T(b),\qquad u,v\in\mu(l).
$$

If $a,b,a+b$ are nonzero, expand $a(1+b/a)$, use the product formula just obtained
and exact translation by $1$, then substitute $T(b)=w'T(a)T(b/a)$. For $a+b=0$, $a\ne0$,
use $T(b)=-wT(a)$ and take $u=w,v=1$. Zero summands use $T(0)=0$.

Write $A=T(a)$ and $B=T(b)$. If $1,A,B$ are linearly independent over $l$, compare the sum
formulas at $(a,b)$ and $(a+1,b)$. Translation gives $uA+vB+1=u'(A+1)+v'B$, forcing
$u=u'=1$. Using $(a,b+1)$ gives $v=1$. For arbitrary nonconstant $a,b$ choose $z$ with
$Z=T(z)$ outside the $l$-span of $1,A,B,T(a+b)$. Such a $z$ exists among powers of one
nonconstant $x$, since $T(x^j)$ is a nonzero constant multiple of $T(x)^j$ and these powers
are linearly independent. Now $1,B,Z$ and $1,A,B+Z$ are independent, giving
$T(a+(b+z))=A+B+Z$. If $a+b$ is nonconstant, the same independence argument gives
$T((a+b)+z)=T(a+b)+Z$. If $a+b$ is constant, this identity is translation. Cancellation
proves additivity, including constant summands by §9.

For $a\ne0$ and $b$ nonconstant compare the products $a(b+1)$ and $ab$ using additivity.
Division by $T(a)$ gives $w_1(B+1)=w_0 B+1$, whence $w_0=w_1=1$ by transcendence.
Commutativity, the known action on constants and the zero products finish multiplicativity.
We have a unital field embedding $T$. Since $T_*=s^{-1}\psi$ is onto, for every
$y\in L^\times$ there are $x\in K^\times$ and $N>0$ with $[T(x)]=N[y]$. Raising
$T(x)/y^N$ to its finite order puts a positive power of $y$ in $T(K)$. Kaplansky's theorem
again gives $T(K)=L$.

## 11. The graded map, its uniqueness and the local signs

The Lean declarations are `MilnorKQ.existsUnique_eq_degScale_comp_map_trdegOne` and
`MilnorKQ.eq_of_degScale_comp_map_eq_charZero`. The local statements are
`signed_value`, `common_sign`, `value_action` and `residue_action` in
`Kronecker.RationalGeneral`.

Use the degree-one determination in Lemma 11 without change. Undoing the orientation gives
$\psi_{\rm original}=r\tau_*$ for $\tau=T$ and $r=s_0$. Degree-one classes generate the
algebra, so $\Phi=r^{\deg}\circ\tau_*$. Conversely these maps preserve products and grading
and have inverses with field map $\tau^{-1}$ and scale $r^{-1}$.

The uniqueness proof works in *every* positive transcendence degree in characteristic zero.
Applying degree one to $[2]\ne0$ gives the scale. Cancelling it, the two field isomorphisms
differ by an automorphism $b$ of $L$ fixing every class. For $x$ outside the full constants,
write $b(x)=u x$ and $b(x+1)=v(x+1)$ with roots of unity $u,v$ in the constants.
Then $(u-v)x=v-1$ gives $u=v=1$. For one fixed nonconstant $x$, any nonzero constant $c$
is $(cx)/x$, hence is fixed too. This proves Target A.

For the original map, the ring of $\pi P$ is $\tau^{-1}O_P$ since these rings have the same
unit subgroup by (1) and $\psi_{\rm original}=r\tau_*$. Thus $\tau$ induces an ordered
group isomorphism $\gamma_P:\Gamma_{\pi P}\simeq\Gamma_P$ and a residue field isomorphism
$\bar\tau_P:\kappa_{\pi P}\simeq\kappa_P$. The two rational linear maps obtained in §1 are
$r(\gamma_P)_{\mathbb Q}$ and $r(\bar\tau_P)_*$, respectively. The first formula follows by
taking values of representatives and the second by lifting every nonzero residue to a unit.
In any positive coordinates $r_P/r>0$, since $\gamma_P$ preserves the order. This proves
the common sign, and identifies *all* weights with $r$ if coordinates are matched by $\tau$.

### Divisible value groups and divisible multiplicative groups

A nonzero divisible ordered subgroup of $\mathbb Q$ equals $\mathbb Q$. All preceding
arguments work at such points and in mixtures of discrete and nondiscrete points. For example
$K=\overline{\mathbb Q(t)}$ has full constants $k=\overline{\mathbb Q}$ inside it.
Every value has an $n$-th part since a representative has an $n$-th root, and the horizontal
residue fields are $k$ by algebraicity. Every element of $K^\times/\mu(K)$ has an $n$-th
part, unique because an element with a torsion power is torsion. This quotient is $V(K)$.
Even here (3) chooses the unique representative of the scaled class of a nonconstant having
the required complement class. For a primitive sixth root $\zeta$, the two distinct
constants $\zeta$ and $1-\zeta=\zeta^{-1}$ give the same pair of zero classes.
Their images are specified by $\sigma$. Even in this divisible field the scale is read from
$\Phi_1[2]=r[2]$, since the class of $2$ is nonzero. In particular taking $n$-th parts on
$V(K)$ for $n>1$ cannot be absorbed into a field automorphism fixing $2$. Composition gives

$$
            \operatorname{Aut}_{\mathrm{gr},\mathbb Q} A(K)
                 \simeq \mathbb Q^\times\times\operatorname{Aut}_{\rm field}K ,
$$

since the scalings commute with field maps. No choice of compatible systems of roots
is part of the reconstruction.

## 12. Mixed dimensions and Target B

The declarations in `MilnorKQ` are `one_or_independent`, `no_gradedEquiv_one_high`,
`exists_eq_degScale_comp_map_high` and `existsUnique_eq_degScale_comp_map_charZero`.
The isomorphism criterion is `MilnorKQ.nonempty_algEquiv_iff_charZero`.

An independent pair means two elements algebraically independent over the prime field,
which in characteristic zero is the embedded $\mathbb Q$. Every nonalgebraic extension of
$\mathbb Q$ either has transcendence degree one or has an independent pair, by a transcendence
basis. Suppose first that $K$ has degree of transcendence one and $L$ has an independent
pair. Orient a hypothetical graded isomorphism toward $L$. Invoke the one-sided theorem
`TheoremD.exists_eq_of_degOne_bijective`. Its hypotheses are a graded homomorphism bijective
in degree one, one transcendental in the source, an independent pair in the perfect target,
and positive target characteristic implying positive source characteristic. Here the first
hypothesis holds by graded invertibility, $L$ is perfect, and the characteristic implication
is vacuous. We obtain $\Phi=r^{\deg}\tau_*$ for a field embedding $\tau:K\hookrightarrow L$,
$r\ne0$. Surjectivity on $V$ puts a positive power of each target unit in $\tau(K)$ as in
§10. In particular $L/\tau(K)$ is algebraic, contradicting the independent pair since $\tau$
fixes the rationals. Using $\Phi^{-1}$ excludes the reversed mixed case.

When both fields have an independent pair, apply `theoremD` with the fields themselves as
perfect closures, exponential characteristics both $1$. The two inclusion maps in its square
are identities, giving existence on $K,L$. Uniqueness follows from §11. If neither field has
an independent pair, use Target A. This proves Target B, including fields of infinite
transcendence degree. The input theorems and their precise hypotheses are in
[TheoremD.lean](../MilnorAlgDep/Milnor/TheoremD.lean).

## How the formalization is organized

The general proof works over proper valuation rings trivial on the base. The function-field
adapters in `Fiber.lean` identify those rings with places and use finite support on the curve
for the existing specialization theorem. In `Fiber.lean`,
`RationalCurve.horizontal_of_graded` keeps its proof via curve data and
`exists_ratLocalCorrespondence`, with algebraicity over $\mathbb Q$ required only of the
source base. The curve and general proofs share the evaluator for eventual regularity as well
as the phase and pencil arguments. The separate curve theorem applies when both
bases are algebraic over $\mathbb Q$, since then both function fields have absolute
transcendence degree one. The Lean bridge is
`MilnorKQ.existsUnique_eq_degScale_comp_map_functionField_of_trdegOne`.

The Lean proofs implement several steps differently from the arguments above.

- In §1, `exists_over` uses `exists_valuationSubring_of_transcendental` on $f-e$.
  `value_commensurable` uses Mathlib's power comparison for algebraic extensions,
  then computes the value over the parameter field using the highest-degree term
  of a polynomial in $t^{-1}$. For residue algebraicity it argues that a transcendental
  residue would put the field generated by its lift, and then its whole algebraic
  extension, inside the valuation ring. This contradicts properness.
- In §1, `prime_constants` establishes that the class of $2$ transports to the target
  constants by testing the two quotients $(1-z)/(1+z)$ and $(1-z^2)/(1+z^2)$ with
  `Kronecker.eq_zero_of_div_pow_eq_one`. It then uses induction on natural numbers and
  passes to integers and rationals. The pullback uses `TamePair.valuationSubring` and the
  dependence-case conclusions `TamePair.valuation_eq_one_iff` and
  `TamePair.u_one_add_of_valuation_lt_one` on units and principal units.
- The contracted tame symbol in §1 negates the existing `MilnorAlgDep.tameSymbol` after
  evaluating its value factor in a positive coordinate. At the $t$-adic point of
  $\mathbb Q(t)$ with $v(t)=1$, this gives $[2]$ on $\{2,t\}$, while the contraction
  in Blueprint Lemma 7.1 gives $-[2]$. Its determinant agrees with the one modulo
  principal units because the two unit components agree on the value kernel.
  The Steinberg equation is a vanishing identity, so the orientation changes neither
  the fibre multiplier nor the comparison of value signs. The fibre identity allows
  $N=0$, since the quotient maps are linear.
- For §2 the relation is a polynomial in the second variable with coefficients in
  $l[U]$. Lean uses `Polynomial.primPart` and the unit content ideal to control every
  vertical specialization. The same fibre test supplies both reductions at one point.
- For §6 the bad-value bound uses the product of denominators of coefficients of the
  minimal polynomials of $a$ and $a^{-1}$. The source bound transports through the
  rational value quotient. The evaluator takes an arbitrary sequence of points and
  assumes eventual regularity for each input along the ultrafilter.
- In §8 the same boundary lemma is applied twice, swapping the variables for one
  application. The map $J$ is restricted to the two-generator intermediate field so
  that the parameter is recovered there. Its accompanying finite-order factors descend
  to the base by relative algebraic closedness. In §9 both lifts are evaluated by the
  same sample, and translation by zero gives uniqueness.
- In §11 the local value statement identifies the action on rationalized representatives
  and uses positive coordinates for the sign comparison. The residue statement gives an
  actual residue field isomorphism and its scaled action on rational classes.
- In §12 the mixed case uses `TheoremD.exists_eq_of_degOne_bijective`, whose proof
  calls the Lean version of Theorem C with a perfect target. In characteristic zero,
  Kaplansky's theorem makes the embedding surjective, and the independent pair pulls back
  along the resulting surjection. In the case
  with two independent elements on each side, it specializes Blueprint Theorem D to the
  identity perfect closures.

[kap]: ../MilnorAlgDep/Kronecker/Kaplansky.lean
