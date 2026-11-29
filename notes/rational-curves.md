# Rational Milnor K-theory of curves over algebraic extensions of the rationals

Lemmas 1–11 give a written proof of the theorem checked in Lean as
`MilnorAlgDep.MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`. Blueprint §10 also
records alternative arguments used in Lean.

**Theorem.** Let $k,l$ be algebraic extensions of $\mathbb Q$, and $K/k,L/l$ function
fields of one variable. Every graded $\mathbb Q$-algebra isomorphism of their absolute
rational Milnor rings is $r^{\deg}\circ\tau_*$ for a unique pair consisting of a field
isomorphism $\tau:K\to L$ and $r\in\mathbb Q^\times$. In degree $d$ the multiplier is
$r^d$. Conversely, each such pair gives a graded isomorphism.

A one-variable function field is finite over a rational function field over its base.
The genus is arbitrary and the curves need not have rational points. We prove the version with
both bases algebraic. It includes number fields, the algebraic closure of the rationals, its
maximal abelian subextension, and algebraic real closures of number fields. The proof needs no
bound on the roots of unity of bounded *relative* degree over either base. Its arithmetic takes
place in individual finite extensions of the *rationals*. Algebraicity supplies a common
algebraic closure for geometric evaluations, descent of the diagonal source constants, and the
input recognizing constants. We make no claim of necessity beyond the scope of this argument.

In namespace `MilnorAlgDep.MilnorKQ`, with `open TauCeti`, the statement is

```lean
theorem existsUnique_eq_degScale_comp_map_functionField'
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp
        (map (p.1 : K →+* L) bot_le)
```

The primed form allows the given bases to be smaller than the full fields of constants.
The pair does not specify an identification of those smaller bases. The Lean names below
are in `MilnorAlgDep.Kronecker.RationalCurve` unless qualified with `MilnorKQ`. The
module list and proof map are in the [rational reconstruction README][lean-map].

## Inputs

Names without an outer project namespace below are in `MilnorAlgDep` or its `Kronecker`
namespace. Write $V(F)=\mathbb Q\otimes_{\mathbb Z}F^\times$ additively, $[x]=1\otimes x$
for $x\ne0$, and $\mu(F)$ for the group of roots of unity. Lean also sets `ratCls 0 = 0`.
Products, division and statements about torsion of representatives below use nonzero elements.

- Machine-checked: `MilnorK.ratEquiv`, `MilnorK.ratEquiv_comp_ratMap`,
  `MilnorK.map_baseChange_grade`, `MilnorK.degScale_ratEquiv_tmul`, `MilnorKQ.degOneEquiv`,
  `MilnorKQ.eq_degScale_comp_map`.
  These identify the rings, induce inverse linear equivalences in degree one, and upgrade a
  scaled equality on unit classes to equality of graded maps.
- Machine-checked: `TauCeti.IsFunctionField.algebraicClosure`,
  `TauCeti.IsFunctionField.finiteDimensional_algebraicClosure`, `functionFieldCurveData`,
  `functionFieldCurveData_allPlaces`. We can replace each base by its relative algebraic closure
  in the given function field, which is a finite extension and is integrally closed in that
  field. Henceforth use $k,l$ for these full constants. Use `TauCeti.Place k K` for the points
  of $X$, and `TauCeti.Place l L` for those of $Y$. Their residue fields are finite
  extensions of their respective bases (`TauCeti.Place.finiteDimensional_residueField`).
- Machine-checked: `CurveData.ordQ`, `CurveData.unitQ`, `MilnorKQ.isRatTameCompatible_degOne`,
  `map_mem_constSubmodule_iff_mem_of_bijective`, `exists_ratLocalCorrespondence`,
  `RatLocalCorrespondence.unitQ_map_ratCls_eq`, `RatLocalCorrespondence.symm`. These supply the
  inputs for Lemma 1 in both directions. `CurveData.exists_v_lt_one` gives a zero of a
  nonconstant and `CurveData.finite_mulSupport` bounds the zeros and poles of a nonzero function.
- Machine-checked: `VOf.exists_nsmul_eq_cls`, `VOf.cls_eq_zero_iff`, `ratCls_eq_ratCls_iff`.
  Every rational class has an integral multiple represented by a unit. Equality of two absolute
  unit classes means their ratio is torsion. In particular every field embedding induces an
  injection on rational classes, by clearing one denominator and reflecting a power equality.
- Machine-checked: `theoremA_perfect`, `VAlgIndep.cls_iff`. For a homomorphism from the
  ordinary units of a field to the rational multiplicative group of a perfect field relative
  to relatively algebraically closed constants, these give a scaled field embedding under
  the four conditions verified in Lemma 4. This is the multiplicative Theorem A of the blueprint.
- Machine-checked: `Kronecker.PolynomialPair.exists_relation_pow` and
  `Kronecker.PolynomialPair.exists_finite_zpow_scalings`. The former gives one nonzero
  polynomial on coordinatewise positive powers of **all** zeros of a given nonzero polynomial
  over any field extension. The latter bounds the second constant factor in identities
  $G(A t^p,B(1-t)^p)=0$ for a transcendental $t$, nonzero constant factors and
  $p\in\mathbb Z\setminus\{0\}$. We use both in Lemma 5. The already proved
  `Kronecker.exists_ringHom_pow_eq_of_polynomial_relation` and its surjective variant take
  a multiplicative group homomorphism with finite kernel between characteristic-zero fields.
  The number-field application after Lemma 11
  is a written alternative for number-field constants.
- Machine-checked: `NumberField.exists_conjugate_one_le_norm` gives a complex embedding at
  which a nonzero algebraic integer has absolute value at least one. Its proof uses the
  nonzero integral absolute norm. `Kronecker.finite_rootsOfUnity_adjoin` gives finiteness of
  roots of unity in a field generated over $\mathbb Q$ by finitely many algebraic numbers.
  `Rigidity.eq_or_eq_conj_of_norm_eq` determines a complex number up to conjugation from
  its distances to two real centres. `subfield_eq_top_of_forall_pow_mem` is Kaplansky's theorem
  that a subfield of a characteristic-zero field containing some positive power of every
  nonzero element is the whole field.
- Machine-checked: `Filter.hyperfilter` and `Filter.hyperfilter_le_cofinite` give an
  ultrafilter on the naturals containing every cofinite set. `Kronecker.PolynomialPair.constHom`
  embeds a field diagonally in its ultrapower. The new arithmetic of this ultrapower is
  proved in Lemma 3.
- Classical: a finite separable extension has as many embeddings in an algebraic closure
  over its base as its degree (Mathlib `AlgHom.card_of_splits`).
  We use this even when the base is a rational function field. The geometric interpretation
  of the places is the nonsingular proper model of a one-variable function field. Its
  nonconstant functions give finite surjective maps to the projective line. Below we use
  the valuation formulation.
  [Stacks Project, §53.2, Lemma 4 and Theorem 6](https://stacks.math.columbia.edu/tag/0BXX).

## 1. Points, constants and evaluation

The place, constant and residue correspondence is formalized by `horizontal_of_graded`
and `horizontal_of_graded_symm`. The order formula is
`Kronecker.RatLocalCorrespondence.ordQ_map`.

Let $\psi:V(K)\simeq V(L)$ be the degree-one part. There are an isomorphism
$\alpha:V(k)\simeq V(l)$ induced by $\psi$, a bijection $\pi:|Y|\to|X|$, and nonzero
rational numbers $r_P$ such that

$$
 \operatorname{ord}_{P,\mathbb Q}\psi=r_P\operatorname{ord}_{\pi P,\mathbb Q}.
$$

If $f(\pi P)=e\in k^\times$ and $[g]=N\psi[f]$, for $N>0$, then $g$ is a unit at
$P$ and $[g(P)]=N\alpha[e]$ in $V(\kappa(P))$, using the constant embedding on the right.

**Proof.** Apply rational tame compatibility to the graded map and its graded inverse.
The constants criterion identifies the two constant subspaces. Each is the image of the
rational multiplicative group of its base, by `constSubmodule` and denominator clearing.
This gives $\alpha$. The local correspondence theorem, with `AllPlaces` on both sides, gives
the order formula and identifies the kernels of `unitQ`. On the kernel of the order, `unitQ`
records the rational class of the residue. Indeed $\mathcal O_P^\times\to\kappa(P)^\times$
is onto, with kernel $1+\mathfrak m_P$, and $\ker(\operatorname{ord}_P)=\mathcal O_P^\times$
on ordinary units of the field. Tensoring both exact sequences with $\mathbb Q$ is
localization, hence exact. Thus quotienting the order kernel by the `unitQ` kernel gives
$V(\kappa(P))$, and constants reduce by inclusion. Here $f(\pi P)=e$ means
$v_{\pi P}(f-e)<1$ in multiplicative valuation notation. The ratio $f/e$ is a principal
unit there. Its `unitQ` vanishes, as does that of its image. The order formula gives order
zero for $g$, and comparison with $e$ gives the claimed residue.

For every nonconstant $f$ and every $e\in k$, $f-e$ is nonconstant and has a zero by
`CurveData.exists_v_lt_one`.
A point lies over at most one such $e$, since the valuation is trivial on the constants.
Consequently functions agreeing at a point in each of infinitely many distinct transported
fibres are equal, provided both are regular there. Their difference would otherwise have
infinitely many zeros. This test applies even to curves without a degree-one place. ∎

## 2. One equation up to torsion for nonzero constants summing to one

Formalized as `phaseRelation_of_horizontal`.

Fix an embedding $i:l\hookrightarrow D=\overline{\mathbb Q}$ and identify $l$ with its
image when taking values. There is a nonzero $F\in l[U,V]$ such that for every $z\in D$
some $w\in D$ has $F(z,w)\ne0$, and for every $x,y\in k^\times$ with $x+y=1$ there are
$a,b\in D^\times$ satisfying

$$
 [a]=i_*\alpha[x],\quad [b]=i_*\alpha[y],\qquad F(a,b)=0.
$$


**Proof.** Fix one nonconstant $f$. Clear a common denominator and take
$[g]=N\psi[f]$, $[h]=N\psi[1-f]$. The first function is nonconstant. Membership of its class
in the constant subspace would put a positive power of the corresponding source function in
the constants, up to a root of unity. Full constants are relatively algebraically closed.
There is a nonzero $J(g,h)=0$ over $l$ by transcendence degree one. Write $J$ as
a polynomial in $V$ over $l[U]$, and divide all coefficients by their gcd. The removed
factor is nonzero at $g$, since $g$ is transcendental over $l$. The remaining coefficients
generate the unit ideal in $l[U]$, so never vanish simultaneously, even over an extension.
Put $F(U,V)=J(U^N,V^N)$ with this primitive $J$. Substitution is injective on monomials
and preserves the asserted nonvanishing on vertical lines.

Choose any $Q$ over $f=x$, take $P=\pi^{-1}Q$, and embed $\kappa(P)$ in $D$ over
$l$. This is possible by algebraicity. Lemma 1 evaluates both units, including $h$ since
$1-f=1-x=y$ there. Take $N$-th roots $a,b$ of their two nonzero residues in $D$.
Dividing the equalities of classes by $N$ gives the result. All unit sum-one pairs have
$x\ne0,1$. The argument works at each of their fibres, including ramified ones.

Choose once $a(x)\in D^\times$ representing $i_*\alpha[x]$ for every unit $x$. Such
representatives exist since taking roots in $D$ clears any denominator. The choice is
multiplicative modulo $\mu(D)$. The conclusion says $F(\xi a(x),\eta a(y))=0$ for suitable
$\xi,\eta\in\mu(D)$, independently for each pair. This distinction from an equation on an
honest homomorphism matters even for $k=l=D$. ∎

## 3. Two independent images over the field generated by roots of unity sequences

Formalized as `independent_scales`.

Choose a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$. Say *large* for membership in
$\mathcal U$. Write $S=k^{\mathbb N}/\mathcal U$, $\Omega=D^{\mathbb N}/\mathcal U$,
with sequences identified when equal on a large set. A nonzero germ is inverted on the set
where it is nonzero. Write $M\subset\Omega^\times$ for the germs represented
by sequences of roots of unity, $F_0=D(M)$, and $H\subset\Omega$ for the relative algebraic
closure of $F_0$. Transitivity of algebraicity makes $H$ relatively algebraically closed in
$\Omega$. Thus $M\subset H^\times$, $M\cap D^\times=\mu(D)$, and $M$ is
saturated in $\Omega^\times$. Indeed, if $u^a\in M$ for a fixed $a>0$, then $u\in M$ by
testing each coordinate on a large set. The orders in different coordinates can be unbounded.

**Claim.** For any positive integer $b$, $t_1=(2^{bn})$ and $t_2=(2^{bn^2})$ are
algebraically independent over $H$.

**Proof.** First work over $F_0$. It is the fraction field of the ring of finite sums
$\sum d_i\epsilon_i$ with $d_i\in D,\epsilon_i\in M$, since these sums form a ring containing
the generators. Clear the denominators of any proposed nonzero polynomial relation. Multiply
by a single positive integer so that the finitely many fixed coefficients $d_i$ are all
algebraic integers (clear the denominators in their monic rational equations by rescaling).
Write the resulting relation coordinatewise on a large set as

$$
              \sum_{i,j} B_{ij}(n)\,2^{b(in+jn^2)}=0 .
$$

The index set is finite. Every $B_{ij}(n)$ is integral. Under every complex embedding its
absolute value is at most a *fixed* $C\ge1$, obtained by summing the largest conjugate modulus
of each fixed coefficient. Every conjugate of every phase has modulus one.
Take the greatest $(j,i)$ lexicographically with nonzero coefficient germ. Restrict to a
large set where that coefficient is nonzero and every higher one vanishes. At each such $n$
choose an embedding of a number field containing that coordinate's coefficients for which the
leading coefficient has modulus at least one. Otherwise its nonzero integer norm would have
modulus less than one. The embedding fixes the powers of two. Divide by the leading power.
For every lower term the exponent gap tends to $+\infty$, by lexicographic order, so the sum
of their moduli is less than one for all sufficiently large $n$, uniformly in the embedding.
This contradicts the relation on the intersection of two large sets.

Independence persists on passing to the algebraic extension $H/F_0$. Indeed dependence of
the first element would make it algebraic over $F_0$, and dependence of the second over
$H(t_1)$ would make it algebraic over $F_0(t_1)$, by transitivity. ∎

## 4. Applying the multiplicative Theorem A

Formalized as `phaseTheoremA`.

For $x\in S^\times$ let $A_x=(a(x_n))$, filling nonunit coordinates of a representative
with $1$ before applying $a$. In the target relative to $H$, the assignment
$x\mapsto[A_x]$ is a group homomorphism $B:S^\times\to(\Omega^\times/H^\times)_{\mathbb Q}$.
There are a field embedding $\theta:S\to\Omega$ and $p/q\in\mathbb Q^\times$, with $q>0$
integral and $p\in\mathbb Z$, such that

$$
 C_x=A_x^q/\theta(x)^p\in H^\times .
$$

Moreover $E=\{0\}\cup\{x:A_x\in H^\times\}$ is a proper subfield of $S$ containing $k$,
and $x\notin E$ implies $\theta(x)$ transcendental over $H$.

**Proof.** The assignment is well defined on germs by eventual equality. Its multiplicative
defect belongs to $M$. The quotient by $H^\times$ is torsion-free since $H$ is relatively
algebraically closed, so $\ker B=E\setminus\{0\}$. For $x+y=1$ in units of $S$, choose
phases coordinatewise on the large set of unit sum-one pairs. Lemma 2 gives
$F(\xi A_x,\eta A_y)=0$ with $\xi,\eta\in M$. If $x\in E$, the specialization in the
second variable is nonzero by the unit-ideal property, with coefficients in $H$. Then
$A_y$ is algebraic over $H$ and belongs to $H$. Thus $E$ is closed under $1-x$,
including the two endpoints. It contains diagonal $k$. Its nonzero elements form a group,
so $a-b=a(1-b/a)$ gives subtraction for $a\ne0$, and $-1\in E$ treats $a=0$.

For Theorem A, (A1) is this kernel description. For (A2) the displayed equation is a genuine
nonzero polynomial relation over $H$ on $A_x,A_y$, by invertible scalings of the variables.
`VAlgIndep.cls_iff` converts this to dependence of the relative classes. For (A3), take
$[u]=b\,\alpha^{-1}[2]$ with $u\in k^\times$, $b>0$, by denominator clearing. For
$x=(u^n),y=(u^{n^2})$ the representatives are $t_1,t_2$ of Lemma 3 up to factors in $M$.
These scalings preserve algebraic independence over $H$, giving (A3) and $E\ne S$.
(A4) is vacuous and the target is perfect since its characteristic is zero. Theorem A gives
$\theta^{-1}(H)=E$ and the class equality of scale $p/q$. Clear $q$ and use the
torsion-free quotient again to obtain $C_x$. Relative algebraic closure now implies the
assertion about $\theta(x)$. The map $x\mapsto C_xM$ is multiplicative. ∎

## 5. Descent to the two fields of constants

Formalized as `phaseConstants`.

There are $s\in\mathbb Q^\times$ and an isomorphism $\sigma:k\to l$ with
$\alpha[x]=s[\sigma(x)]$ for all $x\in k^\times$.

**Proof.** Apply `exists_relation_pow` to the single $F$ and $q$ of Lemmas 2 and 4.
It gives a nonzero $G$ vanishing on the $q$-th powers of every zero pair. For $x\notin E$
put $y=1-x$ and $t=\theta(x)$. We have

$$
          G(\xi^q C_x t^p,\ \eta^q C_y(1-t)^p)=0 .
$$

The scalings are nonzero elements of $H$. Since $t$ is transcendental over $H$, this is
an identity of rational functions in an indeterminate. The first scaling ranges over a finite
subset of $H$, independent of $x$. Apply `exists_finite_zpow_scalings` with the variables
exchanged and parameter $1-t$. Explicitly, for $p<0$ invert the variables in $G$ and
clear monomial denominators, inverting the scalings as well. For $p>0$, or after this
reduction, divide out the largest power of the second variable and set $t=1$ in the
resulting polynomial identity. Its specialization $G_0(U,0)$ is nonzero, so the first scaling
lies among finitely many roots (or their inverses). Thus $C_x M$ takes only finitely many
values for $x\notin E$.

Fix such an $x$ and diagonal $c\in k^\times$. Every $c^j x$ is outside $E$. Two of
$C_{c^j x}M=(C_cM)^j C_xM$ coincide, hence $C_c^d\in M$ for some $d>0$. Saturation
gives $C_c\in M$. The rational minimal polynomial of $c$ splits over diagonal $D$, so
its root $\theta(c)$ in the field $\Omega$ is diagonal. Restriction gives an embedding
$\sigma:k\to D$. Now $A_c$ and $\theta(c)$ are both diagonal. Intersecting $M$ with the
diagonal gives $q\,i_*\alpha[c]=p[\sigma(c)]$ in $V(D)$. Take $s=p/q$.

To descend, fix $z=\sigma(c)$ and any $l$-conjugate $z'$ in $D$. For every integer
$j$ with $z+j\ne0$, the class of $z+j$ comes from $V(l)$ by the same identity for
$c+j$. Clearing its denominator and then killing its individual torsion error puts a positive
power of $z+j$ in $l^\times$. Thus $(z'+j)/(z+j)$ is a root of unity. All ratios belong
to the *one number field* $\mathbb Q(z,z')$. A ratio repeats for two distinct $j$, which
on cross multiplication gives $z'=z$. Separability gives $z\in l$. The identity holds in
$V(l)$ by injectivity. As $\alpha$ is onto, a positive power of each $v\in l^\times$
belongs to $\sigma(k)$, by the same denominator and torsion clearing. Apply
`subfield_eq_top_of_forall_pow_mem` to $\sigma(k)$ to conclude. ∎

## 6. Evaluating a function field along distinct places

Formalized as `specialize_injective_places`.

Let $P_n$ be pairwise distinct places of $L/l$, with embeddings
$j_n:\kappa(P_n)\hookrightarrow D$ over $i:l\hookrightarrow D$. There is a field
embedding $J:L\hookrightarrow\Omega$ over diagonal $l$ which sends $z$ to the germ
of $j_n(z(P_n))$, assigning value zero at a pole.

**Proof.** Every function is regular off finitely many points. For a sum or a product, restrict
to the cofinite set where both inputs are regular and use the residue ring homomorphism there.
The constant $1$ maps to $1$, so this ring map from a field is injective. Each $j_n$
restricts to the same $i$, giving the assertion on constants. The assignment at a pole has
no effect on the germ. ∎

## 7. The field generated by a pair of powers

Formalized as `mem_adjoin_power_pair`.

Let $t$ be transcendental over a characteristic-zero field $l$ in an overfield, let
$u,v$ be roots of unity there, and $m>0$ an integer. Then

$$
 l(u t^m,v(1-t)^m)=l(u,v,t).
$$


**Proof.** Denote the left and right fields by $B,A$. The extension $A/B$ is finite:
first adjoin $u,v$, which are algebraic, and then $t$, whose $m$-th power is known.
It is separable. For any $B$-embedding into an algebraic closure of $A$, denote images
by primes. We have $u't'^m=u t^m$ and $v'(1-t')^m=v(1-t)^m$. Hence
$t'=\zeta t,\ 1-t'=\lambda(1-t)$, with $\zeta,\lambda$ algebraic over $l$ since their
$m$-th powers are ratios of roots of unity. Now
$(\zeta-\lambda)t=1-\lambda$. Transcendence over the algebraic constants implies
$\zeta=\lambda=1$, then $u'=u,v'=v$. Only the inclusion is possible on the field
generators, so $[A:B]=1$. In particular $t$ is a quotient of polynomials over $l$
in the two displayed powers, with nonzero evaluated denominator. This statement also
recovers the scalings themselves in that field. ∎

## 8. Recovering a function

The theorem `recover_powers` supplies a witness transcendental over the target base.
The theorem `exists_pairLift` exports the two rational class equations in `PairLift`.

If the scale in Lemma 5 is negative, compose the graded map with $(-1)^{\deg}$ on the
target. Its degree-one map is $-\psi$, its restriction is $-\alpha$, and Lemma 1 applies
again. Use the oriented map, writing $s>0$ for its scale, until the final step.

For every nonconstant $f\in K$ there is a nonconstant $T_f\in L$ such that

$$
             \psi[f]=s[T_f],\qquad \psi[1-f]=s[1-T_f].
$$


**Proof.** Choose $N>0$ clearing both denominators of the function classes and that of
$s$. Write $[g]=N\psi[f]$, $[h]=N\psi[1-f]$, $m=Ns\in\mathbb Z_{>0}$. For each
$n$ choose $P_n$ over $f=2^n$ via $\pi$, and a residue embedding in $D$ over $l$.
The points are distinct. Lemma 1 and the formula on constants give, for $n\ge1$,

$$
 J(g)=u t^m,\qquad J(h)=v(1-t)^m,\qquad t=(2^n),\quad u,v\in M,
$$

as identities in $\Omega$ for the embedding of Lemma 6. Indeed the two ratios are roots of
unity at each of these coordinates. The single omitted index does not change either germ.

Choose a nonzero polynomial relation on $g,h$ over $l$ and divide out all common monomial
factors $U^aV^b$, which is legitimate as $g,h\ne0$. Call the result $R$.
Both $R(U,0)$ and $R(0,V)$ are nonzero. Lemma 3 makes $t$ transcendental over $H$,
which contains $u,v$. Consequently $R(u Z^m,v(1-Z)^m)=0$ in $H[Z]$. Setting
$Z=1,0$ gives $R(u,0)=R(0,v)=0$. The two nonzero univariate polynomials have diagonal
coefficients and split over diagonal $D$ up to nonzero leading constants. Thus $u,v$ are
diagonal, and membership in $M$ now says that both really are roots of unity.

Lemma 7 puts $u,v,t$ in $l(Jg,Jh)=J(l(g,h))$. Take their preimages $u_0,v_0,T_f$
in $l(g,h)$. Injectivity gives the field identities

$$
           g=u_0 T_f^m,\qquad h=v_0(1-T_f)^m .
$$

The elements $u_0,v_0$ are roots of unity, hence in the full constants $l$. The element
$T_f$ is transcendental over $l$, as its image is $t$. Taking classes and dividing by
$N$ gives the assertions. This construction uses the rational inverse on function fields
only. In particular, it requires no evaluation of its denominator at a possible double point
of the plane image. ∎

## 9. Uniqueness of the lift and translations

Formalized as `translate_pairLift`.

Put $T_c=\sigma(c)$ on constants, including zero. For $c\in k$ and $f\in K$ one has
$T_{f+c}=T_f+\sigma(c)$. In particular the two class identities of Lemma 8 specify the
lift uniquely.

**Proof.** For nonconstant $f$, use the same embedding $J$ of Lemma 6 for both lifts,
sampling the fibres $f=2^n$. Write $t=(2^n)$ and $d$ for the diagonal image of
$\sigma(c)$. The transported constants for $f$ and $f+c$ are $t$ and $t+d$.
Both are transcendental over $H$ by Lemma 3, since $d\in H$.

For either lift $T$ and corresponding transported constant $z\in\{t,t+d\}$, clear
the denominator of $s$ to get $Ns=m>0$. Lemma 1 applied to $T^m$ and $(1-T)^m$ gives
$$
 J(T)^m=u z^m,\qquad (1-J(T))^m=v(1-z)^m,\qquad u,v\in M.
$$
The finitely many indices with sampled constant $0$ or $1$ have no effect on the germs.
The ratios $a=J(T)/z$ and $b=(1-J(T))/(1-z)$ are algebraic over $H$, since their
$m$-th powers lie in $H$. The equality $(a-b)z=1-b$ and transcendence of $z$ force
$a=b=1$ by the same comparison as in Lemma 7 (Lean `eq_of_scaled_complements`).
Consequently $J(T_f)=t$ and $J(T_{f+c})=t+d$. The diagonal formula for $J$ on
constants and injectivity give $T_{f+c}=T_f+\sigma(c)$. On constants this is additivity
of $\sigma$. Taking $c=0$ compares any two lifts of the same function. ∎

## 10. Gluing the functions

Formalized as `glue`.

The function $T:K\to L,\ f\mapsto T_f$, is a field isomorphism.

**Proof.** Write $A=T(a), B=T(b)$. Nonzero arguments have nonzero images. The class
identity gives $T(ab)=wAB$ with $w\in\mu(l)$ for nonzero $a,b$. Indeed the defect
has zero rational class, and any root of unity in $L$ belongs to $l$. It also gives

$$
                  T(a+b)=uA+vB,\qquad u,v\in\mu(l).                 \tag{1}
$$

For nonzero $a,b,a+b$, use $a+b=a(1+b/a)$, translate by $1$ exactly, and use
$T(b)=w'T(a)T(b/a)$ to obtain (1). If $a+b=0$ and $a\ne0$, then $B=-wA$ by
multiplicativity up to torsion and $T(-1)=-1$, so take $u=w,v=1$. A zero argument is
immediate.

If $1,A,B$ are linearly independent over $l$, compare (1) at $(a,b)$ and
$(a+1,b)$. Exact translation makes the latter equality
$uA+vB+1=u'(A+1)+v'B$. Coefficient comparison gives $u=u'=1$.
Comparison at $(a,b+1)$ gives $v=1$. This proves exact addition in the independent case.

For arbitrary nonconstant $a,b$, choose $z\in K$ with $Z=T(z)$ outside the $l$-span
of $1,A,B,T(a+b)$. For existence fix a nonconstant $x$. The functions $T(x^j)$
for $j\ge1$ are nonzero constant multiples of the powers $T(x)^j$ by multiplicativity up
to torsion. These powers are linearly independent since $T(x)$ is transcendental over $l$.
Now $1,B,Z$ are independent, so $T(b+z)=B+Z$. Also $1,A,B+Z$ are independent, so
$T(a+(b+z))=A+B+Z$. If $a+b$ is nonconstant then $1,T(a+b),Z$ are independent.
For constant $a+b$ apply Lemma 9 to $z$. In both cases $T((a+b)+z)=T(a+b)+Z$. Cancellation
gives $T(a+b)=A+B$. Lemma 9 already covers constant summands.

For $a\ne0$, $b$ nonconstant, take $w_0,w_1\in\mu(l)$ from the products $ab,a(b+1)$.
Additivity and division by $T(a)$ give $w_1(B+1)=w_0B+1$. Transcendence of $B$
forces $w_1=w_0=1$. Commutativity covers a nonconstant first factor, the constants use
$\sigma$, and products with zero are immediate. Thus $T$ is a unital field embedding.
Surjectivity of $\psi=sT_*$ on rational multiplicative groups implies that some positive
power of *each* $y\in L^\times$ lies in $T(K)$. Indeed, clear the denominator of a preimage under
$T_*$,
then raise the resulting torsion ratio to its order.
Kaplansky's theorem gives $T(K)=L$. ∎

## 11. The graded map and uniqueness

Formalized as `MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`,
`MilnorKQ.eq_of_degScale_comp_map_eq_functionField`.

Undo the sign change, set $\tau=T$ and let $r$ be the original signed scale. The two maps
$\phi$ and $r^{\deg}\circ\tau_*$ agree on unit classes, hence on the algebra they generate
over $\mathbb Q$, by `MilnorKQ.eq_degScale_comp_map`. The converse uses functoriality and
$r^{a+b}=r^ar^b$, with inverse scale $1/r$.

If two pairs give the same map, applying degree one to $2$ gives $r[2]=r'[2]$.
In characteristic zero no positive power of $2$ equals $1$, so $r=r'$. The composite
$b=\tau'\circ\tau^{-1}$ fixes every rational multiplicative class in $L$. For nonconstant
$x$, write $b(x)=u x,\ b(x+1)=v(x+1)$ with $u,v\in\mu(l)$. Additivity then gives
$(u-v)x=v-1$, hence $u=v=1$. For one fixed nonconstant $x$, every nonzero constant $c$
is the ratio $(cx)/x$ of two nonconstants and is also fixed. Thus $\tau'=\tau$.
This proves uniqueness on the fields themselves, including their full constants. ∎

## A written alternative for number-field constants

This alternative argument for Lemma 5 over number-field constants constructs an actual
multiplicative character. Lemmas 6–11 can then be used with the resulting $\sigma,s$.

**Additional classical input.** A nonzero Laurent polynomial over $\mathbb C$
has at most $22$ times the area of its Newton polygon in torus zeros with both coordinates
roots of unity, unless it has a cyclotomic binomial factor. The bound is uniform under
rescaling the two variables, since this preserves the support.
[Beukers and Smyth, *Cyclotomic points on curves*, §4.1][BS]

Fix $f,g,h,N$ as in Lemma 2. The closure $C$ of $(g,h)$ in the torus is a geometrically
irreducible curve over $l$. Indeed the coordinate ring $l[g^{\pm1},h^{\pm1}]$ injects into
$L$, also after extension of scalars by flatness. Here we use the classical fact that a field
extension with relatively algebraically closed perfect base remains a domain after extension of
constants (geometric irreducibility and separability). [Stacks, Lemma 10.47.8][regular]

The kernel of Laurent evaluation is a height-one prime in a Laurent polynomial UFD, hence
generated by an irreducible equation. A binomial equation
on the geometric image would make $g^a h^b$ constant, for $(a,b)\ne(0,0)$. Such an
element of $L$ must already be in $l$, by independence of $1$ and a nonconstant under
scalar extension. Pull back rational classes and take orders over $f=0$ and $f=1$.
At the first fibre the order of $1-f$ is zero and the order of $f$ is positive, and the
roles reverse at the second. These orders force $a=0,b=0$. This excludes binomial components of
every translate.

At a point over $f=e\ne0,1$, put $a=g(P), b=h(P)$, $E=l(a,b)$. By Lemma 1 both have
a positive power in $l$, clearing a denominator and then a torsion factor. Choose an
embedding $E\hookrightarrow\mathbb C$ over one fixed embedding of $l$. Each $l$-conjugate
pair $(a',b')$ gives a torsion point $(a'/a,b'/b)$ on $(a,b)^{-1}C$. Distinct embeddings
of $E$ give distinct pairs. The classical bound therefore gives $[E:l]\le D_0$ for one
integer $D_0\ge1$ depending only on the pencil. The same count on the whole residue field
could count a single pair many times.

Write $\Lambda_l=[l^\times]\subset V(l)$. The equality $[a]=N\alpha[e]$ already holds
in $V(E)$, by injectivity into the rationalized residue group. Taking the norm gives
$[N_{E/l}a]=[E:l]N\alpha[e]$. Thus $d\alpha[e]\in\Lambda_l$ for all $e\in k^\times$,
where $d=ND_0!$, including $e=1$ since $[1]=0$. Choose representatives and raise each to
$h_l=|\mu(l)|$. This kills all ambiguity and yields a genuine homomorphism
$\beta:k^\times\to l^\times$ with $[\beta(e)]=n\alpha[e]$, $n=d h_l$. Its kernel is
contained in the finite group $\mu(k)$. Using the inverse correspondence gives
$d'\alpha^{-1}(\Lambda_l)\subset\Lambda_k$ for some positive integer $d'$.
For $y\in l^\times$, choose $x$ with $[x]=d'\alpha^{-1}[y]$. This gives
$\beta(x^{h_l})=y^{nd'h_l}$, the required bounded-exponent cokernel.

All roots of unity in extensions of degree at most $D_0$ over $l$ are killed by one
$B>0$. Indeed a primitive $j$-th root has absolute degree $\varphi(j)$, at most
$D_0[l:\mathbb Q]$. There are finitely many such $j$, since $j\le2\varphi(j)^2$
by the prime-power formula for $\varphi$. This uses the classical cyclotomic degree formula
(`IsCyclotomicExtension.finrank` and irreducibility of the rational cyclotomic polynomial).
The torsion elements $a^n/\beta(e)^N,\ b^n/\beta(1-e)^N$ are **in $E$**. Raising to $B$
therefore yields exact equalities. Pick any nonzero relation $J(g^{nB},h^{nB})=0$ over
$l$. The single polynomial

$$
                F(U,V)=J(U^{NB},V^{NB})\in l[U,V]
$$

is nonzero by its monomial exponents, and evaluating on a fibre gives
$F(\beta x,\beta y)=0$ for **every** pair of units with $x+y=1$. No exceptional finite
fibres were dropped. If one starts instead with a relation failing at a genuinely finite list
of inputs $e$, multiplying it by $\prod_e(U-\beta(e))$ includes those inputs.

Apply the machine-checked `Kronecker.exists_surjective_ringHom_pow_eq_of_polynomial_relation`.
It gives a surjective embedding $\sigma$, integers $p\ne0,q>0$, and a character $\chi$
of finite-order values with $\beta(x)^q=\chi(x)\sigma(x)^p$. In $V(l)$ this reads
$qn\alpha[x]=p[\sigma(x)]$. Since unit classes span, the scale is precisely $p/(qn)$.
Alternatively use the embedding-only lemma and apply Kaplansky to its image as in Lemma 5.
The bounded-degree proof of recovery also uses Lemma 7. After orientation take
$Ns$ a positive integer, redo the bound for each new pencil, and kill its two torsion errors
by $B$. Lemma 6 then gives $J(g^B)=t^{BNs}$, $J(h^B)=(1-t)^{BNs}$ on $2^n$-fibres.
Here $t=(2^n)$ is transcendental over diagonal $l$ by the finite root bound alone.

More precisely, in this alternative it suffices that the full algebraic source constants have
finite $\mu(k)$ and, for each $d$, that the set of roots $\zeta$ with
$[l(\zeta):l]\le d$ be finite. The inverse norm step bounds a denominator without lifting
an inverse character. The symmetric bounded-degree torsion condition on both fields is thus
also sufficient. For $l=\overline{\mathbb Q}$ the small-field degree is always one but the
root orders in that degree are unbounded.

The degree estimate serves two different purposes in this argument. Before constructing
$\beta$, the norm requires a uniform multiplier of the denominators. Afterwards only the
orders of the two torsion errors matter. The norm on a varying full residue field multiplies
by its possibly unbounded degree and need not bound the order of a norm-one root of unity.
Qualitative `lang_torsion_points` gives finiteness separately for each translate and supplies
no common bound as $(a,b)$ varies. Lemmas 2–8 dispense with both kinds of bounds.

## Formal proof details

- Lemma 1 clears denominators and compares powers of units at a place. Equality in the
  rational unit quotient gives a power of the ratio in the principal units, which
  yields equality of residue classes directly.
- Lemma 2 uses the content ideal to establish nonvanishing on vertical lines. An
  embedding of the target constants in the algebraic closure of `ℚ` supplies the needed
  residue embeddings. The Lean lemma takes that embedding explicitly and needs no
  separate target characteristic-zero or algebraicity hypotheses.
- Lemma 3 first proves independence over the subring of the ground field represented
  by uniformly bounded algebraic integers. It extends scalars along algebraic
  extensions to the ground field and then to its relative algebraic closure. For each
  leading coefficient, it obtains a large conjugate from the number field generated by
  that coefficient, and extends the embedding to `D`.
- Lemma 4 uses germs of rational classes to represent units modulo phases. It does not
  need a characteristic-zero hypothesis on the source for the application of Theorem A,
  since the target ultrapower already has characteristic zero. In Lemma 5 the same
  representation gives a `ℚ`-vector space for the correction classes. Positive integer
  multiples of a nonzero class are distinct, so the finite-orbit argument directly
  forces the class to vanish. To rule out a conjugate `z' ≠ z` in the descent from `D`, Lean
  shows that the ratios at shifts zero and one generate a number field containing `z` and `z'`.
  This is the two-conjugate argument from the formal proof of Kaplansky's theorem.
- Lemma 8 strips one monomial at a time, swapping variables and replacing the parameter
  by its complement for the other boundary. The recovery lemma uses positivity of the
  resulting power `m`. Denominator positivity is used when cancelling the scale in
  `exists_pairLift`.
- Lemma 9 compares the two lifts through the same ultrapower embedding using the
  scaled-complement argument from Lemma 7. Target exactness, complex absolute values,
  and a count of exceptional fibres are unnecessary.
- Lemma 10 uses only that the root-of-unity factors are nonzero constants. The gluing
  lemma needs characteristic zero on the target for Kaplansky's theorem. Lemma 11
  passes to the full constants and orients the scale by a single degree scaling.

## Differences from the first written proofs

- The target here has both bases algebraic over $\mathbb Q$. Passing to full constants in the
  primed statement preserves this property. A proof requiring bounded-order torsion even in
  degree one misses $\overline{\mathbb Q}$. The finiteness argument in Lemma 5 takes place in
  a fixed number field. The general theorem covers rational function fields when both bases
  are algebraic over $\mathbb Q$. The separate theorem
  `MilnorKQ.exists_eq_degScale_comp_map_ratFunc` requires algebraicity only for the source base
  and permits any characteristic-zero target base.
- Lemma 2 uses a primitive equation and evaluates it at a place over each fibre $f=x$ with
  $x,1-x\in k^\times$. No construction of a geometrically
  irreducible plane image is needed on the main route. In Lemma 4 the kernel field can be
  strictly larger than diagonal $k$ because we kill nonstandard roots of unity *before*
  applying Theorem A. The two images are independent over the target constant field, which
  is the relative algebraic closure of `D(M)` in the target ultrapower. Finite scaling and
  saturation of $M$ give $C_c\in M$ for each diagonal $c\in k^\times$. The rational minimal
  polynomial of $c$ splits in diagonal $D$, so $\theta(c)$ also lies in diagonal $D$.
  The shifted-conjugate argument puts the image of $k$ in $l$, and surjectivity of $\alpha$
  together with Kaplansky’s theorem gives $\sigma(k)=l$.
- Lemmas 6–8 use a single embedding by evaluation along places. The two boundary
  specializations make the scalings diagonal, and the separable two-power argument recovers
  them together with the parameter over the original base. This avoids a descent argument
  for a rational inverse of an image curve, and Lemma 9 can compare any lifts through
  the same field embedding.
- In gluing, independent triples $1,A,B$ allow coefficient comparison, and the powers of
  one nonconstant supply a third function for dependent pairs. This removes the finiteness
  or bounded-degree argument for roots on a translated integer grid. Kaplansky supplies
  surjectivity without reconstructing the inverse a second time.
- An absolute-value proof of the small-field estimate counts intersections with a scaled
  conjugate reciprocal curve by Bézout. Before $\sigma$ is known, one exceptional pair of
  radii can correspond to *infinitely* many parameters. The honest-character lemma requires
  that the same polynomial cover these parameters too. Another approach matches
  vertical valuations, then residue degrees, and bounds denominators by norms. Arithmetic
  versions identify places of the constants using a bounded triangle inequality, the product
  formula and Dirichlet's unit theorem. They require additional inputs about signs and finite
  primes. Neither the finite-prime correspondence nor a common sign of all the $r_P$ is
  assumed here. The only orientation used is the sign of the scale already found on constants.

[regular]: https://stacks.math.columbia.edu/tag/037P
[BS]: https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf

[lean-map]: ../MilnorAlgDep/Kronecker/Rational/README.md#function-fields-of-curves
