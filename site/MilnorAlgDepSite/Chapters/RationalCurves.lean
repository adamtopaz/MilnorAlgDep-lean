import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep

set_option pp.rawOnError true

#doc (Manual) "Rational coefficients for function fields of curves" =>
%%%
tag := "sec:rationalcurves"
shortTitle := "Rational coefficients for curves"
%%%

The degree-one group of the rational Milnor ring is $`V(F)=F^\times\otimes_\ZZ\QQ`.
We write $`[x]` for the class of $`x\in F^\times` and $`\mu(F)` for the roots of unity in $`F`.
Every class has a positive integral multiple represented by a unit. Two unit classes agree
exactly when their ratio is in $`\mu(F)`. A field embedding induces an injection on these groups,
by denominator clearing and injectivity on units.

:::thm "10.1" (title := "Rational reconstruction") (tag := "thm:rationalcurves")
Let $`k,l` be algebraic extensions of $`\QQ`, and $`K/k` and $`L/l` function fields of one variable.
Every graded $`\QQ`-algebra isomorphism $`\varphi\colon\Kr_*(K)\to\Kr_*(L)` is
$`r^{\deg}\circ\tau_*` for a unique pair $`(\tau,r)`, where $`\tau\colon K\to L` is a field
isomorphism and $`r\in\QQ^\times`. Conversely, every such pair induces a graded isomorphism.
:::

The Lean statement is {name}`MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`.
The converse is functoriality together with {name}`MilnorKQ.degScale`.

Both bases can be replaced by their relative algebraic closures, which are finite over the
original bases and still algebraic over $`\QQ`. From now on $`k,l` denote the full constants.
The isomorphism identifies the full constants and need not identify the original bases.
Write $`X,Y` for the sets of places and $`\psi\colon V(K)\to V(L)` for the degree-one isomorphism.
As in {cref "sec:curves"}[], we first recover places and residues. Residue classes give
one polynomial equation for constant pairs, with roots of unity allowed in each coordinate.
Apply {cref "thm:A"}[] from the ultrapower of $`k` to the ultrapower of $`D=\overline{\QQ}`.
The target constants are the relative algebraic closure of $`D(M)`, where $`M` consists of
germs of sequences of roots of unity.
A second evaluation into the target ultrapower recovers functions from their rational classes.

# Places, residues and the equation on constants

:::prop "10.2" (title := "Rational local correspondence") (tag := "prop:ratlocal")
There is a restriction $`\alpha\colon V(k)\xrightarrow{\sim}V(l)` of $`\psi`, a bijection
$`\pi\colon Y\to X`, and $`r_P\in\QQ^\times` with
$`\ord_{P,\QQ}\circ\psi=r_P\ord_{\pi(P),\QQ}`, where the orders are extended linearly.
If $`f(\pi(P))=e\in k^\times` and $`[g]=N\psi[f]` with $`N` a positive integer, then $`g` is a unit
at $`P` and $`[g(P)]=N\alpha[e]` in $`V(\kappa(P))`, with constants included via the residue map.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.horizontal_of_graded}

:::proof
Let $`u_P` be the map to the rationalized group of units of the field modulo principal units,
$`V_P` from {cref "ss:curvesdegone"}[].
The tame symbol, tensored with $`\QQ`, applied to the image of the Steinberg relation gives

$$`(\ord_{P,\QQ}\psi[1-x])u_P\psi[x] = (\ord_{P,\QQ}\psi[x])u_P\psi[1-x].`

Indeed the identity of {cref "lem:tamecons"}[] (b) is bilinear in the two classes, and one may
clear their denominators. A class is in $`V(l)` precisely when all orders vanish, by clearing
one denominator and using (C1). To see that constants correspond, put
$`M_0=\{0\}\cup\{x\in K^\times:\psi[x]\in V(l)\}`.
If $`x\in M_0` is a non-torsion unit, $`u_P\psi[x]\ne0` since constants inject into the rational
residue group. The displayed identity puts $`1-x` in $`M_0`.
For any subfield $`E\subset M_0`, $`(\ord_{P,\QQ}\psi[\cdot],u_P\psi[\cdot])` is a tame pair
for $`E\subset K`. {cref "thm:places"}[] (a) and integral closure of its valuation ring imply
that units algebraic over $`E` have zero image under all these orders.
By surjectivity the preimage of $`[2]` has a positive integral multiple represented by a
non-torsion unit of $`M_0`. As in {cref "prop:constants"}[] (c), for such a unit $`z`,
$`(1-z)/(1+z)` or $`(1-z^2)/(1+z^2)` is non-torsion by {cref "lem:numbers"}[]. Closure under
$`1-x` for non-torsion units then gives $`2\in M_0`, and successively all integers and $`\QQ`.
The algebraic closure property puts $`k` in $`M_0` and handles $`1-x` for roots of
unity. Hence $`M_0` is a subfield. It is proper by surjectivity and the existence of nonconstant
functions on $`L`. Since $`\trdeg(K/k)=1`, the algebraic closure property gives $`M_0=k`.
Denominator clearing now gives the asserted isomorphism on the constant subspaces.

For each $`P` the same tame pair with $`E=k` has nonzero order component by surjectivity.
{cref "thm:places"}[] (b) gives a proper valuation ring over $`k` whose unit group is the
kernel of this component. The classification in {cref "ss:curvesff"}[] makes every proper
valuation ring of $`K` containing $`k` the ring of a place $`Q`. A uniformizer at $`Q` therefore
gives the nonzero multiplier $`r_P`. The same construction for $`\psi^{-1}` gives
the inverse on places, because proportional nonzero orders have equal unit groups, which
determine the place here. Both orders extend linearly to $`V(K)`.
For a principal unit $`1-z` at $`Q` with $`\ord_Qz=1`, the displayed identity gives
$`u_P\psi[1-z]=0`, since $`\ord_{P,\QQ}\psi[z]=r_P\ne0` and $`\ord_Q(1-z)=0`.
{cref "lem:oneunits"}[] gives this for every principal unit. The inverse gives equality
of the kernels in degree one: the kernel of $`u_Q` consists of rational multiples of classes
of principal units, by clearing a denominator and then killing the torsion in the quotient.
On the kernel of the order, $`u_P` is the rational residue class, by exactness of tensoring
with $`\QQ`. Apply this to $`f/e` at $`Q`, and use the order formula to see that $`g` is a unit.
This proves the residue formula.
:::

Lean uses {name}`Kronecker.functionFieldCurveData_allPlaces` for the classification and
constructs the rational tame pairing directly as {name}`Kronecker.CurveData.ratTameForm`.
It compares residue classes by clearing powers of unit representatives, giving equality
of residues for a common positive power.

Every nonconstant $`f` has a fibre over each $`e\in k`: apply (C1) to $`f-e`.
These fibres are disjoint since constants inject into every residue field. All residue fields
are finite over their constants. Fix an embedding of $`l` into $`D=\overline{\QQ}`, and use it to
identify $`l` with its image. Write $`\alpha` also for its composite with
$`V(l)\hookrightarrow V(D)` when the values are taken in $`D`.

:::lem "10.3" (title := "An equation modulo roots of unity") (tag := "lem:phaseequation")
There is a nonzero $`F\in l[U,V]` such that $`F(a,V)` is nonzero for every $`a\in D`. For every
$`x,y\in k^\times` with $`x+y=1` there are $`a,b\in D^\times` with
$`[a]=\alpha[x]`, $`[b]=\alpha[y]`, and $`F(a,b)=0`.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.phaseRelation_of_horizontal}

:::proof
Fix $`f\notin k`, and take $`[g]=N\psi[f]`, $`[h]=N\psi[1-f]` for a common $`N>0`.
The function $`g` is nonconstant by {cref "prop:ratlocal"}[]. Take a nonzero relation
$`J(g,h)=0` over $`l`, which exists by transcendence degree one. Divide out the gcd of the
coefficients of $`J` as a polynomial in $`V` over $`l[U]`. This is legitimate since $`g` is
transcendental over $`l`. The resulting coefficients generate the unit ideal, even after
extension of scalars. Put $`F(U,V)=J(U^N,V^N)` with this primitive $`J`.
The substitution is injective on monomials and preserves nonvanishing on vertical lines.
Choose a point over $`f=x` and its corresponding $`P`. Embed $`\kappa(P)` in $`D` over $`l`.
The residue classes of $`g,h` are $`N\alpha[x],N\alpha[y]` by {cref "prop:ratlocal"}[].
Taking $`N`-th roots $`a,b` of the residues in $`D` proves the claim.
:::

Choose a representative $`a(x)\in D^\times` of $`\alpha[x]` for each unit of $`k`; such
representatives exist since $`D` has all roots. The choice is multiplicative modulo $`\mu(D)`.
The lemma gives $`F(\xi a(x),\eta a(1-x))=0` with possibly different roots of unity for each
pair. In particular this gives a uniform polynomial without assuming a bound on their orders.

# The ultrapower and two independent elements

Choose a nonprincipal ultrafilter $`\mathcal U` on $`\mathbb N`. A set is called large if it
belongs to $`\mathcal U`. Put $`S=k^{\mathbb N}/\mathcal U` and $`\Omega=D^{\mathbb N}/\mathcal U`;
these are fields of germs of sequences, with equality on large sets. Embed $`k,D` diagonally.
Let $`M\subset\Omega^\times` consist of germs represented by sequences of roots of unity.
It is a subgroup, saturated in $`\Omega^\times` since $`u^a\in M`, $`a>0`, forces each relevant
coordinate of $`u` to have finite order. Also $`M\cap D^\times=\mu(D)`. Put $`F_0=D(M)` and let
$`H` be its relative algebraic closure in $`\Omega`. Transitivity of algebraicity makes $`H`
relatively algebraically closed in $`\Omega`.

:::lem "10.4" (title := "Two independent elements") (tag := "lem:phasescales")
For every positive integer $`b`, the germs $`(2^{bn})` and $`(2^{bn^2})` are algebraically
independent over $`H`.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.independent_scales}

:::proof
The field $`F_0` is the fraction field of the ring of finite sums of $`d\epsilon` with
$`d\in D`, $`\epsilon\in M`. In an alleged nonzero polynomial relation over $`F_0`, clear
denominators and multiply by a positive integer so that the finitely many $`d` are algebraic
integers. Coordinatewise, on a large set, the relation reads

$$`\sum_{i,j} B_{ij}(n)2^{b(in+jn^2)}=0.`

The $`B_{ij}(n)` are integral and bounded in modulus by one constant under every complex
embedding: the conjugate moduli of the fixed $`d` are bounded and every root of unity has
modulus one. Take the lexicographically greatest $`(j,i)` with nonzero coefficient germ.
On a large set it is nonzero and higher terms vanish. For each such coordinate choose an
embedding of a number field containing the coefficients in which the leading coefficient has
modulus at least $`1`. An embedding exists since its nonzero integer norm has modulus at least
$`1`, and an embedding of the field it generates extends to the field of coefficients.
Divide by the leading power of $`2`. For each lower term the exponent gap tends to infinity,
so for all sufficiently large indices the sum of their moduli is less than $`1`.
This contradicts the relation on a large set. Independence persists over $`H`: the first
germ remains transcendental over the algebraic extension $`H/F_0`, and $`H(t_1)/F_0(t_1)`
is algebraic for the first germ $`t_1`, so the second remains transcendental over $`H(t_1)`.
:::

:::lem "10.5" (title := "Theorem A on the ultrapower") (tag := "lem:phaseA")
For $`x\in S^\times` write $`A_x` for the germ of the representatives $`a(x_n)`, filling
nonunit coordinates with $`1`. There are a field embedding $`\theta\colon S\to\Omega` and
integers $`p\ne0`, $`q>0` such that

$$`C_x=A_x^q/\theta(x)^p\in H^\times\qquad(x\in S^\times).`

The set $`E=\{0\}\cup\{x\in S^\times:A_x\in H^\times\}` is a proper subfield containing
$`k`, and $`\theta^{-1}(H)=E`. The assignment $`x\mapsto C_xM` is multiplicative.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.phaseTheoremA}

:::proof
The assignment $`x\mapsto[A_x]` to $`V_{\Omega|H}` is well defined and multiplicative in
additive notation, since the multiplicative defect belongs to $`M`. The quotient by
$`H^\times` is torsion-free by relative algebraic closure, giving kernel $`E^\times`.
For $`x+y=1` in $`S^\times`, choose the two roots of unity at each coordinate on the large set
of unit sum-one pairs. {cref "lem:phaseequation"}[] gives $`F(\xi A_x,\eta A_y)=0` with
$`\xi,\eta\in M`. If $`x\in E`, then $`F(\xi A_x,V)` is a nonzero polynomial over $`H` by the
unit-ideal property from that lemma. Thus $`A_y` is algebraic over $`H` and belongs to $`H`.
The nonzero elements of $`E` form a group containing diagonal $`k^\times`.
Closure under $`1-x`, including the two endpoints, gives closure under subtraction via
$`a-b=a(1-b/a)` for $`a\ne0`.

Condition (A1) holds by the kernel description and (A2) holds by the nonzero polynomial
relation, after the invertible scalings of its variables over $`H`. For (A3), choose
$`u\in k^\times` and $`b>0` with $`\alpha[u]=b[2]` by clearing a denominator of $`\alpha^{-1}[2]`.
The germs $`(u^n)` and $`(u^{n^2})` have representatives given by the two germs of
{cref "lem:phasescales"}[] up to factors in $`M`. Hence their classes are independent over
$`H`, and $`E` is proper. The target has characteristic zero and is perfect. {cref "thm:A"}[]
gives $`\theta` and the scale $`p/q`. Clear $`q` and use the torsion-free quotient to obtain the
formula for $`C_x`. Raising the multiplicative defect of $`A_x` to $`q` keeps it in $`M`.
:::

# Descent and the scale on constants

Two polynomial facts will be used for descent. For a nonzero polynomial $`F(U,V)` over a
characteristic-zero field $`l` and $`q>0`, there is a nonzero $`G\in l[U,V]` vanishing on the
coordinatewise $`q`-th powers of the zeros of $`F` in any extension. Indeed, over the splitting
field of $`X^q-1`, the product of $`F(\xi U,\eta V)` over all $`q`-th roots of unity $`\xi,\eta`
is invariant under scaling either variable by a $`q`-th root. Its coefficients lie in $`l` by
Galois invariance, and all exponents are divisible by $`q`. It is therefore $`G(U^q,V^q)`,
and the factor $`F(U,V)` proves the assertion after extending scalars if needed.

For fixed nonzero $`G` and $`p\in\ZZ\sm\{0\}`, an identity $`G(A t^p,B(1-t)^p)=0` with $`t`
transcendental over a field containing $`l,A,B`, and $`A,B\ne0`, allows only finitely many
values of $`A` in that field. For $`p<0`, reverse both variables, clearing monomial denominators
and replacing $`A,B` by their inverses. With a positive exponent, divide out the maximal power
of $`V` and set $`t=1`. The resulting nonzero polynomial $`G_0(U,0)` vanishes at $`A`.
Setting $`t=0` after dividing out the maximal power of $`U` likewise bounds $`B`.

We also use Kaplansky's theorem in characteristic zero: if a subfield $`l_0` of a field $`L_0`
contains a positive power of every nonzero element, then $`L_0=l_0`. Here is a conjugate
argument. For $`z\in L_0` and any $`l_0`-conjugate $`z'` of $`z`, each ratio
$`(z'+j)/(z+j)` for integers $`j` with $`z+j\ne0` is a root of unity, by the power condition
on $`z+j`. A finitely generated field of characteristic zero has finitely many roots of unity:
over a rational function field on a transcendence basis it has some finite degree $`d`,
and adjoining a root of unity of order $`n` to the rational function field has degree
$`\phi(n)`, since irreducible polynomials over $`\QQ` stay irreducible over that field.
Thus $`\phi(n)\le d`, and $`n\le 2\phi(n)^2` by the prime-power formula.
Apply this to $`\QQ(z,z')`. A ratio repeats for two distinct integers and cross multiplication
gives $`z'=z`. Every $`z` is algebraic by the power condition, and separability now gives
$`z\in l_0`.

The power elimination and conjugate arguments above are characteristic-zero alternatives.
Lean proves power elimination using integrality over $`l[U^q,V^q]`
({name}`Kronecker.PolynomialPair.exists_relation_pow`). To rule out a conjugate $`z'\ne z`,
Lean shows that the ratios at shifts $`0` and $`1` generate a number field containing $`z` and $`z'`
({name}`Kaplansky.false_of_charZero`).

:::prop "10.6" (title := "Descent on constants") (tag := "prop:phaseconstants")
There are a field isomorphism $`\sigma\colon k\to l` and $`s\in\QQ^\times` such that
$`\alpha[x]=s[\sigma(x)]` for all $`x\in k^\times`.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.phaseConstants}

:::proof
Take $`G` for $`F,q` as above, and choose $`x\notin E`, $`y=1-x`, $`t=\theta(x)`. Then

$$`G(\xi^q C_x t^p,\eta^q C_y(1-t)^p)=0 .`

The scalings are in $`H^\times`, and $`t` is transcendental over $`H` since $`\theta(x)\notin H`.
The finite set of possible first scalings bounds the values of $`C_x M` for $`x\notin E`.
For fixed such $`x` and diagonal $`c\in k^\times`, the elements $`c^j x` remain outside $`E`.
Two of the values $`C_{c^j x}M=(C_cM)^j C_xM` coincide. Saturation gives $`C_c\in M`.
The rational minimal polynomial of $`c` splits over diagonal $`D`, so $`\theta(c)` is diagonal.
Thus $`\theta` restricts to an embedding $`\sigma\colon k\to D`. Intersecting $`M` with the
diagonal gives $`q\alpha[c]=p[\sigma(c)]` in $`V(D)`. Set $`s=p/q`.

For $`z=\sigma(c)`, the class of $`z+j` for $`z+j\ne0` comes from $`V(l)` by the same identity
for $`c+j`. After clearing a denominator and killing the resulting torsion ratio, some positive
power of $`z+j` belongs to $`l`. For an $`l`-conjugate $`z'` the preceding conjugate argument
then shows $`z'=z`. Thus $`z\in l`, and injectivity of $`V(l)\to V(D)` gives the asserted
identity in $`V(l)`. Surjectivity of $`\alpha` implies that some positive power of every unit
of $`l` lies in $`\sigma(k)`, again by clearing denominators and killing the torsion ratio.
Kaplansky's theorem yields $`\sigma(k)=l`.
:::

:::lem "10.7" (title := "The polynomial-pair lemma") (tag := "lem:polynomialpair")
Let $`\beta\colon k^\times\to l^\times` be a homomorphism of multiplicative groups of
characteristic-zero fields with finite kernel. Suppose that a nonzero polynomial over $`l`
vanishes on $`(\beta(x),\beta(y))` whenever $`x,y` are units and $`x+y=1`. Then there are a field
embedding $`\sigma\colon k\to l`, integers $`p\ne0`, $`q>0`, and a finite-image character
$`\chi\colon k^\times\to l^\times` such that $`\beta(x)^q=\chi(x)\sigma(x)^p`.
If the cokernel of $`\beta` has bounded exponent, one can take $`\sigma` surjective.
:::

The embedding and surjective forms are
{name}`Kronecker.exists_ringHom_pow_eq_of_polynomial_relation` and
{name}`Kronecker.exists_surjective_ringHom_pow_eq_of_polynomial_relation`.
The public statements record pointwise torsion. A private lemma proves finite image,
which the surjective construction retains.

:::proof
Take an ultrafilter on $`k^\times\times k^\times` containing the nonvanishing loci of all
nonzero polynomials over $`l` on the pair of $`\beta`-images. These loci have the finite
intersection property: their finite products are nonzero and cannot vanish on the grid
of an infinite subset of $`l` with itself. The image of $`\beta` is infinite by finite kernel.
The coordinatewise map $`\beta` gives a multiplicative map of units of the ultrapowers.
In an ultrapower the diagonal field is relatively algebraically closed: a root of a
polynomial with diagonal coefficients is represented on a large set by a sequence in the
finite set of roots in the original field, hence by a constant. The preimage of the diagonal
units is exactly the diagonal units, since each fibre of $`\beta` is finite.
In the rational quotient by diagonal $`l^\times`, this is still the kernel by relative
algebraic closure. The polynomial identity holds on germs and gives dependence of the
complementary classes. The two coordinate units give independence by choice of ultrafilter.
{cref "thm:A"}[] gives a field embedding $`\theta` of the ultrapowers taking diagonal $`k`
into diagonal $`l`, and a nonzero scale $`p/q`. The correction $`C_x=\beta(x)^q/\theta(x)^p`
for a unit germ is therefore diagonal and multiplicative. It has finite range on the
units outside diagonal $`k`, by the two polynomial facts above. Indeed the powered relation
has scalings $`C_x,C_{1-x}` and parameter $`\theta(x)`, transcendental over diagonal $`l`.
Multiplication by a fixed nonconstant unit puts the range on diagonal $`k^\times` into a
translate of this finite set. Restricting $`\theta` and $`C` to the diagonal gives $`\sigma` and
$`\chi`. If the cokernel has bounded exponent $`n`, every $`y^n` is a $`\beta`-value, and raising
$`y^{nq}=\chi(x)\sigma(x)^p` to the order of the finite image of $`\chi` puts a positive power
of $`y` in $`\sigma(k)`. Kaplansky's theorem gives surjectivity.
:::

Lean uses a common exponent $`N>0` such that every $`y^N` lies in $`\sigma(k)`.
It recovers $`Ny` as a coefficient by interpolating $`(X+y)^N` at integers and divides by
$`N` to obtain surjectivity.

# Evaluation and recovery from two powers

:::lem "10.8" (title := "Evaluation along distinct places") (tag := "lem:ratgerms")
Let $`P_n` be pairwise distinct places of $`L/l` and fix residue embeddings
$`j_n\colon\kappa(P_n)\to D` over $`l`. Sending a function $`z` to the germ of $`j_n(z(P_n))`,
with value zero assigned at poles, defines an embedding $`J\colon L\to\Omega` over diagonal $`l`.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.specialize_injective_places}

:::proof
Every function is regular off a finite set. On the cofinite set where both inputs are
regular the residue maps preserve their sum and product. The resulting map of germs
preserves $`1`, so is injective, and every residue embedding agrees on $`l`.
:::

:::lem "10.9" (title := "Recovery from two powers") (tag := "lem:twopowers")
Let $`t` be transcendental over a characteristic-zero field $`l` in an extension, let $`u,v`
be roots of unity in the extension, and let $`m>0` be an integer. Then
$`l(u t^m,v(1-t)^m)=l(u,v,t)`.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.mem_adjoin_power_pair}

:::proof
The right-hand field is finite separable over the left-hand field: adjoin $`u,v`, which are
algebraic, then $`t`, whose $`m`-th power is known. In any embedding over the left-hand field
into an algebraic closure, the images satisfy $`u't'^m=u t^m` and
$`v'(1-t')^m=v(1-t)^m`. Thus $`t'=a t` and $`1-t'=b(1-t)` with $`a,b` algebraic over $`l`,
since their $`m`-th powers are ratios of roots of unity. Then $`(a-b)t=1-b` and
transcendence gives $`a=b=1`. It follows that $`u'=u,v'=v,t'=t`. The extension has only one
embedding and hence has degree one.
:::

If the scale $`s` on constants is negative, compose the original graded map with
$`(-1)^{\deg}` on the target and apply {cref "prop:ratlocal"}[] to the oriented map.
The scale on constants is now positive, and we use $`s>0` for that scale until the end.
The scale on constants comes from {cref "thm:A"}[]. The next step uses it to recover lifts
everywhere, while the order factors $`r_P` may still depend on the place.

:::prop "10.10" (title := "Lifting a function and its complement") (tag := "prop:pairlift")
For every $`f\notin k` there is $`T_f\notin l` such that
$`\psi[f]=s[T_f]` and $`\psi[1-f]=s[1-T_f]`.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.exists_pairLift}

:::proof
Take $`N>0` clearing both function classes and the denominator of $`s`. Write
$`[g]=N\psi[f]`, $`[h]=N\psi[1-f]`, and $`m=Ns\in\ZZ_{>0}`. For $`n\ge1` choose a point over
$`f=2^n` and the corresponding $`P_n`. They are distinct. Choose residue embeddings and use
{cref "lem:ratgerms"}[]. With $`t=(2^n)`, {cref "prop:ratlocal"}[] gives

$$`J(g)=u t^m,\qquad J(h)=v(1-t)^m,\qquad u,v\in M,`

because $`\sigma` fixes the rationals and the two ratios at each coordinate have zero
rational class. Omission of the index $`0` has no effect on germs.

Take a relation $`R(g,h)=0` over $`l` and divide out all common monomial factors to ensure
$`R(U,0)` and $`R(0,V)` are nonzero. {cref "lem:phasescales"}[] makes $`t` transcendental
over $`H`. Thus $`R(u Z^m,v(1-Z)^m)=0` as a polynomial in $`Z` over $`H`. The evaluations at
$`Z=1,0` give $`R(u,0)=R(0,v)=0`. These nonzero univariate polynomials split over diagonal
$`D`, so both scalings are diagonal. Their membership in $`M` now makes them roots of unity
in $`D`. By {cref "lem:twopowers"}[], $`u,v,t` all belong to $`J(l(g,h))`. Their preimages
$`u_0,v_0,T_f` give $`g=u_0 T_f^m`, $`h=v_0(1-T_f)^m`. The first two preimages are roots
of unity and $`T_f` is transcendental over $`l`. Taking classes and dividing by $`N` proves
the proposition.
:::

:::lem "10.11" (title := "Uniqueness and translations") (tag := "lem:rattranslate")
The two class identities of {cref "prop:pairlift"}[] specify $`T_f` uniquely.
Setting $`T_c=\sigma(c)` for $`c\in k`, one has $`T_{f+c}=T_f+\sigma(c)` for all $`f\in K,c\in k`.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.translate_pairLift}

:::proof
For $`f\notin k`, use the same $`J` as in the proof of {cref "prop:pairlift"}[] for both
lifts. Write $`d=\sigma(c)` in the diagonal. The transported evaluations of $`f,f+c` are
represented by $`z=t,t+d` respectively. Both are transcendental over $`H`.
For any lift $`T` for either function, clear the denominator of $`s` to get $`Ns=m>0`.
The residue assertion of {cref "prop:ratlocal"}[] applied to $`T^m,(1-T)^m` gives

$$`J(T)^m=u z^m,\qquad (1-J(T))^m=v(1-z)^m,\qquad u,v\in M.`

Finitely many evaluations at $`0` or $`1` can be omitted. The ratios $`a=J(T)/z` and
$`b=(1-J(T))/(1-z)` are algebraic over $`H` since their $`m`-th powers lie there.
The equation $`(a-b)z=1-b` forces $`a=b=1`. Thus $`J(T_f)=t` and $`J(T_{f+c})=t+d` for any
choice of lift. Injectivity proves both claims for nonconstants, and $`\sigma` is additive.
:::

# Gluing and uniqueness

:::prop "10.12" (title := "Gluing the lifts") (tag := "prop:ratglue")
The assignment $`T\colon K\to L`, $`f\mapsto T_f`, is a field isomorphism.
:::

{docstring MilnorAlgDep.Kronecker.RationalCurve.glue}

:::proof
Write $`A=T(a)` and $`B=T(b)`. For nonzero $`a,b`, comparison of classes gives
$`T(ab)=w A B` for $`w\in\mu(l)`, since the ratio has zero rational class and $`l` is the full
constant field. We also have

$$`T(a+b)=u A+v B\qquad(u,v\in\mu(l)).`

For $`a,b,a+b` nonzero apply the multiplicative formula to $`a(1+b/a)`, then use exact
translation by $`1` and the multiplicative formula for $`b=a(b/a)`. If $`a+b=0` with $`a\ne0`,
then $`B=-w A` by the formula for $`(-1)a`. For a zero argument take $`u=v=1`.

If $`1,A,B` are linearly independent over $`l`, compare the displayed identity at $`(a,b)` and
$`(a+1,b)`. Exact translation gives $`u A+v B+1=u'(A+1)+v'B`, so $`u=u'=1`.
Comparison at $`(a,b+1)` gives $`v=1`. For arbitrary nonconstant $`a,b`, choose $`z` so
that $`Z=T(z)` lies outside the span of $`1,A,B,T(a+b)`. Such a $`Z` exists because the
$`T(x^j)` for a fixed nonconstant $`x` and $`j\ge1` are nonzero constant multiples of the
powers of the transcendental $`T(x)` and are linearly independent over $`l`.
Apply the independent case to $`(b,z)` and $`(a,b+z)`, giving $`T(a+(b+z))=A+B+Z`.
For $`(a+b,z)` use the independent case if $`a+b` is nonconstant and {cref "lem:rattranslate"}[]
otherwise. Cancelling $`Z` gives $`T(a+b)=A+B`. Constant summands are covered by that lemma.

For $`a\ne0` and $`b` nonconstant, let $`w_0,w_1` be the multiplicative factors for $`ab,a(b+1)`.
Additivity gives $`w_1(B+1)=w_0B+1`, and transcendence of $`B` forces $`w_0=w_1=1`.
Commutativity, multiplication of constants by $`\sigma`, and $`T(0)=0` handle the remaining
pairs. Thus $`T` is a field embedding. The equality $`\psi=s T_*` on rational classes and
surjectivity of $`\psi` imply that every nonzero $`y\in L` has a positive power in $`T(K)`,
by clearing a denominator and then killing the torsion ratio. Kaplansky's theorem gives
$`T(K)=L`.
:::

## Proof of Theorem 10.1

:::proof
Undo the sign change and take $`\tau=T` and $`r` the original signed constant scale.
The graded maps agree in degree one, hence on the algebra it generates. Conversely a field
isomorphism and any nonzero rational degree scale induce an isomorphism by functoriality,
with inverse scale $`1/r`.

If two pairs give the same map, evaluation at $`[2]` gives $`r=r'` since $`[2]\ne0`.
Then $`b=\tau'\circ\tau^{-1}` fixes every rational class in $`L`. For nonconstant $`x` write
$`b(x)=u x`, $`b(x+1)=v(x+1)` with $`u,v\in\mu(l)`. Additivity gives $`(u-v)x=v-1`, hence
$`u=v=1`. Every nonzero constant is a ratio $`(cx)/x` of nonconstants and is also fixed.
The resulting map also identifies all local order factors of the original $`\psi` with $`r`,
since normalized orders are preserved by field isomorphisms. This proves uniqueness on the
fields themselves.
:::

:::rmk "10.13" (title := "Rational function fields") (tag := "rem:rationalratfunc")
For $`K=k(t), L=l(t)` a graded rational Milnor isomorphism has the same form assuming only
that $`k/\QQ` is algebraic and $`l` has characteristic zero.
The proof for $`k(t),l(t)` in `Kronecker/Rational/Theorem.lean` uses the rational local
correspondence and the linear fibres of a rational coordinate to recover the scale and the
field isomorphism.
In the general proof, target algebraicity gives the residue embeddings over $`l` into $`D`.
Source algebraicity enters the recognition of $`k` and the descent of $`\theta` on the
diagonal constants.
:::

The separate theorem is {name}`MilnorKQ.exists_eq_degScale_comp_map_ratFunc`.

The Lean declarations for {cref "thm:rationalcurves"}[] and {cref "lem:polynomialpair"}[] are
in `MilnorAlgDep/Kronecker/Rational` and
`MilnorAlgDep/Kronecker/PolynomialPair.lean`, respectively. The companion text
links the declarations for each step. The proof map for the curve theorem is in
[the notes](https://github.com/adamtopaz/MilnorAlgDep-lean/blob/main/notes/rational-curves.md).
