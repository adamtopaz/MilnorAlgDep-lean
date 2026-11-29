import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep
open MilnorAlgDep.Kronecker.RationalGeneral

set_option pp.rawOnError true

#doc (Manual) "Rational reconstruction without finite generation" =>
%%%
tag := "sec:rationalgeneral"
shortTitle := "Rational reconstruction"
%%%

:::thm "12.1" (title := "Absolute transcendence degree one") (tag := "thm:rationalone")
Let $`K,L` be characteristic-zero fields, both of transcendence degree one over $`\QQ`.
For every graded $`\QQ`-algebra isomorphism $`\Phi\colon\Kr_*(K)\to\Kr_*(L)` there is a unique
pair $`(\tau,r)`, consisting of a field isomorphism $`\tau\colon K\to L` and $`r\in\QQ^\times`,
such that $`\Phi=r^{\deg}\circ\tau_*`. Every such pair induces a graded isomorphism.
:::

{docstring MilnorAlgDep.MilnorKQ.existsUnique_eq_degScale_comp_map_trdegOne}

Write $`k,l` for the relative algebraic closures of $`\QQ` in $`K,L`, respectively. Then
$`K/k(f)` is algebraic for every $`f\in K\sm k`, and likewise on $`L`. Use the notation
$`V(F)=F^\times\otimes_\ZZ\QQ` and let $`\psi\colon V(K)\to V(L)` be the degree-one
equivalence. We view $`V(k)` as a subspace of $`V(K)` by exactness of rationalization.
Every class is $`[a]/N` for $`N>0`, and equality $`[a]=[b]` means $`a/b` is a root of unity.
In particular $`[a]\in V(k)` implies $`a\in k`: a positive power of $`a` is in $`k` by
denominator clearing and removal of the torsion ratio.

The final proof comparison in `notes/rational-general.md` describes the Lean
alternatives. For {cref "lem:rationalvalue"}[] Lean compares values in an algebraic
extension and rules out a transcendental residue by properness. For
{cref "prop:rationalfibre"}[] it tests two quotients to put $`[2]` in the constants
and then treats rational numbers by induction.

# Points and rational tame symbols

:::lem "12.2" (title := "Points and value lines") (tag := "lem:rationalvalue")
A point of $`K/k` is a proper valuation ring $`O_Q` of $`K` containing $`k`. Its additive ordered
value group $`\Gamma_Q=K^\times/O_Q^\times` embeds in $`\QQ`, and its residue field
$`\kappa_Q` is algebraic over $`k`. The rationalization $`G_Q=\Gamma_Q\otimes_\ZZ\QQ` is a line
with positive coordinates, namely isomorphisms to $`\QQ` preserving order. Every $`f\notin k`
has a point over each $`e\in k`, meaning that $`f-e` lies in the maximal ideal.
The joint kernel of all the value forms on $`V(K)` is $`V(k)`.
:::

See {name}`Point`,
{name}`value_commensurable`,
{name}`coordinate_nonempty`,
{name}`residue_algebraic`,
{name}`exists_over` and
{name}`constants_iff`.

:::proof
Nonzero constants are units, so reduction embeds $`k` in $`\kappa_Q`. Choose $`t` of positive
value $`d`, by inverting an element outside $`O_Q`. Then $`t` is transcendental over $`k`.
The lowest nonzero term of a polynomial in $`t` has strictly least value. Factoring
the lowest powers in a rational function gives value in $`\ZZ d` and gives residue in $`k`
for its units. In a polynomial equation for $`x\in K^\times` over $`k(t)` two terms must
have least value. Comparing them gives $`n v_Q(x)=m d` with $`n>0` and $`m\in\ZZ`.
Sending $`v_Q(x)` to $`m/n` defines the desired ordered embedding: common denominators
give well-definedness and additivity, and the sign is preserved since $`d>0`.
Any other positive coordinate differs by a positive scalar. This normalization uses a
chosen positive value, which need not be least.

For a unit $`x`, divide an equation over $`k(t)` by a coefficient of least value. Its reduction
now has coefficients in $`k` and at least one coefficient $`1`, so the residue of $`x` is
algebraic. Every nonzero residue lifts to a unit. To find a point over $`f=e`, extend
the valuation ring $`k[f]_{(f-e)}` of $`k(f)` to $`K` by the valuation extension theorem,
applied to the parameter $`f-e` as in the paragraph following {cref "lem:tame"}[].
The maximal ideal contracts to $`(f-e)`, so the extension
is proper. Distinct $`e` give disjoint fibres since constants inject into the residue field.
For the joint kernel, clear a denominator and use a zero of the representative if it
is nonconstant.
:::

:::prop "12.3" (title := "The local correspondence and fibre rule") (tag := "prop:rationalfibre")
The equivalence $`\psi` restricts to $`\alpha\colon V(k)\xrightarrow{\sim}V(l)` and matches
target points $`P` bijectively to source points $`Q=\pi P`. In positive coordinates the value
forms satisfy $`v_P\psi=r_Pv_Q` with $`r_P\in\QQ^\times`. It transports the rationalized
unit and principal-unit subspaces and hence induces a linear equivalence
$`V(\kappa_Q)\simeq V(\kappa_P)`.
If $`Q` is over $`f=e\in k^\times` and $`[g]=N\psi[f]` with $`N` a positive integer,
then $`g` is a unit at $`P`
and $`[\bar g]=N\alpha[e]` in $`V(\kappa_P)`, with constants included via reduction.
:::

See {name}`residue_exact`,
{name}`tame_symbol`,
{name}`prime_constants`,
{name}`point_under`,
{name}`horizontal_of_graded`
and
{name}`fibre_rule`.

:::proof
Write $`U_P^1=1+\mathfrak m_P`, $`W_P=(L^\times/U_P^1)\otimes_\ZZ\QQ`, and $`q_P\colon V(L)\to W_P`.
There is an exact sequence
$`0\to V(\kappa_P)\to W_P\to G_P\to0`, by reduction on valuation units and exactness
of rationalization. In particular $`q_P` is injective on $`V(l)`. Choose a positive coordinate
on $`G_P`. Contract the value factor of the tame symbol of {cref "lem:tame"}[] with this
coordinate and negate the result. Identifying $`V(\kappa_P)` with its image in $`W_P` gives
the alternating form
$$`B_P(a,b)=v_P(b)q_P(a)-v_P(a)q_P(b)\ \in V(\kappa_P).`
It has zero value and annihilates Steinberg pairs. If $`x` or $`1-x` has positive value,
the other is a principal unit. If $`x` has negative value, $`(1-x)/(-x)=1-1/x` is a
principal unit and $`[-1]=0`. In the remaining case both values are zero.
Thus the formula factors through degree two. Before choosing a coordinate, this oriented
symbol is the negative of the symbol of {cref "lem:tame"}[] with its tensor factors
interchanged. It takes values in $`V(\kappa_P)\otimes_\QQ G_P`: tensor the displayed
formula with the vector of coordinate $`1`. A positive change of coordinate cancels between
the factors.

The oriented form vanishes on $`\psi[x],\psi[1-x]` for $`x\ne0,1`. Consequently the
transported forms $`m_P(x)=v_P\psi[x]` and $`u_P(x)=q_P\psi[x]` obey the same identity as
in {cref "prop:ratlocal"}[], namely
$$`m_P(1-x)u_P(x)=m_P(x)u_P(1-x).` Surjectivity
and denominator clearing give $`m_P\ne0`. To apply {cref "thm:places"}[], first set
$`M=\{0\}\cup\{x\in K^\times:\psi[x]\in V(l)\}`. Its nonzero elements form a group containing
all roots of unity, whose rational classes are zero.
For a nontorsion $`x` in it, $`u_P(x)\ne0` at every $`P`, so the determinant and the joint
value kernel put $`1-x` in $`M`. There is a nontorsion $`z\in M^\times`, obtained by
representing a positive integral multiple of $`\psi^{-1}[2]`. For a root of unity
$`\zeta\ne1` the elements $`(1-\zeta z^j)/(1-z^j)`, $`j\ge1`, lie in $`M^\times` and are
distinct by cross multiplication. The finitely generated characteristic-zero field
$`\QQ(z,\zeta)` has only finitely many roots of unity by the cyclotomic degree bound
used in {cref "sec:rationalcurves"}[]. Thus one of these elements is nontorsion.
Taking its complement and dividing by $`z^j/(1-z^j)` puts $`\zeta-1` in $`M`.
Together with $`a-b=a(1-b/a)` for $`a\ne0`, this shows that $`M` is a field containing $`\QQ`.

For rational units, $`m_P=0` and $`u_P` has torsion kernel, so the two maps form a tame
pair over $`\QQ`. {cref "thm:places"}[](a) gives a proper valuation ring $`Q` of $`K`
whose units are killed by $`m_P`. The ring contains $`k` because it is integrally closed
and contains $`\QQ`. Consequently $`m_P` factors through $`\Gamma_Q` and gives a
nonzero form on the line $`G_Q`, proving the value identity.
In particular $`\psi V(k)\subset V(l)` by the joint kernel on $`L`. Apply the argument
to the inverse for equality. Distinct valuation rings have distinct unit groups:
for $`x\ne0` outside the units, $`1+x` is a unit exactly when $`x` has positive value.
Thus the two point assignments are inverse since the value identities identify the
unit kernels in both directions.

For every $`y` of positive value at $`Q`, $`m_P(y)\ne0` and $`m_P(1-y)=0` directly
give $`u_P(1-y)=0`. This transports principal units after rationalization, with
equality by using the inverse. The value forms do the same for units. The quotient
of these subspaces identifies their rationalized residues, with action $`\alpha` on
constant classes by the restriction of $`\psi`. At $`Q` the class of $`f/e` is zero modulo
principal units, so $`f` has the residue class of $`e`. The value identity gives that $`g`
is a unit at $`P`, and $`[g]=N\psi[f]` gives the residue class $`N\alpha[e]` there.
:::

# Sampling one family of fibres and gluing

:::lem "12.4" (title := "Evaluation along fibres") (tag := "lem:rationalfibresample")
Fix $`f\in K\sm k`, choose pairwise distinct $`e_n\in k` and choose $`Q_n` in the
fibre over $`f=e_n`. Let $`P_n=\pi^{-1}Q_n`, and choose embeddings
$`j_n\colon\kappa_{P_n}\to D=\overline{\QQ}` over a fixed embedding of $`l`.
For any nonprincipal ultrafilter on the positive integers, evaluation at $`P_n` followed by
$`j_n` gives an embedding $`J\colon L\to D^{\mathbb N}/\mathcal U` over diagonal $`l`,
assigning zero at points where an input is not regular.
:::

See {name}`finite_bad_fibres`,
{name}`transported_units`,
{name}`specialize_of_eventually_mem`
and
{name}`sample_exists`.

:::proof
For any $`a\in K^\times`, the coefficients of monic equations of both $`a` and $`a^{-1}`
over $`k(f)` have a common nonzero polynomial denominator $`b(f)`. If $`b(e)\ne0`,
then $`b(f)` is a unit at every point over $`f=e` and all these coefficients are regular.
Integrally closed valuation rings then contain $`a` and $`a^{-1}`. Thus only finitely
many values of $`e` are exceptional, simultaneously for every point over each good value.
For $`z\in L^\times`, clear a denominator in $`\psi^{-1}[z]` and apply the value
identity of {cref "prop:rationalfibre"}[]. It follows that $`z` is a unit at a
cofinite set of the chosen $`P_n`. As in {cref "lem:ratgerms"}[], on the cofinite set
where both inputs are regular, reduction respects their sum and product. Evaluation
also preserves $`1` and agrees with the chosen embedding on $`l`, proving the claim.
:::

Distinct points alone would not suffice. In $`\overline{\QQ(t)}` with constants
$`k=\overline{\QQ}`, for every $`d>0` take an $`s` with $`s^d=t`. In $`k(s)` the $`d` places
$`s=\zeta` for $`\zeta^d=1` all lie over $`t=1`. They extend to distinct points of the
algebraic closure because their restrictions are distinct. Thus the fibre is infinite.
Evaluating along distinct points of this fibre always sends the nonzero $`t-1` to zero.
At each such point, a $`d`-th root of $`t-1` has value $`v(t-1)/d`.
These value groups have no least positive element.

:::prop "12.5" (title := "Constant scale and lifts") (tag := "prop:rationalgenerallift")
There are $`\sigma\colon k\xrightarrow{\sim}l` and $`s\in\QQ^\times` with
$`\alpha=s\sigma_*`. After orienting $`\Phi` so that $`s>0`, every $`f\notin k` has a unique
$`T_f\in L\sm l` with $`\psi[f]=s[T_f]` and $`\psi[1-f]=s[1-T_f]`.
Setting $`T_c=\sigma(c)` on constants gives $`T_{f+c}=T_f+\sigma(c)` for all $`f\in K` and $`c\in k`
.
:::

See {name}`phase_of_horizontal`
,
{name}`pairLift_of_sample`,
{name}`translate_of_sample`,
{name}`positive_lift`.

:::proof
For {cref "lem:phaseequation"}[], use the fibres of a fixed $`f\notin k` from
{cref "lem:rationalvalue"}[], with the fibre rule of {cref "prop:rationalfibre"}[].
The algebraic relation of two representatives over $`l`, its primitive part, and
the extraction of roots in $`D` are exactly as in that lemma. The residue embeddings
exist because the residues are algebraic over $`l`. This proves the polynomial test
at every constant pair $`e,1-e` with $`e\ne0,1`. Lemmas {cref "lem:phasescales"}[]
and {cref "lem:phaseA"}[] and {cref "prop:phaseconstants"}[] use only this test
and the equivalence $`\alpha` between the rationalized groups of algebraic constant
fields. They give $`\sigma` and $`s`. This uses {cref "thm:A"}[] on the ultrapowers of
$`k` and $`D`, with the relative algebraic closure of $`D(M)` in the target ultrapower
as target constants, where $`M` is the group of germs of roots of unity.

If the constant scale is negative, compose on the target by $`(-1)^{\deg}` and apply
{cref "prop:rationalfibre"}[] to the oriented map.
In {cref "prop:pairlift"}[], sample at
$`f=2^n` and replace {cref "lem:ratgerms"}[] by {cref "lem:rationalfibresample"}[].
For representatives $`g,h` of a common multiple $`N` of the two classes and $`m=Ns>0`
integral, the fibre rule gives $`J(g)=u t^m`, $`J(h)=v(1-t)^m`, where $`t=(2^n)` and
$`u,v\in M`. Choose a nonzero relation $`R(g,h)=0` over $`l` for these representatives,
which exists since $`\trdeg_l L=1`. Remove all common monomial factors of $`R`. Evaluating
the resulting identity at $`1` and $`0`, using the transcendence of $`t` over the relative
algebraic closure of $`D(M)`, forces $`u` and $`v` to be diagonal roots of unity.
{cref "lem:twopowers"}[] then puts $`t` in $`J(l(g,h))`. Set $`T_f=J^{-1}(t)` in $`l(g,h)`.
The preimages of $`u,v` are roots of unity, so taking classes in the two identities and dividing by
$`N` gives the asserted class identities. For translation, the same sample works for
both $`f` and $`f+c`, with value germs $`t` and $`t+\sigma(c)`. The fibre rule for these
values gives the two power identities of {cref "lem:rattranslate"}[]. Its comparison of
the ratios, using transcendence of these two germs and injectivity of $`J`, proves
uniqueness and translation.
:::

:::proof
Proof of {cref "thm:rationalone"}[].

Apply the proof of {cref "prop:ratglue"}[] to $`T\colon f\mapsto T_f`.
The class identity has a nonzero scale, translation by constants is exact, and
the constant map is $`\sigma`. A nonzero constant has nonzero image under $`\sigma`,
and every nonconstant lift belongs to $`L\sm l`, so is nonzero and transcendental
over $`l`. These give the inputs to gluing. The argument including surjectivity
by Kaplansky's theorem uses no finiteness of the extensions over $`k,l`.
Undo the orientation and take
$`\tau=T` and $`r` the original signed constant scale. Degree one generates the algebra,
so $`\Phi=r^{\deg}\circ\tau_*`. The converse follows by functoriality and by inverting
the degree scale.

The uniqueness argument of {cref "thm:rationalcurves"}[] applies
in every positive transcendence degree in characteristic zero. The class of $`2` reads off
the scale.
After cancelling the common scale, the automorphism $`b=\tau'\circ\tau^{-1}` of $`L`
fixes every rational multiplicative class. For transcendental $`x`, write $`b(x)=u x` and
$`b(x+1)=v(x+1)` with roots of unity $`u,v`. Then $`(u-v)x=v-1`. Since $`u,v` are algebraic
over $`\QQ`, transcendence gives $`u=v=1`, so $`b(x)=x`. The automorphism $`b` fixes zero and
also fixes every nonzero constant $`c` by writing $`c=(cx)/x` with $`x` transcendental.
Thus $`b` is the identity and $`\tau'=\tau`.

For the original map, $`Q=\pi P` has ring $`\tau^{-1}O_P` since the unit kernels agree.
The field isomorphism thus identifies the ordered value groups and the residue fields.
The transported maps on $`\Gamma_Q\otimes_\ZZ\QQ` and on $`\kappa_Q^\times\otimes_\ZZ\QQ`
are $`r` times the corresponding maps induced by $`\tau`, as one sees on value and unit
representatives. In particular in any positive coordinates
$`r_P/r>0` at every $`P`. This is the common sign. With coordinates matched by $`\tau`,
the factors are all $`r`, even where the group has no least positive element.
See {name}`common_sign`, {name}`value_action` and {name}`residue_action`.
:::

# Positive transcendence degree

:::thm "12.6" (title := "Characteristic-zero reconstruction") (tag := "thm:rationalcharzero")
Let $`K,L` be characteristic-zero fields, neither algebraic over $`\QQ`.
Every graded $`\QQ`-algebra isomorphism $`\Kr_*(K)\to\Kr_*(L)` is
$`r^{\deg}\circ\tau_*` for a unique field isomorphism $`\tau\colon K\to L` and a unique
$`r\in\QQ^\times`.
:::

{docstring MilnorAlgDep.MilnorKQ.existsUnique_eq_degScale_comp_map_charZero}

See {name}`MilnorKQ.one_or_independent`,
{name}`MilnorKQ.no_gradedEquiv_one_high` and
{name}`MilnorKQ.exists_eq_degScale_comp_map_high`.

:::proof
A transcendence basis gives the dichotomy between degree one and the existence of an
independent pair over $`\QQ`. For two fields of degree one use
{cref "thm:rationalone"}[]. For two fields with independent pairs use
{cref "thm:D"}[], since in characteristic zero the perfect closures are the fields
themselves, and use the preceding uniqueness proof.

In the mixed case orient the graded isomorphism toward the field with an independent pair,
using the graded inverse if necessary. The one-sided Lean result
{name}`TheoremD.exists_eq_of_degOne_bijective` applies to a graded $`\QQ`-algebra
homomorphism $`\Kr_*(K)\to\Kr_*(L)` bijective in degree one. The source must have an element
transcendental over its prime field, the target must be perfect with a pair algebraically
independent over its prime field, and positive characteristic of the target must imply
positive characteristic of the source. It gives a field embedding $`\tau:K\to L` and
$`r\in\QQ^\times` such that the homomorphism is $`r^{\deg}\circ\tau_*`. In the stated
generality this uses the Lean version of {cref "thm:C"}[], which requires only the target
to be perfect. Lift the classes of an independent target pair through the degree-one surjection
and clear denominators to obtain (A3) after projection modulo the target constants.
In our characteristic-zero application both fields are perfect, so the printed
{cref "thm:C"}[] also applies. By surjectivity in degree one, denominator clearing
and removal of a root of unity put a positive power of every nonzero target element
in $`\tau(K)`. Kaplansky's characteristic-zero theorem now gives $`\tau(K)=L`.
The target independent pair would pull back to an independent pair in the
transcendence-degree-one source. This excludes both mixed orientations.
:::

:::cor "12.7" (title := "Isomorphism criteria") (tag := "cor:rationalcharzero")
Under the hypotheses of {cref "thm:rationalcharzero"}[], a graded $`\QQ`-algebra isomorphism
between the absolute rational Milnor rings exists if and only if $`K` and $`L` are isomorphic.
The same criterion holds for graded ring isomorphisms of their absolute integral Milnor rings.
:::

{docstring MilnorAlgDep.MilnorKQ.nonempty_algEquiv_iff_charZero}

{docstring MilnorAlgDep.MilnorK.nonempty_ringEquiv_iff_charZero}

:::proof
For the integral forward implication, tensor the graded isomorphism with $`\QQ` and use
the comparison with the absolute rational presentation. {cref "thm:rationalcharzero"}[]
then gives the field isomorphism for both criteria. Conversely use functoriality over
the respective coefficient rings.
:::

:::rmk "12.8" (title := "Limits of reconstruction") (tag := "rem:generalcounterexamples")
The following are written arguments, not formalized. Full details are also in
[the counterexample notes][counterexamples].

1. In $`\Kr_*(\QQ)` degree two vanishes by Tate's calculation
   (Milnor, _Introduction to Algebraic K-Theory_, [Theorem 11.6][tate]).
   Thus higher degrees vanish
   and the primes form a basis of degree one by unique factorization. Transposing two primes
   extends to a graded automorphism of the square-zero extension of $`\QQ` by $`V(\QQ)`.
   Its action on degree one cannot be a scalar, and the only field automorphism of $`\QQ` is
   the identity.

2. The fields $`\FF_p(t)` and $`\FF_{p^2}(t)` have different full constant fields.
   For either field, degree one rationally has countably infinite rank by factorization
   into monic irreducibles. There are infinitely many by the product-plus-one argument.
   Milnor's split exact sequence for $`K_2` of a rational function
   field has torsion terms from both the finite base field and the finite residue unit
   groups [Milnor, Theorem 2.3][milnor]. Thus degree two vanishes rationally and the rings
   are isomorphic square-zero extensions of $`\QQ`.

3. Put $`k=\overline{\FF}_p` and $`B=k(t)^{\mathrm{perf}}`. In its algebraic closure $`L`
   let $`K` be obtained from $`B` by adjoining all prime-to-$`p` radicals successively and
   taking the union. Both $`K,L` are perfect and countable of transcendence degree one.
   Each finite set in $`K` lies in a finite tower of degree prime to $`p` over $`B`: a single
   radical of order $`m` prime to $`p` gives a Galois group contained in $`\mu_m(k)`.
   But $`X^p-X-t` is irreducible of degree $`p` over $`B`. It has no root in $`k(t)` by the
   pole of order one at infinity, and its splitting field, generated by any root, has
   Galois group contained in the additive group of $`\FF_p`. Purely inseparable base change
   preserves this degree. Thus $`K` omits its roots and $`L` is algebraically closed.
   All $`X^m-a` split in both fields by the radical construction and perfection.
   Unique divisibility in degree two follows from
   [Bass–Tate I, Proposition 1.2][bass-tate].
   Every sum of symbols comes from a finite extension of $`\FF_p(t)`, where degree two is
   torsion by the finite tame kernel and the direct sum of finite residue unit
   groups [Bass–Tate II, Theorem 2.1(2)][bass-tate]. Hence degree two is zero in both fields.
   Both multiplicative groups are divisible with common torsion $`k^\times`, which splits
   off by injectivity of divisible abelian groups. The torsion-free quotients have countably
   infinite rational dimension, since the $`t-a` for $`a\in k` are independent modulo constants
   by their distinct zeros. Both integral rings are thus square-zero extensions of $`\ZZ`
   with the same degree-one group.

4. In $`F=\QQ(t)` the rational degree-one space and its subspace $`V(\QQ)` both have
   countably infinite dimension by factorization. A linear injection into that subspace
   extends to a graded endomorphism: every product of two values vanishes by (1)
   and functoriality, so all Steinberg relations are preserved. A field embedding,
   even with a nonzero degree scale, cannot give this map because the image of $`t` is
   transcendental and its class cannot lie in $`V(\QQ)`.

5. Extend the $`t`-adic valuation to $`F=\overline{\QQ(t)}` and take rational
   values with $`v(t)=1`. Via an embedding of the full constants in $`\mathbb C`, define
   $`\chi(x)=\exp(\pi i v(x))` as a root of unity of $`F`. It is trivial on roots of unity
   and $`\chi(t)=-1`. Thus $`x\mapsto\chi(x)x` is invertible, with inverse using $`\chi^{-1}`.
   Any degree-two symbol with a root of unity entry vanishes: for a root of order $`m`,
   write the other entry as an $`m`-th power and use bilinearity. Therefore the map
   and its inverse respect the Steinberg relations, giving a nonidentity graded integral
   automorphism. Its rationalization is the identity, so {cref "thm:rationalone"}[]
   excludes an expression as a signed field automorphism.
:::

[milnor]: https://webhomes.maths.ed.ac.uk/~v1ranick/papers/milnorktheoryforms.pdf#page=8
[bass-tate]: https://doi.org/10.1007/BFb0073733
[counterexamples]:
  https://github.com/adamtopaz/MilnorAlgDep-lean/blob/main/notes/reconstruction-counterexamples.md

[tate]: https://people.reed.edu/~ormsbyk/kgroup/resources/GaussQuadratic.pdf
