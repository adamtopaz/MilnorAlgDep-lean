import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep
open MilnorAlgDep.AlternatingPairs

set_option pp.rawOnError true

#doc (Manual) "Complements" =>
%%%
tag := "sec:complements"
%%%

# Alternating maps, valuations and derivations

Let $`K,E` be fields and $`\Omega` an $`E`-vector space. A homomorphism
$`\Delta\colon K^\times\to\Omega` is _alternating_ if $`\Delta(x),\Delta(1-x)` are linearly
dependent for every $`x\ne0,1`. For $`T=\ker\Delta`, call $`x\in K^\times` _non-rigid_
if $`x\notin T` and $`1+x\notin T\cup xT`. A valuation ring $`O` of $`K` is compatible with
$`\Delta` if $`\Delta(1+\mathfrak m_O)=0`.

:::defn "11.1" (title := "Logarithmic derivation of a valuation") (tag := "def:valder")
A logarithmic derivation of a valuation consists of a valuation ring $`O` of $`K`, a ring
map $`\tau\colon O\to E` with kernel $`\mathfrak m_O`, a homomorphism
$`\Delta\colon K^\times\to\Omega`, and an additive map $`\delta\colon O\to\Omega` with
$`\delta(x)=\tau(x)\Delta(x)`, where $`\Delta(0)=0`. It has residual rank at least two if
$`\Delta(O^\times)` contains two $`E`-linearly independent vectors.
:::

{docstring MilnorAlgDep.AlternatingPairs.ValDer +hideFields}

Since $`\Delta(xy)=\Delta(x)+\Delta(y)` for units, the formula gives the Leibniz rule
$`\delta(xy)=\tau(x)\delta(y)+\tau(y)\delta(x)`. Since $`\delta` vanishes on $`\mathfrak m_O`,
it induces a derivation on the residue field along the embedding induced by $`\tau`.
Also $`\delta(1+a)=0` for $`a\in\mathfrak m_O`, so $`O` is compatible with $`\Delta`.

:::thm "11.2" (title := "Valuation or derivation") (tag := "thm:valder")
Suppose $`2\ne0` in $`E` and $`\Delta` is alternating. Exactly one of the following holds.

* *(i)* The images of the non-rigid elements lie in some $`Ew`, $`w\in\Omega`. There is a
  compatible valuation ring $`O` for which $`\Delta(O^\times)\subset Ew`.
* *(ii)* Two non-rigid elements have linearly independent images. There is a unique logarithmic
  derivation of a valuation with homomorphism $`\Delta` and residual rank at least two.
  Its valuation ring is the least compatible valuation ring under inclusion.

Conversely, either kind of valuation datum implies alternation. In the derivation case,
the converse holds for any residual rank.
:::

The alternatives are bundled in {name}`valuation_or_derivation`.
See {name}`not_valuation_and_derivation`, {name}`isAlternating_iff_valuation_or_valDer`,
{name}`existsUnique_valDer_of_isAlternating` and {name}`ValDer.le_of_forall_principalUnitGroup`.

The valuation-or-derivation dichotomy is the new result of the valuation–derivation notes.
Sections 3–9 give the proof.
[Proof](https://github.com/adamtopaz/MilnorAlgDep-lean/blob/main/notes/valuation-derivation.md)

In the first case apply rigid elements to $`(\ker\Delta,\Delta^{-1}(Ew))`.
In the second, the multiplier of {cref "sec:main"}[],
$`\Delta(1-x)=\mu(x)\Delta(x)` when $`\Delta(x)\ne0`, gives the projective value
$`[\mu(x):\mu(x)-1]`. Transverse non-rigid elements allow one to extend it to $`K`.
The finite values form $`O`, on which the multiplier relation implies additivity of $`\delta`.
The least compatible ring and the same multiplier recover $`O` and $`\tau` from $`\Delta`.
Lean constructs the valuation ring and its map to $`E` directly from the two coordinates
of the multiplier, as described in Section 11 of the notes.

:::thm "11.3" (title := "Rigid elements, Arason–Elman–Jacob") (tag := "thm:rigidelements")
Let $`T\subset H\subset K^\times` be subgroups with $`-1\in T` and suppose that for every
$`x\in K^\times\sm H`, $`1+x\in T` or $`1+x^{-1}\in T`. There are $`t\in K^\times` with
$`t^2\in H` and a valuation ring $`O` with $`O^\times\subset H\cup tH` and
$`1+\mathfrak m_O\subset T`. If $`H` is $`2`-saturated, meaning $`x^2\in H` implies
$`x\in H`, one can take $`O^\times\subset H`.
:::

The two forms are {name}`RigidPair.exists_valuationSubring_of_sq` and
{name}`RigidPair.exists_valuationSubring`.

The `AlternatingPairs` README explains the construction.
[Proof](https://github.com/adamtopaz/MilnorAlgDep-lean/tree/main/MilnorAlgDep/AlternatingPairs)

For the $`2`-saturated case the ring is
$`O^-\cup O^+`, where $`O^-=\{x\notin H:1+x\in T\}` and $`O^+=\{x\in H:xO^-\subset O^-\}`.
The general case first adjoins a square root of an element of $`H` to make this construction
work, enlarging $`H` by at most one coset.

A pair of homomorphisms $`f,g\colon K^\times\to E` is _alternating_ if
$`f(x)g(1-x)=f(1-x)g(x)` for $`x\ne0,1`. The _Key Claim_ for $`(K,E)` says that
for every alternating map to $`E^2` killing $`-1`, the images of any two non-rigid elements
are dependent. By {cref "thm:valder"}[], when $`2\ne0` it is equivalent to the absence of
logarithmic derivations of valuations with values in $`E^2` of residual rank at least two.
When $`2\ne0` in $`E` and $`E` is algebraic over its prime field, the Key Claim holds.
Applying $`\delta` to an integer polynomial at an element $`x\in O` gives
$`f'(\tau(x))\delta(x)`, which vanishes if $`\tau(x)`
is a root of $`f`, and $`f` can be chosen with $`f'(\tau(x))\ne0`.
For $`K=E=\QQ(s,t)` the two partial logarithmic derivatives give a counterexample to the Key
Claim, with $`O=K`. See the valuation–derivation notes, Section 10.
The criterion, algebraic case and counterexample are
{name}`keyClaim_iff_forall_not_residualRankTwo`,
{name}`keyClaim_of_isAlgebraic` and {name}`not_keyClaim_fractionRing_mvPolynomial`.

:::thm "11.4" (title := "Alternating pairs, after Topaz") (tag := "thm:alternatingpairs")
Assume $`2\ne0` in $`E` and the Key Claim for $`(K,E)`.
A subspace $`D\subset\operatorname{Hom}(K^\times,E)` is pairwise alternating if and only if
there is a valuation ring $`O` such that every element of $`D` kills $`1+\mathfrak m_O` and
the restriction of $`D` to $`O^\times` has dimension at most one over $`E`. In the pair form
for $`f,g`, both vanish on $`1+\mathfrak m_O`, and there exist coefficients $`(a,b)\ne(0,0)`
such that $`af+bg` vanishes on $`O^\times`.
:::

Compare {name}`theorem_3_1`, {name}`theorem_3_1_closed` and
{name}`isAlternatingPair_iff`. The prime-field forms including characteristic two are
{name}`exists_valuationSubring_of_isAlternating_of_isPrimeField` and
{name}`IsAlternatingPair.exists_valuationSubring_of_isPrimeField`.

This version of Theorem 3.1 of {citet Bib.T}[] allows coefficient fields satisfying the stated
hypotheses and arbitrary subspaces $`D`. Topaz's statement is for weakly closed subspaces
of $`\operatorname{Hom}(K^\times,\QQ)`.
Apply the first case of {cref "thm:valder"}[] to the evaluation map
$`\Delta:x\mapsto(f(x))_{f\in D}`.
The Key Claim applies after projecting any two independent vectors to $`E^2` by a linear map
preserving their independence and alternation. For non-rigid $`x`, $`\Delta(1+x)` is a scalar
multiple of $`\Delta(x)` with scalar outside $`\{0,1\}`, by alternation at $`-x` and
$`\Delta(-1)=0`. This persists under a projection that keeps $`\Delta(x)` nonzero.
Thus the images of all non-rigid elements lie on one line.
The converse is the valuation implication in that theorem.
The map and pair forms also hold over $`\FF_2` under the explicit requirement of vanishing on
$`-1`. An alternating map into an $`\FF_2`-vector space has rigid pair $`(T,T)` for $`T` its kernel,
since two dependent nonzero vectors are equal. {cref "thm:rigidelements"}[] applies and the
image of $`O^\times` has at most two elements. See {citet Bib.T}[] and the `AlternatingPairs` notes.

:::prop "11.5" (title := "The centre, after Topaz") (tag := "prop:altcentre")
Assume the hypotheses on $`E` in {cref "thm:alternatingpairs"}[]. Let $`Z(D)` consist of
$`f\in D` which form an alternating pair with every element of $`D`. If $`Z(D)\ne D`, there is a
valuation ring $`O` such that $`D` kills $`1+\mathfrak m_O` and $`Z(D)` kills $`O^\times`.
:::

The Lean statement is {name}`proposition_3_7`.

This version of Proposition 3.7 of {citet Bib.T}[] allows the stated coefficient fields and
gives the vanishing inclusions for some valuation ring. Topaz identifies the minimal
valuation associated with the centre. The proof in the `AlternatingPairs` notes, under
“Subspace form and centre”, shows
that the annihilators of $`D` and $`Z(D)` form a rigid pair. It uses the two valuation rings
obtained by adjoining each of two non-alternating elements of $`D` to $`Z(D)`.

:::prop "11.6" (title := "Tame pairs without a constant field") (tag := "prop:tamenoConstants")
Under the same coefficient hypotheses, let $`A` be an $`E`-vector space and let
$`m\colon K^\times\to E`, $`u\colon K^\times\to A` be homomorphisms satisfying
$`m(x)u(1-x)=m(1-x)u(x)` for $`x\ne0,1`. There is a valuation ring $`O` such that both maps kill
$`1+\mathfrak m_O`, and either $`m` kills $`O^\times` or there is $`c\in A` with
$`u(x)=m(x)c` on $`O^\times`.
:::

{docstring MilnorAlgDep.AlternatingPairs.exists_valuationSubring_of_tame}

:::proof
In the span $`D` of $`m` and the $`\lambda\circ u` for $`\lambda\in A^*`, the element $`m` is
central. If $`Z(D)\ne D`, apply {cref "prop:altcentre"}[] and use separation by linear
functionals. Otherwise apply {cref "thm:alternatingpairs"}[]. If $`m` is nonzero on a unit
$`x_0`, the rank-one conclusion yields $`u(x)=m(x)u(x_0)/m(x_0)` by separation again.
:::

For a tame pair in characteristic zero as in {cref "def:tamepair"}[], the ring of
{cref "thm:places"}[] (a) is the rigid-elements construction with $`T=H=\ker m`.
{cref "cor:values"}[] gives rigidity, and $`H` is $`2`-saturated since $`m` has rational
values. The comparison is {name}`TamePair.valuationSubring_eq_preadditive`.

# Integral reconstruction and twists

In the next theorem $`K,L` each contain two elements algebraically independent over their
prime fields. Write $`K^i,L^i` for perfect closures, $`p` for the exponential characteristic
($`p=1` in characteristic zero), and $`\psi\colon K^\times\to L^\times` for the degree-one
part of a graded isomorphism $`\varphi\colon\KM_*(K)\to\KM_*(L)`.

:::thm "11.7" (title := "Integral Theorem D and its sharp form") (tag := "thm:integralD")
There are a field isomorphism $`\tau\colon K^i\to L^i` and $`r\in\QQ^\times` such that
$`\varphi` and $`r^{\deg}\circ\tau_*` agree as maps $`\KM_*(K)\to\Kr_*(L^i)` after the
canonical comparison maps. If $`L^\times/\mu(L)` is not $`\ell`-divisible for any prime
$`\ell\ne p`, there exist a field isomorphism $`\tau_0\colon K\to L`, a sign $`\varepsilon`,
and a homomorphism $`\zeta\colon K^\times\to\mu(L)` such that
$`\psi(x)=\zeta(x)\tau_0(x)^\varepsilon` for every $`x\in K^\times`.
:::

See {name}`MilnorK.integralTheoremD` and {name}`MilnorK.integralTheoremD_sharp`.

Sections 1–2 give the proof.
[Proof](https://github.com/adamtopaz/MilnorAlgDep-lean/blob/main/notes/integral.md)

The direct form follows by rationalization and
{cref "thm:D"}[]. The degree-one lattice and the nondivisibility hypothesis force
$`r=\pm p^j`. Absorbing $`p^j` into Frobenius and restricting to the original fields leaves
only the torsion error. A discrete valuation of $`L` supplies nondivisibility, by taking
the order of a uniformizer.

A _twist_ of $`K` is a homomorphism $`\psi\colon K^\times\to K^\times` preserving
Steinberg relations and such that $`\psi(x)/x\in\mu(K)` for all $`x`. Preservation means
$`\{\psi(x),\psi(1-x)\}=0` in $`\KM_2(K)` whenever $`x\ne0,1`.

:::prop "11.8" (title := "Twisted automorphisms") (tag := "prop:twistedautomorphisms")
Suppose $`2\ne0` in $`K`, $`K` contains an element transcendental over the prime field,
$`O` is a valuation ring with $`1+\mathfrak m_O\subset (K^\times)^2`, and
$`\chi\colon K^\times\to\{\pm1\}` is nontrivial and trivial on $`O^\times`. Then
$`x\mapsto\chi(x)x` induces a graded automorphism of $`\KM_*(K)`, which cannot be expressed
as $`\tau_*` or $`(-1)^{\deg}\circ\tau_*` for any field automorphism $`\tau`.
:::

The Lean statement is {name}`MilnorK.exists_twisted_ringEquiv`.

:::proof
Write $`\psi(x)=\chi(x)x`. For $`x+y=1` with $`x,y\ne0`, if $`x\in\mathfrak m_O` then
$`y\in1+\mathfrak m_O`, so $`\chi(y)=1` and $`\{\chi(x),y\}=0` because $`y` is a square.
The case $`y\in\mathfrak m_O` is symmetric. If both are units of $`O`, $`\psi` fixes them.
In the remaining case $`x^{-1}\in\mathfrak m_O`. As $`y/x=-(1-x^{-1})\in O^\times`,
$`\chi(x)=\chi(y)=\eta`, say. By $`\{a,a\}=\{a,-1\}`,

$$`\{\eta x,\eta y\}=\{\eta x,1-x^{-1}\}=0.`

The last equality uses that $`1-x^{-1}` is a square for the term with $`\eta`, and Steinberg
for the term with $`x`. Thus $`\psi` induces a graded endomorphism. It is an involution since
$`\chi` is trivial on $`\{\pm1\}`.

There is an element $`t` transcendental over the prime field with $`\chi(t)=-1`.
Indeed if an element $`a` with $`\chi(a)=-1` is algebraic and a transcendental $`b` has
$`\chi(b)=1`, use $`t=ab`. If $`\psi(x)=\tau(x)` for all $`x`, then comparison at $`t` and $`1+t`
gives $`1-t=\chi(1+t)(1+t)`, contradicting transcendence. If $`\psi(x)=\tau(x)^{-1}`, write
$`\tau(t)=a_0/t` and $`\tau(1+t)=b_0/(1+t)` with $`a_0,b_0\in\{\pm1\}`. Additivity gives
$`t^2+(1+a_0-b_0)t+a_0=0`, also impossible.
:::

See also `notes/integral.md`, Section 3.3, for the discrete-valuation construction.

:::thm "11.9" (title := "Vanishing of twists") (tag := "thm:notwist")
If $`v` is a discrete valuation of $`K` whose principal unit group contains no nontrivial root
of unity, every twist fixes its principal units. If $`K` has two such discrete valuations with
different valuation rings, every twist of $`K` is the identity. In this last situation, if
$`K,L` each contain two elements algebraically independent over the prime field, every graded
isomorphism of their integral Milnor rings is $`\tau_*` or $`(-1)^{\deg}\circ\tau_*` for a unique
field isomorphism $`\tau\colon K\to L` and a unique sign.
:::

The local and global results are {name}`MilnorK.map_eq_self_of_mem_principalUnits`
and {name}`MilnorK.eq_id_of_valuationSubring_ne`. Reconstruction uses
{name}`MilnorK.existsUnique_eq_mapEquiv_of_valuationSubring_ne`.

See `notes/integral.md`, Section 5. A tame symbol at a uniformizer first gives
vanishing on the principal units whose difference from $`1` has order one, and these generate
all principal units of the valuation. The product of the two principal unit groups is
$`K^\times`. Indeed, choose $`a` of positive order at the first valuation and negative order
at the second. For each $`x\in K^\times` and sufficiently large $`n`,
$`y=(1+a^nx)/(1+a^n)` is a principal unit at the first and $`x/y` at the second.
The nondivisibility needed in {cref "thm:integralD"}[] transfers from $`K` to $`L` by the
degree-one group isomorphism. Conjugating by the reconstructed field map and sign reduces
the remaining factor to a twist of $`K`.

# Dividing out a subgroup of constants

:::defn "11.10" (title := "Relative integral Milnor ring") (tag := "def:relativeintegral")
For $`H\le F^\times`, let $`I_H` be the ideal generated by the degree-one symbols $`\{h\}`
for $`h\in H`. Put $`\KM_*(F/H)=\KM_*(F)/I_H` and $`\Kr_*(F/H)=\QQ\otimes_\ZZ\KM_*(F/H)`.
:::

The ring is {name}`MilnorKRel`. The quotient and rationalization
are {name}`MilnorKRel.ker_toRel` and {name}`MilnorKRel.ratEquiv`.

Equivalently, use the tensor algebra of $`F^\times/H` and impose the Steinberg relations.
Its degree one is $`F^\times/H`. Its rationalization is the rational Milnor ring constructed
from $`(F^\times/H)\otimes_\ZZ\QQ`. Write $`H^{\mathrm{sat}}=\{x:x^n\in H\text{ for some }n>0\}`.
The kernel of the map $`F^\times\to (F^\times/H)\otimes_\ZZ\QQ` is $`H^{\mathrm{sat}}`, and the
quotient map identifies the two rational rings for $`H` and $`H^{\mathrm{sat}}`.
See `notes/integral.md`, Section 4.0, and `Milnor/General/Saturation.lean`.

:::thm "11.11" (title := "Integral Theorems B and D without twists") (tag := "thm:relativeintegral")

* *(a)* Let $`K,L` have characteristic zero and $`k\subset K,l\subset L` be relatively
  algebraically closed. Assume $`L` contains two elements algebraically independent over $`l`
  and $`L^\times/l^\times` is not $`\ell`-divisible for any prime $`\ell`. Every graded isomorphism
  $`\KM_*(K/k^\times)\to\KM_*(L/l^\times)` is $`\tau_*` or $`(-1)^{\deg}\circ\tau_*` for a
  unique field isomorphism $`\tau\colon K\to L` with $`\tau(k)=l`, with a unique sign.
  In characteristic $`p>0` the reconstruction holds for perfect $`k,l`, with two independent
  elements over the constants in each field, and nondivisibility for primes $`\ell\ne p`.
* *(b)* Under the hypotheses of the sharp form of {cref "thm:integralD"}[], every graded
  isomorphism $`\KM_*(K/\mu(K))\to\KM_*(L/\mu(L))` is $`\tau_*` or $`(-1)^{\deg}\circ\tau_*` for
  a unique field isomorphism $`\tau\colon K\to L`, with a unique sign.
:::

See {name}`MilnorKRel.integralTheoremB`, {name}`MilnorKRel.integralTheoremB_unique`,
{name}`MilnorKRel.integralTheoremB_of_perfect`, {name}`MilnorKRel.integralTheoremD`,
and {name}`MilnorKRel.integralTheoremD_unique`.

See `notes/integral.md`, Sections 4.1–4.4. For (a) in characteristic zero,
{cref "thm:B"}[] transports an independent pair from the target to the source.
Apply it to the inverse as well to obtain a field isomorphism. The degree-one lattice forces
the scale to be a sign. In (b) the lattice argument is that of the sharp integral theorem.
In both cases the quotient in degree one is torsion-free. The perfect-constants case of (a)
is also a specialization of {cref "thm:relativegeneralintegral"}[] below.

In the next three theorems let $`k\subset K,l\subset L` be relatively algebraically closed and
let $`H\le k^\times`, $`H'\le l^\times`. Use $`[x]` for the degree-one rational class modulo the
indicated subgroup. There is a canonical projection from $`(L^\times/H')\otimes_\ZZ\QQ`
to $`V_{L|l}`.

:::thm "11.12" (title := "Theorem C modulo a subgroup") (tag := "thm:generalC")
Suppose $`K\ne k` and $`L` is perfect. Let $`\varphi\colon\Kr_*(K/H)\to\Kr_*(L/H')` be a graded
$`\QQ`-algebra map injective in degree one. Suppose $`x\mapsto\operatorname{proj}(\varphi_1[x])`
satisfies (A3) and that (A4) holds. Then there are an embedding $`\tau\colon K\to L`
and $`r\in\QQ^\times` such that $`\varphi_1[x]=r[\tau(x)]` modulo $`H'` for every $`x\in K^\times`.
In particular $`\tau(H)\subset (H')^{\mathrm{sat}}` and, after identifying the target with
$`\Kr_*(L/(H')^{\mathrm{sat}})`, the map is $`r^{\deg}\circ\tau_*`.
:::

See {name}`theoremC_general` and {name}`theoremC_general_of_saturated`.

:::thm "11.13" (title := "Theorem D modulo subgroups") (tag := "thm:generalD")
Suppose $`K,L` each contain two elements algebraically independent over their respective
constants $`k,l`, and $`\varphi\colon\Kr_*(K/H)\to\Kr_*(L/H')` is a graded isomorphism.
Give $`K^i,L^i` the saturated images $`H^i,(H')^i` of the subgroups. Under the canonical
identifications with the rational rings of these perfect closures modulo the saturated
images, $`\varphi=r^{\deg}\circ\tau_*` for a field isomorphism $`\tau\colon K^i\to L^i`
with $`\tau(H^i)\subset (H')^i` and $`r\in\QQ^\times`.
:::

See {name}`theoremD_general` and {name}`MilnorKQ.perfectClosureSatEquiv`.

:::thm "11.14" (title := "Integral theorem modulo subgroups") (tag := "thm:relativegeneralintegral")
Suppose again that $`K,L` each contain two elements algebraically independent over their
respective constants. Write $`p_K,p_L` for the exponential characteristics. For each prime
$`\ell\ne p_L`, suppose the $`\ell`-power map on $`L^\times/(H')^{\mathrm{sat}}` is not onto.
Assume every element of $`H^{\mathrm{sat}}` is a $`p_K`-th power in $`K^\times` and every element
of $`(H')^{\mathrm{sat}}` is a $`p_L`-th power in $`L^\times`. For every graded ring isomorphism
$`\varphi\colon\KM_*(K/H)\to\KM_*(L/H')` there are a field isomorphism $`\tau_0\colon K\to L`
and a sign $`\varepsilon` with $`\tau_0^{-1}((H')^{\mathrm{sat}})=H^{\mathrm{sat}}` and
$`\varphi\{x\}=\{u_x\tau_0(x)^\varepsilon\}` for some $`u_x\in(H')^{\mathrm{sat}}`
for each unit $`x`.
If $`H'` is saturated, $`\tau_0^{-1}(H')=H` and $`\varphi` is $`\tau_{0*}` or
$`(-1)^{\deg}\circ\tau_{0*}`.
:::

See {name}`MilnorKRel.integralTheorem_general` and
{name}`MilnorKRel.integralTheorem_general_of_saturated`.

The proofs are in G1–G3.
[Proof](https://github.com/adamtopaz/MilnorAlgDep-lean/blob/main/notes/general-constants.md)

In {cref "thm:generalC"}[], the tame symbol
modulo $`H'` and the exchange property for points give the kernel subfield required by
{cref "thm:A"}[]. A second tame-symbol argument lifts the equality from $`V_{L|l}` to the
quotient by $`H'`. For {cref "thm:generalD"}[], apply this to the map and its inverse on
perfect closures and use the uniqueness in {cref "thm:A"}[].
For {cref "thm:relativegeneralintegral"}[], the lattice is the image of the unit group in
the rational group. Its nondivisibility means that no $`\ell`-power map under consideration
is onto on $`L^\times/(H')^{\mathrm{sat}}`. The power hypothesis on the saturated subgroups
keeps their images in the original fields when restricting the isomorphism from the perfect
closures. This hypothesis is automatic in characteristic zero and for relatively algebraically
closed perfect constants. The full-constants integral Theorem B with imperfect constants in
positive characteristic remains open in this formalization.

# Integral reconstruction over other bases

:::prop "11.15" (title := "Preserved constants") (tag := "prop:curvespreserveconstants")
Let $`F/k,F'/k'` be function fields of one variable in characteristic zero.
If the degree-one part of a graded integral Milnor isomorphism maps the subgroup of
units algebraic over $`k` onto the subgroup of units algebraic over $`k'`, the isomorphism is
$`\tau_*` or $`(-1)^{\deg}\circ\tau_*` for a unique field isomorphism $`\tau\colon F\to F'`
and a unique sign.
:::

See {name}`MilnorK.existsUnique_eq_mapEquiv_functionField_of_isAlgebraic_iff`.

Apply {cref "thm:curvesabstract"}[] after passing to the full constants. The proof is
in `notes/integral.md`, Section 4.5.

:::thm "11.16" (title := "Arbitrary constant fields") (tag := "thm:curvesarbitraryconstants")
Let $`F/k,F'/k'` be function fields of one variable. Assume both bases have characteristic
zero, or that neither base is algebraic over its prime field. Every graded integral Milnor
isomorphism is $`\tau_*` or $`(-1)^{\deg}\circ\tau_*` for a unique field isomorphism
$`\tau\colon F\to F'` and a unique sign. Thus the fields are isomorphic if and only if their
integral Milnor rings are isomorphic as graded rings.
:::

See {name}`MilnorK.existsUnique_eq_mapEquiv_functionField_of_charZero` and
{name}`MilnorK.existsUnique_eq_mapEquiv_functionField_of_not_isAlgebraic`.

:::proof
In characteristic zero with either base algebraic over $`\QQ`, apply {cref "thm:curves"}[]
to the isomorphism or its inverse. Otherwise, each function field has two algebraically
independent elements over its prime field: a transcendental constant and an element
transcendental over the base. Places are discrete and trivial on the constants. Roots of
unity lie in the full constants, so a root of unity congruent to $`1` at a place equals $`1`.
A zero and a pole of a nonconstant function give two different places. Apply
{cref "thm:notwist"}[]. The reverse implication follows by functoriality.
See also `notes/integral.md`, Section 5, Theorems P and F.
:::

:::cor "11.17" (title := "Finitely generated fields over the rationals") (tag := "cor:integralfg")
Let $`K,L` be finitely generated fields over $`\QQ`, each of positive transcendence degree.
Every graded integral Milnor isomorphism is $`\tau_*` or $`(-1)^{\deg}\circ\tau_*` for a unique
field isomorphism $`\tau\colon K\to L` and a unique sign.
:::

See {name}`MilnorK.existsUnique_eq_mapEquiv_of_essFiniteType`.

:::proof
For each field choose a finite transcendence basis over $`\QQ` and remove one element.
Over the rational function field on the remaining elements, the given field is a function
field of one variable. {cref "thm:curvesarbitraryconstants"}[] applies in characteristic
zero. See `notes/integral.md`, Section 5, Theorem G.
:::

# Integral reconstruction of curves modulo torsion
%%%
tag := "ss:curvestorsion"
%%%

:::thm "11.18" (title := "Integral curves modulo torsion") (tag := "thm:curvestorsion")
Let $`K/k` and $`L/l` be function fields of one variable over algebraic extensions of $`\QQ`.
Let $`H\le\mu(K)` and $`H'\le\mu(L)`.
Every graded ring isomorphism $`\varphi\colon\KM_*(K/H)\to\KM_*(L/H')` is $`\tau_*` or
$`(-1)^{\deg}\circ\tau_*` for a unique field isomorphism $`\tau\colon K\to L` with
$`\tau(H)=H'` and a unique sign.
In particular, this holds for the quotients by all roots of unity.
:::

{docstring MilnorAlgDep.MilnorKRel.existsUnique_eq_mapEquiv_functionField_of_torsion}

The existence statement is {name}`MilnorKRel.exists_eq_mapEquiv_functionField_of_torsion`.
The case of all roots of unity is
{name}`MilnorKRel.existsUnique_eq_mapEquiv_functionField_mod_torsion`.

:::proof
Rationalizing the two relative rings gives the absolute rational rings, so
{cref "thm:rationalcurves"}[] gives $`r^{\deg}\circ\tau_*` for the rationalized map.
The order at any place surjects onto $`\ZZ` and kills $`H'`, so the image of $`L^\times/H'`
in the rational group is indivisible by each prime.
The lattice lemma {name}`MilnorKRel.eq_one_or_eq_neg_one_of_ofQuot_eq_smul` forces $`r=\pm1`.
Orient the map by this sign and pull its degree-one part back along $`\tau^{-1}` and the
quotient projection to get a Steinberg-compatible map $`\psi\colon L^\times\to L^\times/H'`.
If $`b` represents $`\psi(w)`, the rationalized equality puts a positive power of $`b/w` in
$`H'`, so $`b/w` is a root of unity.

The relative tame symbol {name}`MilnorKRel.tameSymbol` takes values in the residue units
modulo the image of $`H'`. Pairing with an element of $`H'` gives a power of its residue.
Take $`w` with $`\ord_P(w-1)=1`. The images of $`w` and $`1-w` have representatives of
orders $`0` and $`1` and their relative tame symbol is trivial.
Thus the residue of $`b` lies in the image of $`H'`.
Since $`w` has residue $`1` and reduction is injective on roots of unity, $`b/w\in H'`.
These $`w` generate the principal units by {cref "lem:oneunits"}[].
A zero and a pole of a transcendental element give two places whose principal units together
generate $`L^\times` by the argument of {cref "thm:notwist"}[].
Thus $`\psi` is the quotient map ({name}`MilnorKRel.eq_mk_of_isSteinberg_functionField`).
Comparing kernels gives $`\tau(H)=H'`, and degree-one generation gives the ring equality.
Rationalizing again gives uniqueness of $`\tau` and the sign by {cref "thm:rationalcurves"}[].
:::

Section 6 of `notes/integral.md` gives the proof and the declaration map.
