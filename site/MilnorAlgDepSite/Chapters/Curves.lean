import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep

set_option pp.rawOnError true

#doc (Manual) "Function fields of curves over number fields: the integral Milnor ring" =>
%%%
tag := "sec:curves"
shortTitle := "Function fields of curves"
%%%

This chapter is new: it corresponds to Section 9 of the blueprint, which was added after the
proofs of Theorems A–D had been formalized.
It is independent of Theorems A–D and of {ref "sec:conv"}[Chapters 2–8]: apart from the
motivation it uses only the definition of $`\KM_*`.
Every numbered result in it is machine-checked, and so are the facts about function fields
quoted in {cref "ss:curvesff"}[], which come from the Tau Ceti library ({cref "ss:taucetidep"}[]);
the examples in {cref "rem:twist"}[] and the expected statement in {cref "rem:notcovered"}[] (1)
are not formalized.
The formal development lives in `MilnorAlgDep/Kronecker/` (directories `Integral/` and
`Integral/FunctionField/`, files `TameValues.lean`, `Places.lean`, `Additivity.lean`), and the
formal proofs follow the order of this chapter.

# Motivation
%%%
tag := "ss:curvesmotivation"
%%%

The _Kronecker dimension_ of a field is its transcendence degree over the prime field, plus one
in characteristic $`0`.
{cref "thm:D"}[] applies to fields containing two elements which are algebraically independent
over the prime field: in positive characteristic these are the fields of Kronecker dimension at
least $`2`, in characteristic $`0` those of Kronecker dimension at least $`3`.
The fields of Kronecker dimension two which it leaves out are the fields of characteristic $`0`
and transcendence degree $`1` over $`\QQ`, such as $`\QQ(t)` and the function fields of curves
over number fields.

The method of {cref "thm:A"}[] cannot reach them.
Step B ({ref "ss:stepB"}[Sections 6.4] and {ref "ss:embedding"}[6.5]) starts from a homomorphism
$`\Delta` from $`K^\times` to a vector space $`\Omega` over a field $`F` with $`\Delta(-1) = 0`,
$`\Delta(x) = 0 \iff \Delta(1-x) = 0`, $`\Delta(1-x) \in F\,\Delta(x)` and the richness
property of {cref "lem:K0"}[] (c), and produces a field embedding $`\tau \colon K \to F`.
For every such $`\Delta` the map $`x \mapsto \tau(x)\Delta(x)` is a derivation of $`K` with
values in $`\Omega`, viewed as a $`K`-module through $`\tau`.
So $`\Delta` is a logarithmic derivative; it vanishes on all elements algebraic over the prime
field, and $`K` contains two elements which are algebraically independent over the prime field.
Differentials do not see the arithmetic direction of a field of Kronecker dimension two.
This no-go statement is formalized (it is not used below):

{docstring MilnorAlgDep.StepBData.derivation}

{docstring MilnorAlgDep.StepBData.exists_algebraicIndependent}

What replaces differentials here are the tame symbols at the discrete valuations which are
trivial on the constants.
Unlike in {cref "thm:A"}[], where the constants are divided out in
$`V_{L|l} = (L^\times/l^\times) \otimes \QQ`, here they are kept: for a constant $`c` and a
function $`f` the tame symbol of $`\{c, f\}` at a point $`P` is $`c^{\ord_P f}`, and these
symbols carry the arithmetic information ({cref "prop:constants"}[]).
The main result, {cref "thm:curves"}[], says that the integral Milnor ring of the function field
of a curve over a field algebraic over $`\QQ` determines the field, and determines the
isomorphisms as well.
The analogous statement for $`\Kr_* = \QQ \otimes \KM_*` is open ({cref "rem:notcovered"}[]).

# Curve data and the statements
%%%
tag := "ss:curvesstatement"
%%%

In this chapter a _discrete valuation_ of a field $`K` is a surjective homomorphism
$`\ord \colon K^\times \to \ZZ` with $`\ord(x+y) \geq \min(\ord x, \ord y)` whenever
$`x, y, x + y \neq 0`.
For a discrete valuation $`\ord_Q` we write $`O_Q`, $`\mathfrak m_Q` and $`\kappa(Q)` for its
valuation ring, maximal ideal and residue field, and $`x \equiv y` _at_ $`Q` if
$`x - y \in \mathfrak m_Q`.
The principal units $`1 + \mathfrak m_Q` form a subgroup of $`K^\times`.
An element $`f \in K^\times` has a _zero_ at $`Q` if $`\ord_Q f > 0` and a _pole_ if
$`\ord_Q f < 0`; its zeros are _simple_ if $`\ord_Q f \leq 1` at all of them.
The points of this chapter have nothing to do with those of {ref "sec:conv"}[Chapter 2].

:::defn "9.1" (title := "Curve data") (tag := "def:curvedata")
Let $`K` be a field and $`k \subset K` a subfield.
_Curve data_ on $`(K, k)` consist of a non-empty set $`X`, whose elements are called _points_,
and for every $`Q \in X` a discrete valuation $`\ord_Q` of $`K` which vanishes on $`k^\times`
and an integer $`\deg Q \geq 1`, such that distinct points have distinct valuation rings, no two
elements of $`K` are algebraically independent over $`k`, and

* *(C1)* for every $`f \in K^\times`, $`\ord_Q f \neq 0` for only finitely many $`Q`;
  $`\sum_Q \deg Q \cdot \ord_Q f = 0`; and if $`\ord_Q f = 0` for all $`Q`, then $`f \in k`;
* *(C2)* every valuation ring $`O \neq K` of $`K` which contains $`k` and has a cyclic value
  group is the valuation ring of some point;
* *(C3)* for every $`t \in K \sm k` there are only finitely many $`e \in k` such that $`t - e`
  has a zero of order at least $`2` at some point.

The curve data satisfy *(C5)* if for any two points $`Q_1 \neq Q_2` there is $`f \in K^\times`
whose only pole is $`Q_1`, whose zeros are all simple, and which vanishes at $`Q_2`.
:::

{docstring MilnorAlgDep.Kronecker.CurveData}

{docstring MilnorAlgDep.Kronecker.CurveData.C5}

The name (C5) follows the formalization, where (C4) ({name}`Kronecker.CurveData.C4`) is the
weaker condition that some $`f \neq 0` has poles only at $`Q_1` and a zero at $`Q_2`; it follows
from (C5) ({name}`Kronecker.CurveData.C5.c4`) and is not used.
The valuation at a point is a Mathlib valuation with values in `ℤᵐ⁰` (the group $`\ZZ`,
written multiplicatively, with a zero adjoined), normalized so that a uniformizer has value
$`\exp(-1)`; the order is {name}`Kronecker.CurveData.ord`, and "$`f` has a zero at $`Q`" is
`v Q f < 1`.
The two conditions "there is a point" and "no two elements are algebraically independent over
$`k`" are needed: without points (C1) forces $`K = k`, and the second is the hypothesis of the
places theorem ({cref "thm:places"}[]).
The function field of a curve carries curve data with (C5); see {cref "ss:curvesff"}[].

Some immediate consequences.
By (C1), an element $`f \notin k` has a zero and a pole ({name}`Kronecker.CurveData.exists_v_lt_one`,
{name}`Kronecker.CurveData.exists_one_lt_v`).
The field $`k` is algebraically closed in $`K`: if $`x^n + c_{n-1}x^{n-1} + \dots + c_0 = 0` with
$`c_i \in k` and $`c_0 \neq 0`, then $`\ord_Q x > 0` would put $`c_0` into $`\mathfrak m_Q`, and
$`\ord_Q x < 0` would make $`x^n` the unique term of smallest order; so $`\ord_Q x = 0` for all
$`Q`, and $`x \in k` by (C1) ({name}`Kronecker.CurveData.mem_of_isAlgebraic`).
Two elements of $`k` which are congruent at a point are equal, because non-zero constants are
units ({name}`Kronecker.CurveData.eq_of_mem_of_v_sub_lt_one`).

For a point $`P` of curve data on $`(L, l)` and $`a, b \in L^\times`, put $`m = \ord_P a` and
$`n = \ord_P b`.
The element $`(-1)^{mn} a^n b^{-m}` is a unit at $`P` ({name}`Kronecker.CurveData.tameUnit`), and
its residue $`\partial_P(a, b) \in \kappa(P)^\times` is the _tame symbol_.

:::defn "9.2" (title := "Tame compatibility") (tag := "def:tamecompatible")
Let $`K` be a field and let $`(L, l)` carry curve data.
A homomorphism $`\psi \colon K^\times \to L^\times` is _tame-compatible_ if
$`\partial_P(\psi(z), \psi(1-z)) = 1` for every point $`P` and every $`z \in K \sm \{0, 1\}`;
that is, $`(-1)^{mn}\psi(z)^n\psi(1-z)^{-m} \equiv 1` at $`P`, where $`m = \ord_P \psi(z)` and
$`n = \ord_P \psi(1-z)`.
:::

{docstring MilnorAlgDep.Kronecker.IsTameCompatible}

Recall that $`\KM_*(K)` is the quotient of the tensor algebra of $`K^\times` by the ideal
generated by the elements $`x \otimes (1-x)`, $`x \neq 0, 1`; it is a graded ring with
$`\KM_1(K) = K^\times`, written additively, and $`\{x_1, \dots, x_n\}` denotes the image of
$`x_1 \otimes \dots \otimes x_n`.
In Lean it is {name}`MilnorK` ({ref "ss:milnorRing"}[Chapter 7]).
A homomorphism of graded rings maps degree $`n` into degree $`n` for every $`n`
({name}`MilnorK.IsGraded`); its restriction $`K^\times = \KM_1(K) \to \KM_1(L) = L^\times` is a
group homomorphism, the _degree-one part_ ({name}`MilnorK.degOne`).
A field isomorphism $`\tau` induces an isomorphism of graded rings $`\tau_*`
({name}`MilnorK.mapEquiv`), and $`(-1)^{\deg}` is the automorphism of $`\KM_*(L)` which is
multiplication by $`(-1)^n` in degree $`n` ({name}`MilnorK.negDeg`); it maps $`\{y\}` to
$`\{y^{-1}\}`.
A _function field of one variable_ over $`k` is a field $`F \supset k` which is finite over
$`k(x)` for some $`x \in F` transcendental over $`k`:

{docstring TauCeti.IsFunctionField}

:::thm "9.3" (title := "Function fields of curves") (tag := "thm:curves")
Let $`k` and $`k'` be fields of characteristic $`0`, with $`k` algebraic over $`\QQ`, and let
$`F` and $`F'` be function fields of one variable over $`k` and $`k'`.
Every isomorphism of graded rings $`\varphi \colon \KM_*(F) \to \KM_*(F')` is of the form
$`\tau_*` or $`(-1)^{\deg} \circ \tau_*` for a unique isomorphism of fields
$`\tau \colon F \to F'`, and only one of the two cases occurs.
In particular, $`F \cong F'` if and only if $`\KM_*(F) \cong \KM_*(F')` as graded rings.
:::

{docstring MilnorAlgDep.MilnorK.exists_eq_mapEquiv_functionField'}

{docstring MilnorAlgDep.MilnorK.nonempty_ringEquiv_functionField_iff'}

Uniqueness holds for any two fields of characteristic $`0`, and so does the exclusion of the mixed
case:

{docstring MilnorAlgDep.MilnorK.eq_of_eq_mapEquiv_or}

{docstring MilnorAlgDep.MilnorK.mapEquiv_ne_trans_negDeg}

When $`k` and $`k'` are algebraically closed in $`F` and $`F'` (Tau Ceti's "exact constant
field", `IsIntegrallyClosedIn k F`), the theorem is stated with uniqueness built in:

{docstring MilnorAlgDep.MilnorK.existsUnique_eq_mapEquiv_functionField}

There is no hypothesis on the genus, $`k` need not be algebraically closed in $`F`, and $`F`
need not have a place of degree one; only the constants of the source are assumed to be
algebraic over $`\QQ`.
For example, the graded automorphisms of $`\KM_*(\QQ(t))` are the $`\tau_*` and the
$`(-1)^{\deg} \circ \tau_*` for the field automorphisms $`\tau` of $`\QQ(t)`
({name}`MilnorK.isGraded_iff_ratFunc_rat`).
{cref "thm:curves"}[] follows from an abstract form, for fields with curve data.

:::thm "9.4" (title := "Abstract form") (tag := "thm:curvesabstract")
Let $`(K, k)` and $`(L, l)` be fields of characteristic $`0` with curve data, and assume that the
curve data on $`K` satisfy (C5).
Let $`\psi \colon K^\times \to L^\times` be a group isomorphism such that $`\psi` and
$`\psi^{-1}` are tame-compatible, and assume that $`k` is algebraic over $`\QQ`, or that
$`\psi(k^\times) = l^\times`.
Then there is an isomorphism of fields $`\tau \colon K \to L` such that $`\psi(x) = \tau(x)` for
all $`x \in K^\times`, or $`\psi(x) = \tau(x)^{-1}` for all $`x \in K^\times`.
Consequently every isomorphism of graded rings $`\varphi \colon \KM_*(K) \to \KM_*(L)` is
$`\tau_*` or $`(-1)^{\deg} \circ \tau_*` for a unique field isomorphism $`\tau \colon K \to L`,
provided $`k` is algebraic over $`\QQ`, or the degree-one part of $`\varphi` maps $`k^\times`
onto $`l^\times`.
:::

{docstring MilnorAlgDep.Kronecker.exists_ringEquiv_of_isAlgebraic}

{docstring MilnorAlgDep.Kronecker.exists_ringEquiv_of_map_mem_iff}

{docstring MilnorAlgDep.MilnorK.exists_eq_mapEquiv_of_isAlgebraic}

{docstring MilnorAlgDep.MilnorK.exists_eq_mapEquiv_of_map_mem_iff}

In Lean, "$`k` is algebraic over $`\QQ`" is `∀ c ∈ k, IsAlgebraic ℚ c` for the subfield of
constants, and $`\psi(k^\times) = l^\times` is `∀ c, c ∈ k ↔ ψ c ∈ l`.
Uniqueness is {name}`MilnorK.existsUnique_eq_mapEquiv_of_isAlgebraic`.

The proof occupies {ref "ss:curvesdegone"}[Sections 9.3]–{ref "ss:curvesadd"}[9.8];
{cref "ss:curvesff"}[] constructs curve data for function fields.
In outline: the degree-one part $`\psi` of $`\varphi` is tame-compatible
({cref "ss:curvesdegone"}[]); at each point $`P` of $`L` the order and the class of
$`\psi` form a _tame pair_, whose kernel is the unit group of a valuation ring of $`K`
({cref "ss:curvesplaces"}[]); if $`k` is algebraic over $`\QQ`, $`\psi` maps constants
to constants ({cref "ss:curvesconst"}[]); this yields a bijection $`\pi` between the
points of $`L` and $`K` with $`\ord_P \circ \psi = \pm \ord_{\pi(P)}` and exact control of
residues ({cref "ss:curvespoints"}[]); the signs agree
({cref "ss:curvessigns"}[]); and then $`\psi`, extended by $`0 \mapsto 0`, is additive
({cref "ss:curvesadd"}[]).

# Degree one and the tame symbol
%%%
tag := "ss:curvesdegone"
%%%

:::lem "9.5" (title := "Degree one") (tag := "lem:degone")
Let $`K, L` be fields and $`\varphi \colon \KM_*(K) \to \KM_*(L)` an isomorphism of graded rings.

* *(a)* $`\varphi^{-1}` is graded, and the degree-one part
  $`\psi \colon K^\times \to L^\times` of $`\varphi`, which satisfies
  $`\varphi\{x\} = \{\psi(x)\}`, is a group isomorphism.
  The degree-one part of $`\varphi^{-1}` is $`\psi^{-1}`, and $`\varphi` is determined by
  $`\psi`.
* *(b)* Every group isomorphism $`K^\times \to L^\times` maps $`-1` to $`-1`.
* *(c)* For a field isomorphism $`\tau \colon K \to L` the degree-one parts of $`\tau_*` and of
  $`(-1)^{\deg} \circ \tau_*` are $`\tau` and $`x \mapsto \tau(x)^{-1}`.
:::

_Proof._
(a) The relations of $`\KM_*` are homogeneous of degree $`2`, so $`\KM_1(K) = K^\times` and
$`\KM_*(K)` is the direct sum of its homogeneous parts.
Since $`\varphi` is bijective and maps $`\KM_n(K)` into $`\KM_n(L)` for every $`n`, it maps
$`\KM_n(K)` onto $`\KM_n(L)`.
As $`\KM_*` is generated by degree one, $`\varphi` is determined by $`\psi`.
(b) If $`2 \neq 0` in $`K`, then $`-1` is the only element of order $`2` in $`K^\times`; so
$`L^\times` has exactly one element of order $`2`, and it is $`-1`.
If $`2 = 0` in $`K`, then $`K^\times`, hence $`L^\times`, has no element of order $`2`, so
$`2 = 0` in $`L` too, and $`-1 = 1` on both sides.
(c) is clear, since $`-\{y\} = \{y^{-1}\}`.

{docstring MilnorAlgDep.MilnorK.degOneEquiv}

{docstring MilnorAlgDep.MilnorK.degOneEquiv_symm}

{docstring MilnorAlgDep.MilnorK.map_neg_one_of_mulEquiv}

{docstring MilnorAlgDep.MilnorK.degOneEquiv_negDeg_mapEquiv}

The other parts are {name}`MilnorK.IsGraded.symm`, {name}`MilnorK.degOneEquiv_mapEquiv`,
{name}`MilnorK.eq_mapEquiv_of_degOneEquiv` and {name}`MilnorK.eq_negDeg_mapEquiv_of_degOneEquiv`.
That $`\KM_1(K) = K^\times` is {name}`MilnorK.grade_one` together with
{name}`MilnorK.ι_injective`.

:::lem "9.6" (title := "Integral tame symbol") (tag := "lem:inttame")
* *(a)* Let $`\ord` be a discrete valuation of a field $`L` with residue field $`\kappa`, and for
  $`a, b \in L^\times` let $`\partial(a, b) \in \kappa^\times` be the residue of
  $`(-1)^{mn} a^n b^{-m}`, where $`m = \ord a` and $`n = \ord b`.
  There is a homomorphism $`\KM_2(L) \to \kappa^\times` mapping $`\{a, b\}` to $`\partial(a, b)`.
* *(b)* Let $`(L, l)` carry curve data, and let $`\varphi \colon \KM_*(K) \to \KM_*(L)` be a
  homomorphism of graded rings.
  Then its degree-one part $`\psi \colon K^\times \to L^\times` is tame-compatible.
  If $`\varphi` is an isomorphism and $`(K, k)` carries curve data, then $`\psi^{-1}` is
  tame-compatible as well.
:::

_Proof._
(a) Choose $`\varpi` with $`\ord \varpi = 1` and write $`a = \varpi^m\alpha`,
$`b = \varpi^n\beta` with units $`\alpha, \beta`.
Then $`\partial(a, b)` is the residue of $`(-1)^{mn}\alpha^n\beta^{-m}`, which is visibly
bimultiplicative in $`(a, b)`.
It remains to show $`\partial(a, 1-a) = 1` for $`a \neq 0, 1`; let $`m = \ord a`,
$`n = \ord(1-a)`.
If $`m > 0`, then $`n = 0` and $`1 - a \equiv 1`, so
$`\partial(a, 1-a) = \overline{1-a}^{\,-m} = 1`.
If $`m < 0`, then $`n = m` and $`(-1)^{m^2} a^m (1-a)^{-m} = \bigl(-a/(1-a)\bigr)^m`, where
$`-a/(1-a) = 1 - 1/(1-a) \equiv 1`.
If $`m = 0 < n`, then $`a \equiv 1` and $`\partial(a, 1-a) = \bar a^{\,n} = 1`.
If $`m = n = 0`, then $`\partial(a, 1-a) = 1`.
(b) For $`z \neq 0, 1` we have $`\{\psi(z), \psi(1-z)\} = \varphi\{z, 1-z\} = 0`, so its tame
symbol at every point vanishes by (a).
The second statement follows by {cref "lem:degone"}[] (a).

The tame symbol of a pair of units is Tau Ceti's `Valuation.tameSymbol`, which is defined for
any valuation with values in `ℤᵐ⁰`.
Instead of projecting onto degree two, the formalization extends it to an additive map on the
whole Milnor ring, vanishing in degree one, by letting $`\KM_*(L)` act on
$`\ZZ \times L^\times \times \kappa^\times`:

{docstring MilnorAlgDep.MilnorK.tameSymbol}

{docstring MilnorAlgDep.MilnorK.tameSymbol_symbol}

{docstring MilnorAlgDep.MilnorK.isTameCompatible_degOne}

{docstring MilnorAlgDep.MilnorK.isTameCompatible_degOneEquiv_symm}

:::lem "9.7" (tag := "lem:tamecons")
Let $`\psi \colon K^\times \to L^\times` be tame-compatible, $`P` a point of $`L`,
$`z \in K \sm \{0, 1\}`, $`m = \ord_P \psi(z)` and $`n = \ord_P \psi(1-z)`.

* *(a)* If $`n = 0`, then $`\psi(1-z)^m \equiv 1` at $`P`.
* *(b)* In the $`\QQ`-vector space $`V_P = (L^\times/(1 + \mathfrak m_P)) \otimes \QQ`, with
  $`[y]` the class of $`y \in L^\times`, we have $`n\,[\psi(z)] = m\,[\psi(1-z)]`.
:::

_Proof._
(a) For $`n = 0` the unit of {cref "def:tamecompatible"}[] is $`\psi(1-z)^{-m}`.
(b) The class of the unit $`(-1)^{mn}\psi(z)^n\psi(1-z)^{-m}` vanishes, and so does the class of
$`-1`, which has finite order.

The group $`V_P` is $`(\kappa(P)^\times \times \ZZ) \otimes \QQ` after the choice of a
uniformizer, the second coordinate being the order; in (b) no uniformizer is needed.
In Lean, $`V_P` is `VOf (oneUnits P)` ({ref "ss:V"}[Section 2.3]), and (b) is stated with an
arbitrary auxiliary unit $`\varpi`:

{docstring MilnorAlgDep.Kronecker.IsTameCompatible.zpow_mem_oneUnits}

{docstring MilnorAlgDep.Kronecker.IsTameCompatible.smul_cls_eq}

# Tame pairs and places
%%%
tag := "ss:curvesplaces"
%%%

:::defn "9.8" (title := "Tame pair") (tag := "def:tamepair")
Let $`k \subset K` be fields and $`A` a $`\QQ`-vector space.
A _tame pair_ for $`k \subset K` consists of homomorphisms $`m \colon K^\times \to \QQ` and
$`u \colon K^\times \to A` such that

* *(i)* $`m(c) = 0` for $`c \in k^\times`, and $`u(c) = 0` for $`c \in k^\times` only if $`c` is
  a root of unity;
* *(ii)* $`m(1-z)\,u(z) = m(z)\,u(1-z)` for all $`z \in K \sm \{0, 1\}`.
:::

{docstring MilnorAlgDep.TamePair}

As in the formalization, no characteristic is assumed in the definition; the results below
assume characteristic $`0` where it is needed.
Note that $`m(-1) = 0` and $`u(-1) = 0`, and that by (i) the restriction of $`u` to $`k^\times`
induces an injective map $`k^\times \otimes \QQ \to A`.
We call $`\psi \colon K^\times \to L^\times` _torsion-injective_ on a subfield $`F \subset K` if
$`\psi(c) = 1` for $`c \in F^\times` only when $`c` is a root of unity.

:::lem "9.9" (title := "The tame pair at a point") (tag := "lem:tamepairpoint")
Let $`(L, l)` carry curve data, $`\psi \colon K^\times \to L^\times` be tame-compatible, $`P` a
point of $`L`, and $`F \subset K` a subfield with $`\psi(F^\times) \subset l^\times` on which
$`\psi` is torsion-injective.
Then $`m = \ord_P \circ \psi` and $`u = [\psi(\cdot)] \colon K^\times \to V_P` form a tame pair
for $`F \subset K`.
:::

_Proof._
(i) For $`c \in F^\times`, $`\psi(c)` is a constant, so $`m(c) = 0`.
If $`u(c) = 0`, then $`\psi(c)^N \equiv 1` at $`P` for some $`N \geq 1`; as $`\psi(c)^N` is a
constant, $`\psi(c^N) = 1`, and $`c` is a root of unity.
(ii) is {cref "lem:tamecons"}[] (b).

{docstring MilnorAlgDep.Kronecker.tamePair}

:::lem "9.10" (title := "Rational values") (tag := "lem:values")
Let $`(m, u)` be a tame pair for $`k \subset K`, where $`K` has characteristic $`0`, and let
$`x \in K \sm k`.
Then exactly one of the following holds:

* *(a)* $`m(x - e) = 0` for all $`e \in k`;
* *(b)* there is exactly one $`e_0 \in k` with $`m(x - e_0) \neq 0`;
* *(c)* $`m(x - e)` is non-zero and independent of $`e \in k`.
:::

_Proof._
Write $`m_e = m(x-e)` and $`u_e = u(x-e)`.
For $`e \neq e'` in $`k`, hypothesis (ii) for $`z = (x-e)/(e'-e)`, for which
$`1 - z = (e'-x)/(e'-e)`, gives
$$`m_{e'}\,(u_e - c) = m_e\,(u_{e'} - c), \qquad c = u(e' - e).`
Let $`e_1, e_2 \in k` be distinct, $`s \in k \sm \{0, 1\}`, $`e_3 = e_1 + s(e_2 - e_1)`, and
$`m_i = m_{e_i}`.
Multiplying the three relations for the pairs $`(e_1, e_2)`, $`(e_1, e_3)`, $`(e_2, e_3)` by
$`m_3`, $`-m_2`, $`m_1` and adding, the $`u_{e_i}` cancel; as
$`u(e_3 - e_1) = u(e_2 - e_1) + u(s)` and $`u(e_3 - e_2) = u(e_2 - e_1) + u(s-1)`, and the three
coefficients add up to $`0`, we obtain
$$`m_2(m_3 - m_1)\,u(s) = m_1(m_3 - m_2)\,u(s-1).`

_Step 1._
Let $`s \geq 3` be an integer.
If $`i\,u(s) + j\,u(s-1) = 0` with integers $`i, j`, then $`s^i(s-1)^j` is a root of unity in
$`\QQ`, so it is $`\pm 1`, and $`i = j = 0` because $`s` and $`s-1` are coprime and at least
$`2`.
So $`u(s)` and $`u(s-1)` are linearly independent, and $`m_2(m_3 - m_1) = 0 = m_1(m_3 - m_2)`.
Hence: if $`m_{e_1} \neq 0` and $`m_{e_2} \neq 0`, then
$`m_{e_1} = m_{e_2} = m_{e_1 + s(e_2 - e_1)}` for every integer $`s \geq 3`.

_Step 2._
Suppose $`m_{e_1}` and $`m_{e_2}` are non-zero, hence equal to some $`\mu \neq 0`, and that
$`m_e = 0` for some $`e \in k`.
The displayed identity for $`e_3 = e` reads $`\mu^2(u(s) - u(s-1)) = 0`, so $`s/(s-1)` is a root
of unity; with $`\gamma = 1/s = (e_2 - e_1)/(e - e_1)`, the element $`1 - \gamma` is a root of
unity.
By Step 1 the same holds for the pair $`(e_1, e_1 + 3(e_2 - e_1))`, for which $`\gamma` becomes
$`3\gamma`: so $`1 - 3\gamma` is a root of unity too.
Then $`\gamma` is algebraic over $`\QQ`, and in a complex embedding of $`\QQ(\gamma)`, writing
$`\gamma = a + bi`, we get $`a^2 + b^2 = 2a` and $`9(a^2 + b^2) = 6a`, so $`a = b = 0`; but
$`\gamma \neq 0`.
So if $`m_e \neq 0` for two values of $`e`, then $`m_e \neq 0` for all $`e \in k`, and all
$`m_e` are equal by Step 1.
This is the trichotomy.

The formal statement also contains the values of $`u` in cases (b) and (c), which are not needed
here:

{docstring MilnorAlgDep.TamePair.rationalValues}

The steps are {name}`TamePair.rel`, {name}`TamePair.bc`, {name}`TamePair.linearIndependent_u_natCast`,
{name}`TamePair.step1` and {name}`TamePair.m_ne_zero_of_m_ne_zero`; the arithmetic input of
Step 2 is

{docstring MilnorAlgDep.eq_zero_of_pow_eq_one_of_pow_eq_one}

:::cor "9.11" (tag := "cor:values")
Let $`(m, u)` be a tame pair for $`k \subset K`, where $`K` has characteristic $`0`, and
$`z \in K^\times` with $`m(z) \neq 0`.
Then $`m(1+z) \in \{0, m(z)\}`.
If $`m(1+z) = 0`, then $`m(1 + cz) = 0` for every $`c \in k^\times`.
:::

_Proof._
Since $`m(z) \neq 0`, $`z \notin k`, and case (a) of {cref "lem:values"}[] does not hold for
$`x = z` ($`e = 0`).
In case (c), $`m(1+z) = m(z - (-1)) = m(z)`.
In case (b) the exceptional value is $`e_0 = 0`; then $`m(1 + cz) = m(c) + m(z - (-1/c)) = 0` for
every $`c \in k^\times`.
If $`m(1+z) = 0` we are in case (b).

{docstring MilnorAlgDep.TamePair.m_one_add_eq_zero_or_eq}

In the notation of the next theorem the second statement is
{name}`TamePair.const_mul_mem_S`.

:::thm "9.12" (title := "Places") (tag := "thm:places")
Let $`(m, u)` be a tame pair for $`k \subset K`, where $`K` has characteristic $`0`.
Put
$$`S = \{z \in K^\times : m(z) \neq 0,\ m(1+z) = 0\}, \qquad N = \{t \in K^\times : m(t) = 0\},`
$$`U = \{t \in N : tS \subset S\}, \qquad O = S \cup U \cup \{0\}.`

* *(a)* $`O` is a valuation ring of $`K` containing $`k`, $`m` vanishes on $`O^\times`, and
  $`O = K` if and only if $`m = 0`.
* *(b)* If no two elements of $`K` are algebraically independent over $`k`, then
  $`O^\times = N`; and if moreover $`m \neq 0`, there is $`\varepsilon \in \{1, -1\}` such that,
  for $`x \in K^\times`, $`\varepsilon\, m(x) > 0` if and only if $`x \in \mathfrak m_O`.
:::

_Proof._
Let $`B = \{z \in K^\times : m(z) \neq 0,\ m(1+z) = m(z)\}`.
We use the following consequences of {cref "cor:values"}[].
(1) $`K^\times` is the disjoint union of $`S`, $`B` and $`N`.
(2) $`S^{-1} = B`: if $`z \in S` then $`m(1 + z^{-1}) = m(1+z) - m(z) = m(z^{-1})`, and if
$`z \in B` then $`m(1 + z^{-1}) = 0`.
(3) $`k^\times S \subset S`; in particular $`-S = S` and, by (2), $`-B = B`.
So $`m(1-z) = 0` for $`z \in S`, and $`m(1-z) = m(z)` for $`z \in B`.

(4) _If_ $`x, y \in S` _and_ $`m(xy) \neq 0`, _then_ $`xy \in S`.
Write $`1 - xy = (1-x)(1+w)` with $`w = x(1-y)/(1-x)`; then $`m(w) = m(x)` and
$`m(1 - xy) = m(1+w) \in \{0, m(x)\}`.
If $`xy \in B`, then $`m(1-xy) = m(x) + m(y)`, which is neither $`0` (as $`m(xy) \neq 0`) nor
$`m(x)` (as $`m(y) \neq 0`).
So $`xy \in S` by (1).
In particular $`x^2 \in S` for $`x \in S`.

(5) _If_ $`x, s \in S`, _then_ $`x(1+s) \in S`.
Note $`m(x(1+s)) = m(x) \neq 0`, so $`x(1+s) \in S \cup B`.
Suppose first that $`m(x) + m(s) \neq 0`.
Write $`1 - x(1+s) = (1-x)(1+w)` with $`w = -xs/(1-x)`; then $`m(w) = m(x) + m(s) \neq 0` and
$`m(1 - x(1+s)) = m(1+w) \in \{0, m(x) + m(s)\}`.
If $`x(1+s)` were in $`B`, this would be $`m(x)`, which is impossible.
Now suppose $`m(x) + m(s) = 0`.
By (3), $`s/2 \in S`, and the first case (with $`m(s) + m(s/2) = 2m(s) \neq 0`) gives
$`s(1 + s/2) \in S`; hence $`s' = 2s(1 + s/2) = (1+s)^2 - 1 \in S`, with $`m(s') = m(s)`.
Since $`x^2 \in S` by (4) and $`m(x^2) + m(s') = 2m(x) + m(s) = m(x) \neq 0`, the first case gives
$`(x(1+s))^2 = x^2(1 + s') \in S`.
If $`x(1+s)` were in $`B`, then $`(x(1+s))^{-1} \in S`, its square would lie in $`S` by (4), and
$`(x(1+s))^2` would lie in $`B` by (2): a contradiction.

(6) _If_ $`x, y \in S`, _then_ $`m(1 + x + y) = 0`; _hence_ $`x + y \notin B`.
Indeed $`(1+y)^{-1} = 1 + y'` with $`y' = -y/(1+y) \in S`, and
$`1 + x + y = (1+y)(1 + x(1 + y'))` with $`x(1 + y') \in S` by (5).

Now we show that $`O` is a valuation ring.
We have $`1 \in U`, $`k^\times \subset U` by (3), $`1 + S \subset U` by (5), and
$`UU \subset U`, $`SU \subset S`.
_If_ $`x, y \in S` _and_ $`m(xy) = 0`, _then_ $`xy \in U`: let $`z \in S`; if
$`m(y) + m(z) = 0`, then $`m(xz) = 2m(x) \neq 0`, so $`xz \in S` and $`xzy \in S` by (4);
otherwise $`yz \in S` and $`x(yz) \in S` by (4).
Together with (4) this shows $`OO \subset O`.
_If_ $`t \in N \sm U`, _then_ $`t^{-1} \in U`: there is $`y \in S` with $`ty \notin S`, so
$`ty \in B` and $`w = (ty)^{-1} \in S` with $`m(w) = -m(y)`.
For $`z \in S` we have $`t^{-1}z = wyz`; if $`m(y) + m(z) = 0`, then $`m(wz) = 2m(z) \neq 0`,
so $`wz \in S` and $`(wz)y \in S`; otherwise $`yz \in S` and $`w(yz) \in S`, by (4).
With (1) and (2) it follows that $`t \in O` or $`t^{-1} \in O` for every $`t \in K^\times`.
_If_ $`a \in U`, _then_ $`1 + a \in O`: suppose $`1 + a \neq 0`.
If $`m(1+a) = 0` and $`1 + a \notin U`, there is $`y \in S` with $`(1+a)y = y + ay \in B`,
contradicting (6) since $`ay \in S`.
If $`m(1+a) \neq 0` and $`1 + a \in B`, then $`-(1+a)^{-1} \in S`, so
$`m(1 - (1+a)^{-1}) = 0`; but $`1 - (1+a)^{-1} = a/(1+a)` has $`m = -m(1+a) \neq 0`.
So $`1 + O \subset O`, and $`x + y = x(1 + y/x)` shows that $`O` is closed under addition, as
$`y/x` or $`x/y` lies in $`O`; also $`-1 \in O`.
Thus $`O` is a valuation ring, and $`k \subset O`.
If $`x` and $`x^{-1}` lie in $`O`, then $`x \notin S` (as $`S^{-1} = B` is disjoint from
$`O`), so $`x \in U \subset N`.
If $`m \neq 0`, some $`z` lies in $`S \cup B`, and $`z` or $`z^{-1}` lies in $`B`, outside
$`O`; if $`m = 0`, then $`S = \emptyset` and $`U = K^\times`.
This proves (a); note also $`S \subset \mathfrak m_O`.

(b) Let $`x, z \in S` with $`m(x) > 0 > m(z)`.
Write $`v` for the valuation of $`O`, additively, so that $`v > 0` on
$`\mathfrak m_O \sm \{0\}`.
Since $`m` vanishes on $`O^\times`, elements with the same value under $`v` have the same
$`m`.
If $`v(x^iz^j) = v(x^{i'}z^{j'})` with $`i > i'`, then
$`i\,m(x) + j\,m(z) = i'm(x) + j'm(z)` forces $`j > j'`, and
$`x^iz^j = x^{i'}z^{j'} \cdot x^{i-i'}z^{j-j'}` with $`v(x^{i-i'}z^{j-j'}) > 0` has strictly
larger value, and if $`i = i'`, then $`j\,m(z) = j'm(z)` forces $`j = j'`; so distinct monomials
$`x^iz^j` have distinct values.
In a non-trivial polynomial relation $`\sum c_{ij}x^iz^j = 0` over $`k`, the coefficients are
units, so one term has value strictly smaller than all others, which is impossible.
Hence $`x` and $`z` are algebraically independent over $`k`.
Under the hypothesis of (b), therefore, $`m` has constant sign on $`S`.
If $`t \in N \sm U`, the elements $`y` and $`w` constructed above lie in $`S` and
$`m(w) = -m(y)`, a contradiction; so $`U = N`, and $`N = O^\times` by (a), since
$`N = N^{-1}`.
Then $`\mathfrak m_O \sm \{0\}` consists of elements with $`m \neq 0` which lie in $`O`, so it
is $`S`.
If $`m \neq 0`, then $`S \neq \emptyset`; let $`\varepsilon` be the sign of $`m` on $`S`.
Then $`\varepsilon m > 0` on $`S`, $`\varepsilon m < 0` on $`B = S^{-1}` and $`m = 0` on $`N`.

In Lean the set $`B` is `TamePair.L` ("large"), and $`O` is built from its carrier:

{docstring MilnorAlgDep.TamePair.valuationSubring}

{docstring MilnorAlgDep.TamePair.valuation_eq_one_iff}

{docstring MilnorAlgDep.TamePair.exists_sign}

{docstring MilnorAlgDep.TamePair.valuation_lt_one_iff_pos}

The bundled form, with the description of the rational values by the valuation (which the blueprint
does not need):

{docstring MilnorAlgDep.TamePair.exists_sign_valuation}

The steps of the proof are {name}`TamePair.mul_mem_S` (4), {name}`TamePair.mul_one_add_mem_S` (5),
{name}`TamePair.m_one_add_add_of_mem_S` (6), {name}`TamePair.mul_mem_U_of_mem_S`,
{name}`TamePair.inv_mem_U_of_notMem_U` and {name}`TamePair.one_add_mem_Ocarrier_of_mem_U`; part
(b) is {name}`TamePair.algebraicIndependent_of_mem_S`, {name}`TamePair.m_pos_iff_of_mem_S`,
{name}`TamePair.valuation_eq_one_iff` and {name}`TamePair.exists_sign`.
The formalization also proves that $`u` vanishes on $`1 + \mathfrak m_O` under the hypothesis of
(b) ({name}`TamePair.u_one_add_of_valuation_lt_one`); this is not needed here.

# Constants are mapped to constants
%%%
tag := "ss:curvesconst"
%%%

:::lem "9.13" (tag := "lem:numbers")
Let $`z` be an element of a field of characteristic $`0` such that $`(1-z)/(1+z)` and
$`(1-z^2)/(1+z^2)` are roots of unity.
Then $`z = 0`.
:::

_Proof._
Let $`w = (1-z)/(1+z)`.
Then $`w \neq -1`, as $`2 \neq 0`, so $`z = (1-w)/(1+w)` is algebraic over $`\QQ`.
In a complex embedding of $`\QQ(z)`, $`|1-z| = |1+z|` and $`|1-z^2| = |1+z^2|`, so $`z` and
$`z^2` have real part $`0`; writing $`z = bi`, this gives $`-b^2 = 0` and $`z = 0`.

{docstring MilnorAlgDep.Kronecker.eq_zero_of_div_pow_eq_one}

In the following proposition, $`(L, l)` carries curve data, $`K` is a field of characteristic
$`0`, $`\psi \colon K^\times \to L^\times` is tame-compatible and torsion-injective on $`K`, and
$`M_0 = \psi^{-1}(l^\times) \cup \{0\}` ({name}`Kronecker.InConst`).

:::prop "9.14" (title := "Constants") (tag := "prop:constants")
* *(a)* $`M_0` contains the roots of unity.
  If $`z \in M_0 \sm \{0\}` is not a root of unity, then $`1 - z \in M_0`.
* *(b)* If $`F \subset M_0` is a subfield, then $`M_0` contains every element of $`K` algebraic
  over $`F`.
* *(c)* If $`M_0` contains a non-zero element which is not a root of unity, then $`M_0` is a
  subfield of $`K`, algebraically closed in $`K`, which contains every element algebraic over
  $`\QQ`.
* *(d)* Let $`K` carry curve data with constants $`k`, and assume
  $`\psi(K^\times) \not\subset l^\times`.
  If $`k` is algebraic over $`\QQ` and $`M_0` contains a non-zero element which is not a root of
  unity, or if $`\psi(k^\times) \subset l^\times`, then $`\psi^{-1}(l^\times) = k^\times`.
:::

_Proof._
(a) If $`\zeta` is a root of unity, then $`\psi(\zeta)` has finite order, so
$`\ord_P \psi(\zeta) = 0` for all $`P`, and $`\psi(\zeta) \in l` by (C1).
Let $`z \in M_0 \sm \{0\}` be no root of unity, $`c = \psi(z) \in l^\times`, $`P` a point and
$`n = \ord_P \psi(1-z)`.
As $`\ord_P c = 0`, tame compatibility says $`c^n \equiv 1` at $`P`; since $`c^n` is a
constant, $`c^n = 1`, so $`\psi(z^n) = 1` and $`n = 0`.
Thus $`\ord_P \psi(1-z) = 0` for all $`P`, and $`\psi(1-z) \in l` by (C1).

(b) Let $`x \in K^\times` be algebraic over $`F`, and $`P` a point of $`L`.
By {cref "lem:tamepairpoint"}[], $`(\ord_P \circ \psi, [\psi(\cdot)])` is a tame pair for
$`F \subset K`; let $`O` be its valuation ring ({cref "thm:places"}[] (a)).
It contains $`F` and is integrally closed, so it contains $`x` and $`x^{-1}`, and
$`\ord_P \psi(x) = 0`.
As $`P` is arbitrary, $`\psi(x) \in l`.

(c) Note that $`M_0 \sm \{0\}` is a subgroup of $`K^\times`.
Let $`y \in M_0 \sm \{0\}` be no root of unity.
By (a) applied to $`y` and $`-y`, the elements $`1 - y`, $`1 + y` and $`w_y = (1-y)/(1+y)` lie in
$`M_0 \sm \{0\}`.
If $`w_y` is not a root of unity, then $`1 - w_y = 2y/(1+y) \in M_0` by (a), hence
$`2 \in M_0`.
By {cref "lem:numbers"}[], applied to a non-zero $`z \in M_0` which is no root of unity,
$`w_z` or $`w_{z^2}` is not a root of unity; so $`2 \in M_0`.
If an integer $`n \geq 2` lies in $`M_0`, then so does $`1 + n = 1 - (-n)` by (a).
Hence $`\QQ \subset M_0`, and by (b) $`M_0` contains every element algebraic over $`\QQ`, in
particular $`1 - \zeta` for every root of unity $`\zeta \neq 1`.
Now let $`x, y \in M_0 \sm \{0\}` with $`x + y \neq 0`, and $`w = -y/x \neq 1`.
Then $`1 - w \in M_0`, by (a) if $`w` is not a root of unity and by the previous sentence
otherwise, and $`x + y = x(1-w) \in M_0`.
So $`M_0` is a subfield; it is algebraically closed in $`K` by (b).

(d) In the first case $`k \subset M_0` by (c).
In the second case $`k \subset M_0` by assumption, and $`1 - \zeta \in k \subset M_0` for every
root of unity $`\zeta \neq 1`, since $`k` is algebraically closed in $`K`; the argument at the
end of (c) and (b) show that $`M_0` is a subfield, algebraically closed in $`K`.
In both cases, if $`M_0` contained some $`x \notin k`, then $`x` would be transcendental over
$`k`; since no two elements of $`K` are algebraically independent over $`k`, every element of
$`K` would be algebraic over $`k(x) \subset M_0`, so $`M_0 = K` by (b), contrary to
$`\psi(K^\times) \not\subset l^\times`.
So $`M_0 = k`.

{docstring MilnorAlgDep.Kronecker.InConst.one_sub}

{docstring MilnorAlgDep.Kronecker.InConst.of_isAlgebraic}

{docstring MilnorAlgDep.Kronecker.constSubfield}

{docstring MilnorAlgDep.Kronecker.map_mem_iff_mem}

{docstring MilnorAlgDep.Kronecker.map_mem_iff_mem_of_le}

The remaining parts are {name}`Kronecker.inConst_of_pow_eq_one`,
{name}`Kronecker.inConst_two`, {name}`Kronecker.InConst.of_isAlgebraic_rat` and
{name}`Kronecker.mem_constSubfield_of_isAlgebraic`.
Part (b) at a single point is {name}`Kronecker.ord_map_eq_zero_of_isAlgebraic`.

:::cor "9.15" (title := "Constants are mapped to constants") (tag := "cor:T1")
Let $`(K, k)` and $`(L, l)` be fields of characteristic $`0` with curve data, $`k` algebraic
over $`\QQ`, and $`\psi \colon K^\times \to L^\times` a tame-compatible group isomorphism.
Then $`\psi(k^\times) = l^\times`.
:::

_Proof._
$`\psi` is injective.
A uniformizer at a point of $`L` is not a constant, so $`\psi(K^\times) \not\subset l^\times` as
$`\psi` is onto.
The element $`z = \psi^{-1}(2)` is not a root of unity, since $`2^N \neq 1` for $`N \geq 1`, and
$`\psi(z) = 2 \in l^\times`.
By {cref "prop:constants"}[] (d), $`\psi^{-1}(l^\times) = k^\times`, and
$`\psi(k^\times) = l^\times` as $`\psi` is onto.

{cref "cor:T1"}[] has no separate Lean declaration: this argument is the first half of the proof
of {name}`Kronecker.exists_ringEquiv_of_isAlgebraic`, which applies
{name}`Kronecker.map_mem_iff_mem` to $`z = \psi^{-1}(2)`.

# The correspondence of points
%%%
tag := "ss:curvespoints"
%%%

:::lem "9.16" (title := "Principal units") (tag := "lem:oneunits")
Let $`(K, k)` carry curve data, $`2 \neq 0` in $`K`, and $`Q` a point.
Every $`w \in 1 + \mathfrak m_Q` is a product $`(1 - z_1)(1 - z_2)` with
$`\ord_Q z_1 = \ord_Q z_2 = 1`.
:::

_Proof._
Let $`y = 1 - w \in \mathfrak m_Q` and $`\ord_Q \varpi = 1`.
If $`\ord_Q(y - \varpi) = 1` put $`z_1 = \varpi`; otherwise $`\ord_Q(y - \varpi) \geq 2`, and
$`z_1 = -\varpi` satisfies $`\ord_Q(y - z_1) = \ord_Q((y - \varpi) + 2\varpi) = 1`.
Then $`w = (1 - z_1)(1 - z_2)` with $`z_2 = (y - z_1)/(1 - z_1)`, and $`\ord_Q z_2 = 1`.

{docstring MilnorAlgDep.Kronecker.CurveData.exists_eq_one_sub_mul_one_sub}

:::lem "9.17" (title := "The point under a point") (tag := "lem:pointunder")
Let $`(K, k)` and $`(L, l)` carry curve data, $`\chr K = 0`, and let
$`\psi \colon K^\times \to L^\times` be tame-compatible and torsion-injective, with
$`\psi(k^\times) \subset l^\times`.
Let $`P` be a point of $`L` such that $`\ord_P \circ \psi \neq 0`.
Then there are a point $`Q` of $`K` and an integer $`r \neq 0` with
$`\ord_P \psi(x) = r \ord_Q x` for all $`x \in K^\times`.
:::

_Proof._
By {cref "lem:tamepairpoint"}[], $`m = \ord_P \circ \psi` and $`u = [\psi(\cdot)]` form a tame
pair for $`k \subset K`, with $`m \neq 0`.
By {cref "thm:places"}[] (b) its valuation ring $`O` is not $`K`, contains $`k`, has unit group
$`\ker m`, and there is a sign $`\varepsilon` with $`\varepsilon m > 0` exactly on
$`\mathfrak m_O \sm \{0\}`.
The values of $`m` form a subgroup of $`\ZZ`; choose $`x_0` with $`\varepsilon m(x_0) > 0` such
that every value of $`m` is a multiple of $`m(x_0)`.
For $`x \in K^\times` with $`m(x) = n\,m(x_0)`, the element $`x/x_0^n` lies in
$`\ker m = O^\times`; so the value group of $`O` is cyclic, generated by the value of $`x_0`, and
$`O = O_Q` for a point $`Q` by (C2).
Then $`\ord_Q x = n \ord_Q x_0`.
As $`x_0 \in \mathfrak m_Q`, applying this to a uniformizer at $`Q` gives $`\ord_Q x_0 = 1`.
Hence $`\ord_Q x = n` and $`\ord_P \psi(x) = m(x_0) \ord_Q x`, with $`r = m(x_0) \neq 0`.

{docstring MilnorAlgDep.Kronecker.exists_ord_map_eq_mul}

:::lem "9.18" (title := "Exactness") (tag := "lem:exact")
In the situation of {cref "lem:pointunder"}[], if $`r = \pm 1`, then
$`\psi(1 + \mathfrak m_Q) \subset 1 + \mathfrak m_P`.
:::

_Proof._
Let $`\ord_Q z = 1`.
Then $`\ord_P \psi(z) = r` and $`\ord_P \psi(1-z) = r \ord_Q(1-z) = 0`, so
$`\psi(1-z)^r \equiv 1` at $`P` by {cref "lem:tamecons"}[] (a), and therefore
$`\psi(1-z) \equiv 1` because $`r = \pm 1`.
By {cref "lem:oneunits"}[] these elements $`1 - z` generate $`1 + \mathfrak m_Q`.

{docstring MilnorAlgDep.Kronecker.map_mem_oneUnits_of_ord_eq}

:::prop "9.19" (title := "Local correspondence") (tag := "prop:localcorr")
Let $`(K, k)` and $`(L, l)` be fields of characteristic $`0` with curve data, with sets of points
$`X` and $`Y`, and let $`\psi \colon K^\times \to L^\times` be a group isomorphism such that
$`\psi` and $`\psi^{-1}` are tame-compatible and $`\psi(k^\times) = l^\times`.
Then there are a bijection $`\pi \colon Y \to X` and signs $`r_P \in \{1, -1\}` such that, for
every $`P \in Y` and $`x \in K^\times`,

* *(i)* $`\ord_P \psi(x) = r_P \ord_{\pi(P)} x`;
* *(ii)* $`\psi(x) \equiv 1` at $`P` if and only if $`x \equiv 1` at $`\pi(P)`;
* *(iii)* if $`x \equiv c` at $`\pi(P)` for some $`c \in k^\times`, then
  $`\psi(x) \equiv \psi(c)` at $`P`.
:::

_Proof._
For every $`P`, $`\ord_P \circ \psi \neq 0` because $`\psi` is onto.
{cref "lem:pointunder"}[] gives $`\pi(P) \in X` and $`r_P \neq 0` with (i), and, applied to
$`\psi^{-1}`, $`\pi'(Q) \in Y` and $`r'_Q \neq 0` with
$`\ord_Q \psi^{-1}(y) = r'_Q \ord_{\pi'(Q)} y`.
Then
$$`\ord_Q x = r'_Q\, r_{\pi'(Q)} \ord_{\pi\pi'(Q)} x \qquad (x \in K^\times).`
If two points $`Q, Q_0` satisfy $`\ord_Q = t \ord_{Q_0}` for an integer $`t`, then $`t = \pm 1`
(evaluate at a uniformizer of $`Q`); $`t = -1` is impossible, since for $`\ord_{Q_0} x = 1` the
element $`1 + x` would have order $`0` at $`Q_0` and order $`-1` at $`Q`; and for $`t = 1` the
valuation rings agree, so $`Q = Q_0`.
Hence $`\pi\pi' = \mathrm{id}` and $`r'_Q r_{\pi'(Q)} = 1`; symmetrically
$`\pi'\pi = \mathrm{id}`, so $`\pi` is bijective and $`r_P = \pm 1`.
(ii) is {cref "lem:exact"}[] for $`\psi` at $`(P, \pi(P))` and for $`\psi^{-1}` at
$`(\pi(P), P)`.
For (iii) apply (ii) to $`x/c`: then $`\psi(x)/\psi(c) \equiv 1` at $`P`, and $`\psi(c)` is a
constant, hence a unit.

The output of the proposition is bundled as a structure:

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence}

{docstring MilnorAlgDep.Kronecker.exists_localCorrespondence}

The comparison of proportional valuations is {name}`Kronecker.CurveData.eq_of_ord_eq_mul`, and
(iii) is {name}`Kronecker.LocalCorrespondence.v_map_sub_lt_one`.

# All signs agree
%%%
tag := "ss:curvessigns"
%%%

:::lem "9.20" (tag := "lem:fibreone")
In the situation of {cref "prop:localcorr"}[], let $`x \in K^\times` with $`\psi(x) \neq 1`.
Then
$$`\sum_{P :\ x \equiv 1 \text{ at } \pi(P)} \deg P \ \leq\ \sum_P \deg P \cdot \max(-\ord_P \psi(x), 0).`
:::

_Proof._
Let $`g = \psi(x)`.
If $`x \equiv 1` at $`\pi(P)`, then $`g \equiv 1` at $`P`, so $`1 - g` vanishes at $`P`.
So the left side is at most $`\sum_P \deg P \cdot \max(\ord_P(1-g), 0)`, which equals
$`\sum_P \deg P \cdot \max(-\ord_P(1-g), 0)` by (C1) on $`L`.
Finally $`1 - g` and $`g` have the same poles, with the same orders.

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence.finsum_zero_le_finsum_pole}

:::prop "9.21" (title := "Signs") (tag := "prop:signs")
In the situation of {cref "prop:localcorr"}[], assume that the curve data on $`K` satisfy (C5).
Then all $`r_P` are equal.
:::

_Proof._
Suppose $`r_{P_+} = 1` and $`r_{P_-} = -1`, and put $`Q_\pm = \pi(P_\pm)`; then
$`Q_+ \neq Q_-`.
By (C5) there is $`f` whose only pole is $`Q_-`, whose zeros are simple, and which vanishes at
$`Q_+`; in particular $`f \notin k`.
By (C3), and since $`k` is infinite, there is $`e \in k^\times` such that $`f - e` has only
simple zeros.
Put $`g = f/e`.
Then $`g` and $`1 - g = -(f-e)/e` have only simple zeros, their only pole is $`Q_-`, and
$`\ord_{Q_+} g = 1`.

For $`P \in Y` let $`a(P) = \deg P` if $`1 - g` vanishes at $`\pi(P)` and $`a(P) = 0`
otherwise; let $`b(P) = \deg P` if $`g` vanishes at $`\pi(P)` and $`b(P) = 0` otherwise; and let
$`s(P) = 0` if $`r_P = 1` and $`s(P) = 1` if $`r_P = -1`.
Since $`\ord_P \psi(g) = r_P \ord_{\pi(P)} g`, the element $`\psi(g)` has no pole at $`P_-`, and
at $`P \neq P_-` it has a pole exactly when $`r_P = -1` and $`g` vanishes at $`\pi(P)`, of order
$`1`.
So $`\deg P \cdot \max(-\ord_P \psi(g), 0) = s(P)b(P)` for all $`P`.
Moreover $`\psi(g) \neq 1`, as $`\ord_{P_+} \psi(g) = 1`; and $`g \equiv 1` at $`\pi(P)` means
that $`1 - g` vanishes there.
{cref "lem:fibreone"}[] for $`x = g` gives $`\sum_P a(P) \leq \sum_P s(P)b(P)`.
In the same way, {cref "lem:fibreone"}[] for $`x = 1 - g` (with
$`\ord_{P_-} \psi(1-g) > 0`, so $`\psi(1-g) \neq 1`) gives
$`\sum_P b(P) \leq \sum_P s(P)a(P)`.
Adding,
$$`\sum_P (1 - s(P))\bigl(a(P) + b(P)\bigr) \leq 0.`
All terms are $`\geq 0`, and the term at $`P_+` is $`\deg P_+ > 0`.
This contradiction proves the claim.

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence.r_eq_r}

# Additivity
%%%
tag := "ss:curvesadd"
%%%

In this section $`(K, k)` and $`(L, l)` are fields of characteristic $`0` with curve data,
$`\psi \colon K^\times \to L^\times` is a group isomorphism with $`\psi(k^\times) = l^\times`,
and $`\pi \colon Y \to X` is a bijection satisfying (i)–(iii) of {cref "prop:localcorr"}[] with
$`r_P = 1` for all $`P`, so that $`\ord_P \psi(x) = \ord_{\pi(P)} x`.
Tame compatibility is not used.
We extend $`\psi` to $`K` by $`\psi(0) = 0` ({name}`Kronecker.ext0`); recall $`\psi(-1) = -1`
({cref "lem:degone"}[] (b)).

:::lem "9.22" (title := "Generic additivity") (tag := "lem:genadd")
* *(a)* If $`f \in K \sm k` and $`1 - f` has only simple zeros, then
  $`\psi(1 - f) = 1 - \psi(f)`.
* *(b)* If $`t \in K \sm k`, $`e \in k^\times`, and $`t - e` has only simple zeros, then
  $`\psi(t - e) = \psi(t) - \psi(e)`.
:::

_Proof._
(a) Let $`g = \psi(f)`, $`h = \psi(1-f)` and $`y = h/(1-g)`; note $`g \neq 1`.
We claim that $`\ord_P y \leq 0` for every $`P`.
Let $`Q = \pi(P)`.
If $`\ord_Q f < 0`, then $`\ord_P(1-g) = \ord_P g = \ord_Q f = \ord_Q(1-f) = \ord_P h`.
If $`\ord_Q f > 0`, then $`\ord_P h = \ord_Q(1-f) = 0` and $`\ord_P(1-g) = 0`.
If $`\ord_Q f = 0` and $`f \not\equiv 1` at $`Q`, then $`\ord_P h = 0` and
$`\ord_P(1-g) \geq 0`.
If $`\ord_Q f = 0` and $`f \equiv 1` at $`Q`, then $`\ord_Q(1-f) = 1` because the zeros of
$`1 - f` are simple, so $`\ord_P h = 1`; and $`g \equiv 1` at $`P` by
{cref "prop:localcorr"}[] (ii), so $`\ord_P(1-g) \geq 1`.
By (C1) on $`L`, $`\ord_P y = 0` for all $`P`, and $`y` is a constant.
Now $`f` has a zero $`Q_0`; at $`P_0 = \pi^{-1}(Q_0)` we have $`1 - f \equiv 1`, so
$`h \equiv 1`, and $`g \equiv 0`, so $`1 - g \equiv 1`.
Hence $`y \equiv 1` at $`P_0`, and $`y = 1`.
(b) Apply (a) to $`f = t/e`, for which $`1 - f = -(t-e)/e`: then
$`\psi(t - e) = \psi(-e)\,\psi(1 - t/e) = -\psi(e)\bigl(1 - \psi(t)/\psi(e)\bigr)`.

The argument of (a) only uses (i), (ii), (C1) on $`L` and the existence of a zero of $`f`; it is
proved in that generality, for arbitrary families of valuations, in `Kronecker/Additivity.lean`:

{docstring MilnorAlgDep.Kronecker.coe_map_one_sub_of_fibre}

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence.ext0_one_sub}

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence.ext0_sub_of_simple}

:::lem "9.23" (title := "The constants") (tag := "lem:constadd")
$`\psi(e_2 - e_1) = \psi(e_2) - \psi(e_1)` for all $`e_1, e_2 \in k`.
So $`\psi` restricts to a field isomorphism $`k \to l`.
:::

_Proof._
We may assume $`e_1 \neq e_2` and $`e_1, e_2 \neq 0`, since $`\psi(-e) = -\psi(e)`.
Let $`Q` be a point and $`t_0` a uniformizer at $`Q`; then $`t_0 \notin k`.
By (C3), and since $`k` is infinite, there is $`c \in k^\times` such that
$`t_0 - (e_1 - e_2)/c` has only simple zeros.
Put $`t = e_2 + ct_0 \notin k`.
Then $`t - e_1 = c\bigl(t_0 - (e_1 - e_2)/c\bigr)` has only simple zeros, and
{cref "lem:genadd"}[] (b) gives $`\psi(t - e_1) = \psi(t) - \psi(e_1)`.
Let $`P = \pi^{-1}(Q)`.
Since $`t \equiv e_2` and $`t - e_1 \equiv e_2 - e_1` at $`Q`, {cref "prop:localcorr"}[] (iii)
gives $`\psi(t) \equiv \psi(e_2)` and $`\psi(t - e_1) \equiv \psi(e_2 - e_1)` at $`P`.
Hence $`\psi(e_2 - e_1) \equiv \psi(e_2) - \psi(e_1)` at $`P`, and both sides are constants, so
they are equal.

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence.ext0_sub_of_mem}

:::lem "9.24" (title := "A Möbius substitution") (tag := "lem:moebius")
$`\psi(t - e) = \psi(t) - \psi(e)` for all $`t \in K \sm k` and $`e \in k`.
:::

_Proof._
Let $`e \neq 0` and $`t' = 1/(t - e) \notin k`.
For $`e' \in k^\times` put $`e'' = e + 1/e'`; then
$$`t' - e' = -e'\, \frac{t - e''}{t - e}.`
By (C3), applied to $`t` and to $`t'`, and since $`e' \mapsto e''` is injective, we can choose
$`e' \in k^\times` with $`e' \neq -1/e` (so $`e'' \neq 0`) such that $`t' - e'` and
$`t - e''` have only simple zeros.
{cref "lem:genadd"}[] (b) for $`(t', e')` and $`(t, e'')`, and {cref "lem:constadd"}[]
($`\psi(e'') = \psi(e) + \psi(e')^{-1}`), give
$$`\frac{1}{\psi(t-e)} - \psi(e') = \psi(t' - e') = -\psi(e')\, \frac{\psi(t) - \psi(e) - \psi(e')^{-1}}{\psi(t-e)}.`
Multiplying by $`\psi(t - e)` gives $`\psi(e')\bigl(\psi(t-e) - \psi(t) + \psi(e)\bigr) = 0`.

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence.ext0_sub_of_notMem}

:::prop "9.25" (title := "The field isomorphism") (tag := "prop:fieldiso")
In the situation of {cref "prop:localcorr"}[], assume that the curve data on $`K` satisfy (C5).
Then there is a field isomorphism $`\tau \colon K \to L` with $`\psi = \tau` on $`K^\times`, or
$`\psi = \tau^{-1}` (that is, $`\psi(x) = \tau(x)^{-1}`) on $`K^\times`.
:::

_Proof._
By {cref "prop:signs"}[] all $`r_P` are equal.
If they are all $`-1`, replace $`\psi` by $`x \mapsto \psi(x)^{-1}`; this is again a group
isomorphism mapping $`k^\times` onto $`l^\times`, and it satisfies (i)–(iii) of
{cref "prop:localcorr"}[] with the same $`\pi` and the signs $`-r_P`
({name}`Kronecker.LocalCorrespondence.inv`).
So assume $`r_P = 1` for all $`P`.
For $`t \neq 0, -1` we have $`\psi(1 + t) = 1 + \psi(t)`: by {cref "lem:constadd"}[] if
$`t \in k`, and by {cref "lem:moebius"}[] with $`e = -1` if $`t \notin k`.
Then $`\psi(x + y) = \psi(x)\,\psi(1 + y/x) = \psi(x) + \psi(y)` for $`x \neq 0`,
$`x + y \neq 0`, and the remaining cases are trivial.
So $`\psi`, extended by $`\psi(0) = 0`, is a bijective ring homomorphism.

{cref "prop:fieldiso"}[] has no separate Lean declaration: it is the proof of
{name}`Kronecker.exists_ringEquiv_of_map_mem_iff` (see {cref "thm:curvesabstract"}[]), which reduces to
the case $`r_P = 1`:

{docstring MilnorAlgDep.Kronecker.LocalCorrespondence.exists_ringEquiv}

The last step is {name}`Kronecker.exists_ringHom_of_forall_isGood` in `Kronecker/Additivity.lean`.
That file also records why the more obvious route, deriving $`\psi(1 + t) = 1 + \psi(t)` for all
$`t` from three applications of {cref "lem:genadd"}[], does not work for function fields (see the
docstring of {name}`Kronecker.isGood_of_forall_exists`); {cref "lem:constadd"}[] and
{cref "lem:moebius"}[] replace it.

_Proof of {cref "thm:curvesabstract"}[]._
If $`k` is algebraic over $`\QQ`, then $`\psi(k^\times) = l^\times` by {cref "cor:T1"}[].
So {cref "prop:localcorr"}[] applies, and {cref "prop:fieldiso"}[] gives $`\tau`.
Let $`\varphi` be an isomorphism of graded rings.
By {cref "lem:degone"}[] and {cref "lem:inttame"}[], its degree-one part $`\psi` is a group
isomorphism and $`\psi`, $`\psi^{-1}` are tame-compatible.
So $`\psi = \tau` or $`\psi = \tau^{-1}` on $`K^\times`, and $`\varphi = \tau_*` or
$`\varphi = (-1)^{\deg} \circ \tau_*` by {cref "lem:degone"}[] (a), (c).
If $`\varphi` is also $`\tau'_*` or $`(-1)^{\deg} \circ \tau'_*`, the degree-one parts show that
$`\tau = \tau'`, or that $`\tau(x)\tau'(x) = 1` for all $`x \in K^\times`; the latter is
impossible because $`\tau(2)\tau'(2) = 4`.

In Lean, {name}`Kronecker.exists_ringEquiv_of_map_mem_iff` combines
{name}`Kronecker.exists_localCorrespondence`, {name}`Kronecker.LocalCorrespondence.r_eq_r` and
{name}`Kronecker.LocalCorrespondence.exists_ringEquiv`, and the passage to graded rings is
{name}`MilnorK.exists_ringEquiv_eq_mapEquiv_of_isGraded`.

# Curve data for function fields
%%%
tag := "ss:curvesff"
%%%

Let $`k` be a field of characteristic $`0` and $`F` a function field of one variable over $`k`,
and assume first that $`k` is algebraically closed in $`F`.
The _places_ of $`F|k` are the discrete valuations of $`F` which vanish on $`k^\times`
(Tau Ceti's `TauCeti.Place k F`); the degree of a place $`P` is $`\deg P = [\kappa(P) : k]`.
We use the following standard facts, all of which are proved in Tau Ceti's function field
library (which follows Stichtenoth, _Algebraic Function Fields and Codes_, 2nd edition,
Springer, 2009): every non-zero $`f \in F` has finitely many zeros and poles, and
$`\sum_P \deg P \cdot \ord_P f = 0`; an element without zeros and poles is algebraic over $`k`;
every valuation ring $`O` with $`k \subset O \subsetneq F` is the valuation ring of a place;
$`F` is finite and separable over $`k(t)` for every $`t \in F \sm k`, and only finitely many
places of $`F` are ramified over $`k(t)`; and Riemann's theorem: if $`\ell(D)` denotes the
dimension of the Riemann–Roch space
$`\mathcal L(D) = \{f \in F^\times : \operatorname{div} f + D \geq 0\} \cup \{0\}` of a divisor
$`D`, there are an integer $`g \geq 0` (the genus) and an integer $`c` with
$`\ell(D) = \deg D + 1 - g` whenever $`\deg D \geq c`; moreover $`\ell(E) \leq \deg E + 1`
whenever $`\mathcal L(E) \neq 0`.

:::prop "9.26" (title := "Function fields carry curve data") (tag := "prop:ffcurvedata")
The places of $`F|k`, with their degrees, are curve data on $`(F, k)`, and these curve data
satisfy (C5).
:::

_Proof._
There are places (every $`t \notin k` has a zero), distinct places have distinct valuation
rings, and $`\trdeg(F|k) = 1`.
(C1) holds because an element without zeros and poles is algebraic over $`k`, hence lies in
$`k`; this is where we use that $`k` is algebraically closed in $`F`.
(C2) is the statement about valuation rings (the value group need not be assumed cyclic).
(C3): let $`t \notin k`; it is transcendental over $`k`.
Let $`T` be the finite set of places $`Q` with $`\ord_Q t \geq 0` which are ramified over
$`k(t)`, that is, at which no element $`q(t)`, $`q \in k[X]` irreducible, has order $`1`.
If $`\ord_Q(t - e) \geq 2` for some $`e \in k`, then $`Q \in T`: we have $`\ord_Q t \geq 0`; for
irreducible $`q` with $`q(e) \neq 0` the element $`q(t) \equiv q(e)` is a unit at $`Q`, and if
$`q(e) = 0` then $`q(t)` is a constant multiple of $`t - e`.
Since $`t` is congruent at $`Q` to at most one constant, each $`Q \in T` accounts for at most
one $`e`.
(C5) is {cref "lem:lemmaR"}[].

{docstring MilnorAlgDep.Kronecker.functionFieldCurveData}

The axioms are {name}`Kronecker.FunctionFieldCurve.finite_mulSupport_valuation`,
{name}`Kronecker.FunctionFieldCurve.finprod_valuation_pow_degree`,
{name}`Kronecker.FunctionFieldCurve.mem_constants_of_forall_valuation_eq_one` (C1),
{name}`Kronecker.FunctionFieldCurve.exists_integers_eq` (C2),
{name}`Kronecker.FunctionFieldCurve.not_algebraicIndependent` and

{docstring MilnorAlgDep.Kronecker.FunctionFieldCurve.finite_setOf_exists_valuation_sub_lt}

:::lem "9.27" (tag := "lem:lemmaR")
For two places $`Q_1 \neq Q_2` of $`F|k` there is $`f \in F^\times` whose only pole is $`Q_1`,
whose zeros are all simple, and which vanishes at $`Q_2`.
:::

_Proof._
_Step 1._
Let $`c \geq 0` be as in Riemann's theorem.
If $`\deg D \geq c + g + 1`, then $`\mathcal L(D - R) \neq \mathcal L(D)` for every place $`R`.
Indeed $`\ell(D) = \deg D + 1 - g \geq c + 2`.
If $`\deg(D - R) \geq c`, then $`\ell(D - R) = \ell(D) - \deg R`.
Otherwise either $`\mathcal L(D - R) = 0`, or $`\ell(D - R) \leq \deg(D - R) + 1 \leq c < \ell(D)`.

_Step 2._
Since $`k` is infinite, a finite-dimensional vector space over $`k` is not a union of finitely
many proper subspaces.

_Step 3._
Let $`D = nQ_1 - Q_2` with $`n` so large that $`\deg D \geq c + g + 1` and
$`n \deg Q_1 > \deg Q_2`.
By Steps 1 and 2 there is $`f_1 \in \mathcal L(D)` outside
$`\mathcal L(D - Q_1) \cup \mathcal L(D - Q_2)`: so $`\ord_{Q_1} f_1 = -n`,
$`\ord_{Q_2} f_1 = 1`, and $`\ord_R f_1 \geq 0` for $`R \neq Q_1, Q_2`.
By the product formula and $`n \deg Q_1 > \deg Q_2`, $`f_1` has a zero
$`R_0 \notin \{Q_1, Q_2\}`.
Again by Steps 1 and 2 there is $`f_2 \in \mathcal L(D)` outside $`\mathcal L(D - R)` for
$`R = Q_1, Q_2` and for the finitely many zeros $`R` of $`f_1`; so $`f_2` has the same orders as
$`f_1` at $`Q_1` and $`Q_2`, and is a unit at the zeros of $`f_1` other than $`Q_2`.

_Step 4._
The function $`\phi = f_1/f_2` vanishes at $`R_0`, so it is not constant; it is a unit at $`Q_1`
and $`Q_2`.
By (C3), and since $`\phi` is congruent to at most one constant at each place, there is
$`e \in k^\times` such that $`\phi - e` has no zero of order $`\geq 2` and does not vanish at
$`Q_1` or $`Q_2`.
Put $`f = f_1 - ef_2 = f_2(\phi - e)`.
Then $`\ord_{Q_1} f = -n`, $`\ord_{Q_2} f = 1`, and $`f \in \mathcal L(D)` has no other poles.
Let $`R \neq Q_1, Q_2` be a zero of $`f`.
If $`f_1` vanishes at $`R`, then $`f_2` is a unit at $`R` and $`\ord_R f = \ord_R(\phi - e) = 1`.
If $`f_1` is a unit at $`R`, then $`f_2` cannot vanish at $`R` (otherwise $`\phi - e` would have
a pole at $`R` of order $`\ord_R f_2`, and $`\ord_R f = 0`), so again
$`\ord_R f = \ord_R(\phi - e) = 1`.

{docstring MilnorAlgDep.Kronecker.FunctionFieldCurve.exists_ord_c5}

The steps are {name}`Kronecker.FunctionFieldCurve.exists_forall_dim_sub_ofPoint_lt`,
{name}`Kronecker.FunctionFieldCurve.exists_mem_riemannRochSpace_forall_notMem`,
{name}`Kronecker.FunctionFieldCurve.exists_pair` and
{name}`Kronecker.FunctionFieldCurve.exists_ord_c5_of_pair`; Riemann's theorem is Tau Ceti's
`TauCeti.exists_forall_dim_eq_degree_add_one_sub_genus`.
Only this weak form of the Riemann–Roch theorem is used, no canonical divisor.
As curve data: {name}`Kronecker.functionFieldCurveData_c5`.

_Proof of {cref "thm:curves"}[]._
Let $`\tilde k` be the algebraic closure of $`k` in $`F`.
It is algebraic over $`\QQ`, it is algebraically closed in $`F`, and $`F` is a function field
of one variable over $`\tilde k`.
The same holds for the algebraic closure of $`k'` in $`F'`.
By {cref "prop:ffcurvedata"}[], {cref "thm:curvesabstract"}[] applies.

In Lean, {name}`MilnorK.exists_eq_mapEquiv_functionField` is the case where $`k` and $`k'` are
algebraically closed in $`F` and $`F'`, and the primed version passes to the algebraic closures
with Tau Ceti's `TauCeti.IsFunctionField.algebraicClosure` and
{name}`Kronecker.FunctionFieldCurve.isAlgebraic_algebraicClosure`.
The intermediate form for tame-compatible group isomorphisms is

{docstring MilnorAlgDep.Kronecker.exists_ringEquiv_functionField}

:::rmk "9.28" (title := "Rational function fields") (tag := "rem:ratfunc")
For $`F = k(t)` the curve data and (C5) can be written down directly: by Ostrowski's theorem the
places are those of the irreducible polynomials and the place at infinity; for (C3), a multiple
zero of $`p - eq` ($`t = p/q` in lowest terms) at an irreducible polynomial $`r` makes $`r`
divide the Wronskian $`pq' - p'q \neq 0`; and the functions required by (C5) are written down
using products of distinct linear polynomials.
The formalization proves the case of rational function fields in this elementary way as well.
:::

{docstring MilnorAlgDep.Kronecker.ratFuncCurveData}

{docstring MilnorAlgDep.MilnorK.exists_eq_mapEquiv_ratFunc}

# Remarks
%%%
tag := "ss:curvesremarks"
%%%

:::rmk "9.29" (title := "What is not covered") (tag := "rem:notcovered")
* *(1)* _Rational coefficients._
  For isomorphisms of graded $`\QQ`-algebras $`\Kr_*(F) \to \Kr_*(F')` the expected conclusion
  is $`\varphi = r^{\deg} \circ \tau_*`; this is not proved here.
  The proof above uses in an essential way that $`\psi` takes values in $`L^\times` and not in
  $`L^\times \otimes \QQ`: to extend $`\psi` by $`0 \mapsto 0`, to compare residues exactly
  ({cref "lem:exact"}[], which needs $`r_P = \pm 1`), and in {cref "prop:constants"}[].
  {cref "thm:places"}[] is already a statement about tame pairs with values in an arbitrary
  $`\QQ`-vector space.
  Further ingredients of an approach with rational coefficients are formally verified, but they
  are not used here: Tate's theorem that $`\QQ \otimes K_2(\QQ) = 0`; Lang's theorem on torsion
  points of curves in $`\GG_m^2`; a rigidity statement for maps from a field of characteristic
  $`0` to a field embeddable into $`\mathbb C` which are additive and multiplicative up to roots
  of unity; and a theorem of Kaplansky (an extension $`E \supset F` of fields of characteristic
  $`0` in which every non-zero element has a non-zero power in $`F` is trivial).
* *(2)* _Homomorphisms which are not isomorphisms._
  The proof uses $`\psi^{-1}`: its tame compatibility, the bijection of points and the signs
  $`r_P = \pm 1`.
* *(3)* _Other fields._
  Fields which are not function fields of one variable over their constants, for instance fields
  which are not finitely generated over them, such as an algebraic closure of $`\QQ(t)`; and
  fields of positive characteristic.
* *(4)* _Constants not algebraic over_ $`\QQ`.
  If $`k` is not algebraic over $`\QQ`, for instance $`k = \mathbb C`, {cref "thm:curvesabstract"}[]
  still applies to every $`\varphi` whose degree-one part maps $`k^\times` onto $`l^\times`, but
  without this hypothesis nothing is proved here.
  Function fields over such constant fields contain two elements algebraically independent over
  $`\QQ`, so {cref "thm:D"}[] and {cref "rem:twist"}[] apply to them.
:::

The formal statements behind (1), which belong to the working notes on the rational version (on
the branch `kronecker` of the repository) and not to the blueprint:

{docstring MilnorAlgDep.MilnorKQ.symbol_rat_eq_zero}

{docstring MilnorAlgDep.Lang.lang_torsion_points}

{docstring MilnorAlgDep.exists_ringHom_of_rootsOfUnity}

{docstring MilnorAlgDep.subfield_eq_top_of_forall_pow_mem}

:::rmk "9.30" (title := "The integral form of Theorem D, and twists") (tag := "rem:twist")
Let $`K` and $`L` be fields each of which contains two elements algebraically independent over
the prime field, and $`\varphi \colon \KM_*(K) \to \KM_*(L)` an isomorphism of graded rings.
{cref "thm:D"}[], applied to $`\QQ \otimes \varphi`, gives a field isomorphism
$`\tau \colon K^i \to L^i` and $`r \in \QQ^\times` such that $`\varphi` and
$`r^{\deg} \circ \tau_*` agree after passing to $`\Kr_*(L^i)`.
If moreover $`L^\times/\mu(L)` is not $`\ell`-divisible for any prime $`\ell` different from the
characteristic, then $`\varphi\{x\} = \{\zeta(x)\,\tau_0(x)^\varepsilon\}` for a field isomorphism
$`\tau_0 \colon K \to L`, a sign $`\varepsilon = \pm 1`, and a homomorphism
$`\zeta \colon K^\times \to L^\times` with values in the roots of unity.
Both statements are formally verified.
The twist $`\zeta` cannot be removed in general.
Let $`K` be a field with $`2 \neq 0`, containing an element transcendental over the prime field,
with a valuation ring $`A` such that every element of $`1 + \mathfrak m_A` is a square, and let
$`\chi \colon K^\times \to \{\pm 1\}` be a non-trivial character which is trivial on
$`A^\times`.
Then $`x \mapsto \chi(x)x` extends to a graded ring automorphism of $`\KM_*(K)` which is not of
the form $`(\pm 1)^{\deg} \circ \tau_*` for any field automorphism $`\tau` (this is also formally
verified).
Examples are $`K = \QQ_p` for odd $`p` and $`K = k((t))` with $`\chr k \neq 2`, with
$`\chi = (-1)^v` for the discrete valuation $`v`; that these fields satisfy the hypotheses is
standard and not formalized.
{cref "thm:curves"}[] shows that no such twist exists for function fields of curves over fields
algebraic over $`\QQ`, which have many discrete valuations: the proof uses the tame symbols at
all of them.
:::

{docstring MilnorAlgDep.MilnorK.integralTheoremD}

{docstring MilnorAlgDep.MilnorK.integralTheoremD_sharp}

{docstring MilnorAlgDep.MilnorK.exists_twisted_ringEquiv}

:::rmk "9.31" (title := "On the formalization") (tag := "rem:curvesformal")
The numbered results of this chapter are formalized in the directory `MilnorAlgDep/Kronecker` of
the repository, with no `sorry`; {cref "thm:curves"}[] and {cref "thm:curvesabstract"}[] depend only
on the standard axioms.
The formal proofs follow the order of this chapter.
{cref "cor:T1"}[] and {cref "prop:fieldiso"}[] have no separate Lean declaration: they are proved
inside {name}`Kronecker.exists_ringEquiv_of_isAlgebraic` and
{name}`Kronecker.exists_ringEquiv_of_map_mem_iff` respectively (the case $`r_P = 1` of the latter
is {name}`Kronecker.LocalCorrespondence.exists_ringEquiv`).
The facts about function fields used in {cref "ss:curvesff"}[] (places, the product
formula, the classification of valuation rings, Riemann's theorem and the different) are taken
from the Tau Ceti library, which the project uses as a dependency.
The motivating no-go statement of {cref "ss:curvesmotivation"}[] and the results
listed in {cref "rem:notcovered"}[] (1) and {cref "rem:twist"}[] are formalized as well, the latter
in `MilnorAlgDep/Milnor/Integral`.
:::

The Lean docstrings cite the statements of this chapter as "Blueprint Lemma 9.18" and so on, and
the two `README.md` files in `Kronecker/Integral/` list the files with their blueprint statements.
For `#print axioms`, see {cref "ss:formalStatus"}[].
