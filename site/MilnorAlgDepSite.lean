import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDepSite.Chapters.Introduction
import MilnorAlgDepSite.Chapters.Conventions
import MilnorAlgDepSite.Chapters.Levels
import MilnorAlgDepSite.Chapters.Models
import MilnorAlgDepSite.Chapters.Leading
import MilnorAlgDepSite.Chapters.TheoremA
import MilnorAlgDepSite.Chapters.MilnorK
import MilnorAlgDepSite.Chapters.Remarks
import MilnorAlgDepSite.Chapters.Curves
import MilnorAlgDepSite.Chapters.RationalCurves
import MilnorAlgDepSite.Chapters.Complements
import MilnorAlgDepSite.Chapters.RationalGeneral
import MilnorAlgDepSite.Chapters.Heights
import MilnorAlgDepSite.Chapters.Appendix
import MilnorAlgDepSite.Chapters.References
import MilnorAlgDepSite.Chapters.Formalization

open Verso.Genre Manual
open MilnorAlgDepSite

set_option pp.rawOnError true

#doc (Manual) "Milnor K-theory and field embeddings" =>
%%%
shortTitle := "Milnor K-theory and field embeddings"
%%%

*Steinberg-compatible homomorphisms of multiplicative groups and the reconstruction of fields
from Milnor $`K`-theory.*
A companion to the Lean 4 / Mathlib formalization
[`MilnorAlgDep`](https://github.com/adamtopaz/MilnorAlgDep-lean).

Let $`l` be relatively algebraically closed in $`L` and $`k` a subfield of $`K`.
Suppose a group homomorphism $`\psi\colon K^\times\to (L^\times/l^\times)\otimes_\ZZ\QQ`
has kernel $`k^\times`, sends $`x` and $`1-x` to algebraically dependent classes for $`x\notin k`,
and takes two algebraically independent values over $`l`.
If positive characteristic of $`L` implies positive characteristic of $`K`, then
{cref "thm:A"}[] gives $`\psi(x)=r[\tau(x)]` with $`r\in\QQ^\times` and a field embedding
$`\tau` into the perfect closure of $`L`.

{cref "thm:B"}[] and {cref "thm:C"}[] give degree-scaled embeddings for graded rational
Milnor maps into a perfect target with injective degree one, two algebraically independent
degree-one values modulo the target constants, and the same characteristic condition.
The relative theorem uses relatively algebraically closed constant subfields.
The absolute theorem uses the relative algebraic closures of the prime fields and requires
the source to have positive absolute transcendence degree.
{cref "thm:D"}[] gives a degree-scaled isomorphism of perfect closures from a graded
isomorphism of absolute rational Milnor rings when both fields have absolute transcendence
degree at least two.

{ref "sec:curves"}[Chapter 9] gives integral reconstruction independently of Theorems A–D.
For function fields $`F/k` and $`F'/k'` of one variable in characteristic zero with $`k`
algebraic over $`\QQ`, every graded isomorphism between their integral Milnor rings $`\KM_*`
comes from a unique field isomorphism, up to the sign $`(-1)^n` in degree $`n`
({cref "thm:curves"}[]).
{ref "sec:rationalcurves"}[Chapter 10] treats rational coefficients when both bases are
algebraic over $`\QQ`, with a unique rational scale and field isomorphism.
{ref "sec:complements"}[Chapter 11] gives the valuation-or-derivation theorem, integral and
relative reconstruction, and the integral curve theorem over arbitrary characteristic-zero bases.
It also treats integral reconstruction modulo torsion subgroups over algebraic extensions
of $`\QQ` ({cref "thm:curvestorsion"}[]).

{ref "sec:rationalgeneral"}[Chapter 12] classifies graded isomorphisms of the absolute
rational Milnor rings of two characteristic-zero fields of positive transcendence degree
over $`\QQ`. Each comes from a unique field isomorphism and a unique nonzero rational
degree scale. Rationalization gives the integral isomorphism criterion for the same fields.
For number fields $`K,L`, {cref "thm:heightplaces"}[] uses a group isomorphism
$`K^\times/\mu(K)\to L^\times/\mu(L)` scaling normalized absolute logarithmic height
by a positive factor to recover unique place bijections and a common sign.
For subgroups of roots of unity on both sides, {cref "thm:heightreconstruction"}[] gives
a unique field isomorphism carrying one subgroup onto the other and a unique grading
sign from a graded integral Milnor-ring isomorphism modulo those subgroups that
preserves height in degree one.

The text follows the numbering of `blueprint/milnor-k-fields.tex`, an unrefereed draft.
Lean checks the reconstruction theorems. {ref "sec:formalization"}[Chapter 14] identifies
the Lean declarations for component results and indicates replacements and partial formalizations.
Some of the written proofs use alternative arguments, described in {cref "ss:deviations"}[].
The rescaling example in {cref "rem:notcovered"}[] is a written calculation.
[Calculation](https://github.com/adamtopaz/MilnorAlgDep-lean/blob/main/notes/relative-curves.md)
The library has no `sorry`, and the main declarations use the standard axioms
({cref "ss:formalStatus"}[]).

{include 1 MilnorAlgDepSite.Chapters.Introduction}

{include 1 MilnorAlgDepSite.Chapters.Conventions}

{include 1 MilnorAlgDepSite.Chapters.Levels}

{include 1 MilnorAlgDepSite.Chapters.Models}

{include 1 MilnorAlgDepSite.Chapters.Leading}

{include 1 MilnorAlgDepSite.Chapters.TheoremA}

{include 1 MilnorAlgDepSite.Chapters.MilnorK}

{include 1 MilnorAlgDepSite.Chapters.Remarks}

{include 1 MilnorAlgDepSite.Chapters.Curves}

{include 1 MilnorAlgDepSite.Chapters.RationalCurves}

{include 1 MilnorAlgDepSite.Chapters.Complements}

{include 1 MilnorAlgDepSite.Chapters.RationalGeneral}

{include 1 MilnorAlgDepSite.Chapters.Heights}

{include 1 MilnorAlgDepSite.Chapters.Appendix}

{include 1 MilnorAlgDepSite.Chapters.References}

{include 1 MilnorAlgDepSite.Chapters.Formalization}
