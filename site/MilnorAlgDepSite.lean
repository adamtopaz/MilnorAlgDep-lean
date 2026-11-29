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

Let $`K` and $`L` be fields and let $`\psi` be a homomorphism from $`K^\times` to the rational
multiplicative group of $`L` modulo constants.
If $`\psi` is injective modulo constants, if $`\psi(x)` and $`\psi(1-x)` are always
algebraically dependent, and if the image of $`\psi` contains two algebraically independent
elements, then $`\psi` is a rational multiple of the map induced
by an embedding of $`K` into the perfect closure of $`L` ({cref "thm:A"}[]).
The proof is elementary: it uses Kähler differentials, separability and, in positive
characteristic, a bookkeeping of Frobenius twists.

As a consequence, every homomorphism between rational Milnor $`K`-rings of fields which is
injective in degree one and non-degenerate comes from an embedding of fields
({cref "thm:B"}[], {cref "thm:C"}[]).
In particular a field of absolute transcendence degree at least $`2` is determined up to purely
inseparable extensions by $`\QQ \otimes \KM_*` ({cref "thm:D"}[]).

{ref "sec:curves"}[Chapter 9] is new, and independent of Theorems A–D: for function fields of
curves over fields algebraic over $`\QQ` (fields of transcendence degree one over $`\QQ`, which
Theorem D does not cover), every isomorphism of graded rings between the integral Milnor rings
$`\KM_*` comes from a unique isomorphism of fields, up to the sign $`(-1)^n` in degree $`n`
({cref "thm:curves"}[]).
{ref "sec:rationalcurves"}[Chapter 10] treats rational coefficients when both bases are
algebraic over $`\QQ`, with a unique rational scale and field isomorphism.
{ref "sec:complements"}[Chapter 11] gives the valuation-or-derivation theorem, integral and
relative reconstruction, and the integral curve theorem over arbitrary characteristic-zero bases.
It also treats integral reconstruction modulo torsion subgroups over algebraic extensions
of $`\QQ` ({cref "thm:curvestorsion"}[]).

The text follows the blueprint `blueprint/milnor-k-fields.tex`, chapter by chapter and with the
same numbering, and gives the proofs as they were formalized.
Each numbered statement is followed by the Lean declaration that formalizes it, rendered from
the Lean sources; {ref "sec:formalization"}[Chapter 12] explains how the formalization is
organized and where it deviates from the blueprint, and {ref "sec:app"}[Appendix A] contains the
blueprint's appendix, which is formalized but not used in the proofs of the theorems.

The blueprint is an unrefereed draft.
The library formalizes Theorems A–D, both curve theorems, and the complements with no `sorry`
and with the standard axioms of Lean and Mathlib ({cref "ss:formalStatus"}[]).
{cref "ss:deviations"}[] describes where the formal proofs differ from the blueprint.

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

{include 1 MilnorAlgDepSite.Chapters.Appendix}

{include 1 MilnorAlgDepSite.Chapters.References}

{include 1 MilnorAlgDepSite.Chapters.Formalization}
