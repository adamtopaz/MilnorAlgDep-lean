# Exposition audit for Sections 12 and 13

Three agents with fresh contexts reviewed the Section 12 text and counterexamples, the
Section 13 text, and the shared introductions, remarks and guides. They ran scratch Lean
checks against the existing build using the direct Lean executable. The reviews compared
hypotheses on both sides, coefficient rings and quotients, uniqueness claims, proof dependencies,
and the boundary between Lean declarations and written arguments. Locations below identify the
passages in the revised text. The blueprint is `blueprint/milnor-k-fields.tex`, and chapter
filenames refer to `site/MilnorAlgDepSite/Chapters/`.

## Section and Chapter 12

The auditor ran 65 successful `#check` commands, including the two reconstruction
declarations, the two isomorphism criteria, the one-sided theorem used for the mixed case,
and the declarations for points, residues, the polynomial test, lifts, and local actions.
The five counterexample arguments were also checked, including the original Milnor and
Bass–Tate citations.

| Location | Before | After |
|---|---|---|
| Blueprint 2271 and RationalGeneral.lean 80 | “induces a residue equivalence”; “with $N>0$” | Specify the linear equivalence of rationalized residue groups and that $N$ is a positive integer. The residue field isomorphism itself appears after gluing. |
| Blueprint 2299 and RationalGeneral.lean 111 | The nonzero elements of $M$ form a group. | Include all roots of unity because their rational classes vanish. |
| Blueprint 2356 and RationalGeneral.lean 174 | The infinite fibre shows that distinct points can fail as a sample. | Also exhibit positive values $v(t-1)/d$ at such a point, to explain how this example uses the nondiscrete case. |
| Blueprint 2378 and RationalGeneral.lean 208 | “Orient by $(-1)^{\deg}$ if necessary.” | Compose on the target if the constant scale is negative and apply the local correspondence to the oriented map. |
| Blueprint 2387 and RationalGeneral.lean 217 | Recovery of $t$ “providing $T_f$”. | Take the preimage of $t$, recognize the phase preimages as roots of unity, and take classes and divide by $N$. |
| Blueprint 2398 and RationalGeneral.lean 230 | Gluing uses the scaled class identity, translations and $\sigma$. | Spell out nonvanishing on nonzero inputs and transcendence of the images of nonconstants, and identify the nonzero-scale condition. |
| RationalGeneral.lean 86 and 250 | The local sign and action names were grouped with the constant and pencil lifts. | Link `signed_value` with the local correspondence and the remaining names where the field map and its sign are compared. |
| Blueprint 2445 and RationalGeneral.lean 287 | Exclude the mixed case by algebraicity of the target over the embedded source. | Follow the Lean route through Kaplansky surjectivity and pull back the independent pair. Both arguments apply under the stated hypotheses. |
| Blueprint 2451 and RationalGeneral.lean 293 | “graded isomorphism” for both criteria. | Give the rational $\mathbb Q$-algebra and integral ring categories explicitly. |
| Blueprint 2470 and RationalGeneral.lean 315 | “the square-zero ring”; undifferentiated Bass–Tate references in the site. | Identify the square-zero extension of $\mathbb Q$ by $V(\mathbb Q)$ and label the splitting and tame-kernel citations by proposition and theorem. |
| RationalGeneral.lean 263–270 | Three named links supplied the reference name as an option. | Use the qualified names as the references. Verso elaborates them. |

## Section and Chapter 13

The auditor checked the declaration signatures and proof dependencies from
`coord_support_sum`, `log_realification` and `additive_similarity` through
`places_of_height`, `degree_norms`, `tame_first_units`,
`power_lift`, `fixed_conjugate`, `translates_descend`, `relative_no_twist` and
`unique_inducing`. The checks included the reconstruction corollaries, the two Gaussian
declarations, the connective predicates, and the Mathlib asymptotic.

| Location | Before | After |
|---|---|---|
| Heights.lean 47 and 104 | Listed normalization with the mass lemma; linked `extend_similarity` after a uniqueness statement. | Separate the normalization, support, kernel, descent and mass declarations. Credit the linear equivalence and norm identity to `extend_similarity`, and give the span argument for uniqueness. |
| Blueprint 2690 and Heights.lean 203 | “Their quotient is $X^{1-t}$”; the asymptotic was cited without an explicit quotient order. | Define $A_K(X)$ and $A_L(X)$, display $(A_L(X^t)/X^t)/(A_K(X)/X)$, and identify the exact Mathlib declaration in the site. The deduction of $c=1$ is marked as a written argument. |
| Heights.lean 232 and 246 | The reconstruction and norm comparison names were listed beside the corresponding statements. | Link `inducing_preserves` for the converse with both root inclusions. Specify the ratio-one and split-prime premises of `degree_norms` and how the common Galois field supplies a split prime. |
| Blueprint 2777 and Heights.lean 300 | Used two good primes and discreteness of the unit logarithms. | Choose a good prime and exclude a multiplicity mismatch using integrality of the squared modulus of a unit or its inverse, as in Lean. The two-prime argument in the notes is also valid. |
| Blueprint 2792 and Heights.lean 317 | “matches the two orders up to a fixed sign”. | State surjectivity of the discrete valuations, the unit-subgroup conditions, and $w(y)=s v(x)$ when the degree-one map takes $[x]$ to $[y]$. |
| Blueprint 2832 and Heights.lean 357 | “there is a single” Galois automorphism. | State existence of one $\sigma$ working for every nonzero input. No uniqueness of a lift to the common normal field is needed. |
| Blueprint 2870 and Heights.lean 397 | “for every $x$” in an identity of multiplicative classes. | Restrict the class identity to $x\in K^\times$. The polynomial interpolation still applies to every $x\in K$. |
| Blueprint 2940 and Heights.lean 485 | “descends it to the specified subgroups”. | Recover the inducing pair for the original relative isomorphism after first descending that isomorphism to the full-root quotients. |
| Heights.lean 464 | Uniqueness and the converse shared an undifferentiated list of links. | State the target root-subgroup premise of `unique_inducing` with the two inducing pairs and the two root-subgroup premises of `inducing_preserves`. |
| Blueprint 2966 and Heights.lean 518 | Referred generically to the Bass–Tate finiteness result. | Attribute the general number-field finite tame kernel to Garland and Dennis as recorded after Bass–Tate II, Theorem 2.1. Identify the different Gaussian proof in Lean. |
| Blueprint 2993 and Heights.lean 546 | Reused $w$ for the test place; the two exchange primes were implicit in the basis calculation. | Establish the nonassociate norm-five primes and use $P=(3+2i)$ of norm thirteen for the integral test. |

## Introductions, remarks and guides

The cross-cutting auditor ran 71 direct `#check` commands and repeated the checks on the
updated, qualified names in the statement tables. All 11 new `#print axioms` commands
reported `propext`, `Classical.choice` and `Quot.sound`. The review checked the issue
60 text and the two wording items from the final review of #57.

| Location | Before | After |
|---|---|---|
| Blueprint 168–179 and Introduction.lean 272–301 | “ignore all statements about levels, heights and Frobenius”; no Milnor-theoretic results beyond the definition. | Limit the reading advice to the model argument and the claim about the presentation to Theorems A–D. |
| Blueprint 915 and Remarks.lean 61 | In characteristic zero the algebraic case “is of a different nature”. | Point to the written prime transposition, which limits the classification of isomorphisms. |
| Blueprint 947 and Curves.lean 69 | An earlier version called rational reconstruction for these function fields open; the existing text linked only the two-algebraic-base curve proof. | State the unique pair for the fields of Theorem 9.3 via Theorem 12.6, and retain the two-base scope of the Section 10 proof. |
| Blueprint 1346–1365 and Curves.lean 1124–1145 | Grouped the preserved-constants proposition with the arbitrary-bases integral theorem and listed broad open cases. | Give the full-constant hypothesis of Proposition 11.15. Scope the integral criterion to characteristic zero and positive transcendence degree, and state the restrictions needed in the open directions. |
| Blueprint 1398 and Curves.lean 1182–1187 | Abbreviated rigidity in old text, and a duplicate “is” in the first draft. | Give the characteristic-zero source, complex-embeddable target, normalization at one, and the two identities up to roots of unity. Extend the chapter pointers to Chapter 12. |
| Landing page 65–78 | Repeated summaries in the first draft, twice with the wrong chapter number. The height summary used “up to the grading sign”. | Retain one Chapter 12 summary. Give the positive factor for the group similarity and both uniqueness clauses for the graded integral isomorphism with height. Point to Formalization in Chapter 14. |
| Formalization.lean 105–115 and 716–789 | No module map or statement rows for the two developments. | Add the checked module and declaration maps, with separate entries for the formal examples and written arguments. |
| README.md 284 and PLAN.md 220 | A link labeled “Theorem 2.3” without author or title. | Identify Milnor, the paper, and what its rational-function-field computation supports. Link the written counterexamples. |
| notes/heights.md 194 | `Ideal.tendsto_norm_le_div_atTop₀`. | `NumberField.Ideal.tendsto_norm_le_div_atTop₀`. |
| MilnorAlgDep/AlternatingPairs/README.md 500 | “a coarsest compatible ring with $\Delta(R^\times)$ on a line”. | Ask for a coarsest compatible valuation ring with unit-image span of dimension at most one. |
| notes/integral.md 154–157 | Specified the character without its nontrivial root and switched back to Lean without a clear boundary. | Choose a nontrivial root for the written example and specify the two obstructions in the Lean proof of Proposition 11.8. |

## Verification

- `lake build` completed all 8,451 jobs with no warnings. The build did not compile Mathlib.
- `latexmk -pdf` reached a clean final log. A separate build of the `origin/main` blueprint
  supplied the baseline `.aux` file. Comparing the first printed-number field of each
  `\newlabel` entry preserved all 154 inherited labels. All four bibliography citation numbers
  were also retained. The two new chapter files use the corresponding LaTeX numbers for all
  26 new statements.
- `site/build.sh` completed with 0 formula errors and 0 internal-link errors on 19 pages.
- The only revised inherited statement environments are Remarks 8.2, 9.29 and 9.31.
  All inherited theorem, proposition, lemma, corollary and definition texts were compared
  against the baseline.
- A byte comparison against `git show origin/main:<path>` covered all 190 library Lean files.
  The comparison replaced only payloads of `/-!` and `/--` comments with a marker, recognizing
  nested block comments, line comments, and strings. It retained ordinary comments, all bytes
  outside doc comments, and doc-comment delimiters. All 33 changed Lean files passed.
