import VersoManual
import MilnorAlgDepSite.Support
import MilnorAlgDep

open Verso.Genre Manual
open Verso.Genre.Manual.InlineLean
open MilnorAlgDepSite
open MilnorAlgDep
open MilnorAlgDep.AlternatingPairs

set_option pp.rawOnError true

#doc (Manual) "The formalization" =>
%%%
tag := "sec:formalization"
%%%

The Lean development lives in the library `MilnorAlgDep` of the
[repository](https://github.com/adamtopaz/MilnorAlgDep-lean), on top of Mathlib.
The library proves Theorems A–D and the integral and rational curve theorems.
It also proves {cref "thm:valder"}[] and the reconstruction results in Chapters 11–13.
The tables give the Lean declarations for component results and indicate replacements
and partial formalizations.
The curve results use the theory of function fields from Tau Ceti ({cref "ss:taucetidep"}[]).
This chapter describes how the library is organized, how to read its statements, which Lean
declaration formalizes which statement of the blueprint, and where the formal proofs deviate
from the blueprint.

# Organization
%%%
tag := "ss:organization"
%%%

The modules follow the structure of the proof.
The right-hand column gives the sections of this text where they are discussed.

```
MilnorAlgDep/
  Foundations/
    VOf.lean              VOf H = ℚ ⊗ (Lˣ ⧸ H), classes [a]   2.3
    V.lean                V l L, IsRelAlgClosed, (V1), (V2)   2.3
    AlgIndep.lean         algebraic independence in V         2.3
    Points.lean           points Q_a, Q_v, G_Q, (V3)          2.1, 2.3
    PerfectClosure.lean   l^i, V_{L|l} = V_{L^i|l^i}          2.3.1
  Standard/
    Differentials/        (S1)-(S3), Lemma A.1 (general)      2.4
    Eigenvalue.lean       Lemma 2.2                           2.4.5
    SepCrit.lean          separability criterion (Lemma 3.1)  3.2
  StepB/
    Basic.lean            μ, t, Lemmas 6.6, 6.7               6.4
    Abstract.lean         Lemma 6.8, (P3), Prop. 6.9          6.5
  Char0/
    DLog.lean             dlog, Lemma 5.1 (Γ = 0)             6.3.1
    PointDeriv.lean       differentials of a point            6.3.1
    Delta.lean            Δ, Lemma 6.5, τ                     6.3.1, 6.5
    StepC.lean            Lemmas 6.10-6.12 (Γ = 0)            6.6.1
    Main.lean             Theorem A, char L = 0               6.7
  CharP/                  Theorem A, char L > 0
    Frobenius.lean        Frob^j as frobZ, l is perfect       2.2, 3
    Model.lean            Def. 4.1, Lemma 4.2, criterion      3.2, 4.1
    Levels.lean           ≈, levDiff, Lemma 3.2               3.3
    Normalized.lean       Def. 3.4, Lemma 3.5, levelTriple    3.4
    Models.lean           hgt, ω, Lemmas 4.3, A.1             4.2, 4.3, A.1
    Trichotomy.lean       Lemma A.2 (appendix)                A.1
    Quadrangle.lean       Lemma A.3 (appendix)                A.2
    LevelV.lean           levDiffV, hgtV, CharPHyp, (eq:sum)  5, 6.1.1, A.3
    StepA.lean            n; Lemmas A.4, A.5 (appendix)       6.2, A.3
    DLogA.lean            W, dlog_A, Lemma 5.1                5.1
    StepATwo.lean         Lemma 5.2, Prop. 6.1, Lem. 6.2-6.4  5.2, 6.2
    AdaptedModel.lean     K₀, Lemma 6.5, τ                    6.3.2, 6.5
    StepCFields.lean      eigenvalue lemma, norm argument     6.6.2
    StepC.lean            (eq:roots), Lemmas 6.10-6.12        6.5.1, 6.6.2
    Main.lean             τ on K, Theorem A, char L > 0       6.7
  Reduction.lean          reduction to perfect K and L        6.1
  Reduction/
    ExtendPsi.lean        extension of ψ to K^i               6.1
  Uniqueness.lean         Lemma 6.13                          6.7
  TheoremA.lean           statements of Theorem A             1.1
  Converse.lean           converse of Theorem A, non-vacuity  1.1
  Milnor/
    Defs.lean             MilnorKQ, grading, φ₁, τ_*, r^deg   7
    Basic.lean            properties, direct sum              7
    PerfectClosure.lean   purely inseparable extensions       7
    ValuationExt.lean     existence of valuations             7.1
    Tame.lean             Lemma 7.1, relative tame symbol     7.1
    Symbols.lean          Lemma 7.2                           7.1
    DegOne.lean           degree one parts                    7.2
    TheoremB.lean         Theorem B                           7.2
    PrimeField.lean       prime fields, k₀ and l₀             7.3
    KPrime.lean           (eq:dep), Lemma 7.3                 7.3
    LiftC.lean            last step of Theorem C              7.3
    TheoremC.lean         Theorem C                           7.3
    TheoremD.lean         Theorem D                           7.4
    Comparison/           K^M_*, ℚ ⊗ K^M_*, quotient by l^×   7
                          (TauCeti.lean: Tau Ceti's K^M_*)
    Integral/             integral Theorem D and twists       11.2
      NoTwist.lean        vanishing at two discrete places    11.2
      Relative/           relative integral ring, B and D    11.3
    General/              modulo subgroups of constants       11.3
  AlternatingPairs/       alternating pairs, rigid elements   11.1
    Subspace.lean         Topaz Theorem 3.1                    11.1
    Centre.lean           Topaz Proposition 3.7               11.1
    TamePairs.lean        tame pairs without constants        11.1
    ValDer*.lean          valuation-or-derivation theorem     11.1
  Heights/                number fields with height          13
    Space.lean, Geometry.lean  zero-sum space and similarities
    Defs.lean, IntegralDefs.lean  height, place action and reconstruction data
    Coordinates.lean, Realification.lean  logarithmic coordinates and realification
    Places.lean           places and primitive orders
    SplitPrimes.lean, PrimePlaces.lean, RationalInputs.lean  split primes and matching
    TameUnits.lean, Residues.lean  principal units, faithful reduction and CRT
    PowerMap.lean, Conjugacy.lean, Interpolation.lean  power lift and field map
    FullRoots.lean, Relative.lean, Uniqueness.lean  subgroup descent and uniqueness
    Main.lean             number-field reconstruction and its corollaries
    Gaussian*.lean        rational vanishing and the Gaussian exchange
  Kronecker/              curve and rational reconstruction  9, 10, 11.4–11.5, 12
    NoGo.lean             no-go for differentials             9.1
    TameValues.lean       tame pairs, Lemma 9.10              9.4
    Places.lean           Theorem 9.12                        9.4
    Additivity.lean       Lemma 9.22 (a), general form        9.8
    Integral/
      Defs.lean           curve data, tame compatibility      9.2
      Basic.lean          elementary facts, Lemma 9.16        9.2, 9.6
      Milnor.lean         Lemmas 9.5, 9.6                     9.3
      TamePair.lean       Lemma 9.9                           9.4
      Constants.lean      Lemma 9.13, Prop. 9.14              9.5
      Local.lean          Lemmas 9.17, 9.18, Prop. 9.19       9.6
      Signs.lean          Lemma 9.20, Prop. 9.21              9.7
      Global.lean         Lemmas 9.22-9.24, Prop. 9.25        9.8
      Theorem.lean        Theorem 9.4 for group isomorphisms  9.8
      RatFunc.lean        curve data for k(t)                 9.9
      Main.lean           Theorem 9.4, the case of k(t)       9.2, 9.9
      FunctionField/      Prop. 9.26, Lemma 9.27, Thm 9.3     9.9
        MapConstants.lean constants preserved                 11.4
        General.lean      arbitrary constant fields           11.4
      FinitelyGenerated.lean  finitely generated over ℚ       11.4
      Relative/
        Tame.lean         tame symbol modulo the residue of H  11.5
        NoTwist.lean      vanishing of twists modulo torsion   11.5
        Main.lean         integral reconstruction modulo torsion  11.5
    PolynomialPair/       generic ultrapowers and descent     10.3
    PolynomialPair.lean   polynomial-pair lemma               10.3
    Rational/             rational local correspondence      10.1
      Phase*.lean         roots of unity, scales, descent    10.2–10.3
      Fiber.lean          evaluation along places             10.1, 10.4
      PowerPair.lean      recovery from two powers            10.4
      PencilLift.lean     class lifts and translation         10.4
      CurveGlue.lean      gluing and surjectivity              10.5
      CurveTheorem.lean   rational reconstruction             10
      Theorem.lean        proof for k(t) and l(t)              10.5
      General/            characteristic-zero reconstruction  12
        Interfaces.lean, Geometry.lean, Residue.lean  points, values and contracted tame
        Correspondence.lean, Phase.lean  local correspondence and constant tests
        Evaluation.lean, Specialization.lean  sampling along fibres
        Theorem.lean, LocalAction.lean  gluing, common sign and local maps
        Dimension.lean, CharZero.lean  dimension split and isomorphism criteria
    Kaplansky.lean        characteristic-zero power descent   10.3, 10.5
    Tate.lean, Lang/, Rigidity.lean   related results
```

Related results include Tate's calculation over $`\QQ`
(Milnor, _Introduction to Algebraic K-Theory_, [Theorem 11.6][tate]).
{name}`MilnorKQ.symbol_rat_eq_zero` proves rational vanishing on symbols and
{name}`MilnorKQ.grade_rat_eq_bot` proves rational vanishing in degrees at least two.
The library also includes Lang's theorem {name}`Lang.lang_torsion_points` and the
rigidity result {name}`exists_ringHom_of_rootsOfUnity`.

[tate]: https://people.reed.edu/~ormsbyk/kgroup/resources/GaussQuadratic.pdf
The rational curve proof uses Kaplansky's theorem {name}`subfield_eq_top_of_forall_pow_mem`.

The files under `CharP/` are listed in dependency order.
No file contains a `sorry`.
Each library file is a Lean module with a docstring describing its role.
The tables below map component results to declarations, including replacement arguments.
The root module `MilnorAlgDep` imports all files.
Hovering over a name in this text shows its type and documentation; clicking it jumps to its
documentation.

The statements of Theorems A–D and the definitions they mention ({name}`V`, the class map
{name}`VOf.cls`, {name}`VAlgIndep`, and {name}`MilnorKQ` with its grading) were written and
reviewed at the start of the formalization, before any proof, and were changed afterwards only by
explicit decision; this text calls them the _frozen_ statements.
Apart from dropping hypotheses that turned out to be unused ({ref "ss:formalAdds"}[Section 8.4]),
the one change to their hypotheses followed the revision of the blueprint: (A3) and the
hypotheses of Theorem D ask for two elements in every characteristic, where an earlier version of
the blueprint asked for three in positive characteristic.
`TheoremA.lean` contains the frozen statements of Theorem A, each proved by forwarding to a theorem
with the same statement ({ref "ss:assembly"}[Section 6.7.1]).

# Reading the formal statements
%%%
tag := "ss:reading"
%%%

The main theorems are stated in {ref "sec:intro"}[Chapter 1].
The following encoding choices are made throughout.

* _Fields._ Internal results are stated for two fields with `[Algebra l L]`, so that Mathlib's
  notions (`AlgebraicIndependent l`, `IsSeparable`, `IntermediateField l L`, `Ω[L⁄l]`) apply
  directly; the main theorems take subfields `k : Subfield K` and `l : Subfield L`.
  "Relatively algebraically closed" is the class {name}`IsRelAlgClosed` internally,
  and is spelled out as `∀ x : L, IsAlgebraic l x → x ∈ l` in the main theorems.
* _The group_ $`V_{L|l}`. For a subgroup `H` of `Lˣ`, `VOf H = ℚ ⊗[ℤ] Additive (Lˣ ⧸ H)` is a
  $`\QQ`-vector space ({name}`VOf`); $`V_{L|l}` is
  {name}`V` `l L = VOf (constUnits l L)` and $`L^\times_\QQ` is `VOf ⊥`.
  The class of a unit `a` is `〚a〛`, notation for {name}`VOf.cls` `_ (.ofMul a)`,
  with the subgroup read off from the expected type.
* _The homomorphism_ $`\psi`. Multiplicative groups are turned into additive ones with
  Mathlib's `Additive`: $`\psi` is an additive homomorphism `ψ : Additive Kˣ →+ V l L`, and
  $`\psi(x)` is `ψ (.ofMul x)` for a unit `x`.
  Field embeddings act on units by `Units.map`, so $`[\tau(x)]` is `〚Units.map (τ : K →* L) x〛`.
* _Pairs of units._ Statements about $`x` and $`1 - x` (hypothesis (A2), the Steinberg relations,
  Lemma 7.3) quantify over pairs of units `x y : Kˣ` with `x + y = 1`.
  This avoids the junk values of $`1 - x` at $`x = 1`, and makes $`x \neq 0, 1` automatic.
* _Algebraic independence in_ $`V`. {name}`VAlgIndep` `l v` means that some (equivalently
  every) choice of representatives $`N_i v_i = [a_i]` gives an algebraically independent family
  $`(a_i)` in $`L`.
  An algebraically independent family consists of non-zero elements, so the negation,
  "dependent", also covers the case that one of the elements is $`0`; this is how the blueprint's
  "dependent, or one of them is $`0`" appears.
* _Characteristic._ `ringChar L` is $`0` in characteristic $`0` and $`p` in characteristic $`p`;
  it is used in (A4) (`ringChar L ≠ 0 → ringChar K ≠ 0`); (A3) asks for a family indexed by
  `Fin 2` in every characteristic.
  `ringExpChar L`, the characteristic exponent, is $`1` in characteristic $`0`; it is the $`p` of
  the uniqueness statements, and the Frobenius is `frobeniusEquiv L (ringExpChar L)`, raised to
  integer powers.
* _Perfect closures._ The perfect closure $`L^i` is not constructed: the statements take any
  field `M` with `[Algebra L M]`, `[PerfectRing M p]` and `[IsPerfectClosure (algebraMap L M) p]`,
  with $`p` pinned down by `[ExpChar L p]`.
  The subfield $`l^i` is {name}`perfectClosureIn` `l M p`, and $`V_{L|l}` is compared
  with $`V_{L^i|l^i}` by {name}`V.toPerfectClosure`.
  In Theorem D, $`K^i` and $`L^i` come with their own exponents `pK` and `pL`.
* _The Milnor ring._ $`\Kr_*(L|l)` and $`\Kr_*(L)` are {name}`MilnorKQ` applied to
  `constUnits l L` and to `⊥`, both defined directly as the tensor algebra of `VOf H` modulo the
  Steinberg relations ({ref "ss:milnorRing"}[Chapter 7]).
  A homomorphism of graded algebras is an algebra homomorphism `φ` with
  {name}`MilnorKQ.IsGraded` `φ`, and $`\varphi_1` is
  {name}`MilnorKQ.degOne` `φ`.
  The map $`\tau_*` is {name}`MilnorKQ.map` `τ h`, where `h` proves that $`\tau` maps
  the subgroup into the subgroup, and $`r^{\deg}` is {name}`MilnorKQ.degScale`.
* _Prime fields._ The prime field of $`K` is `⊥ : Subfield K`.
  In Theorem C the subfields $`k_0, l_0` are arguments characterized by hypotheses
  (`∀ x, x ∈ k₀ ↔ IsAlgebraic (⊥ : Subfield K) x`); internally $`l_0` is
  {name}`primeAlgClosure`.
* _Valuations_ are Mathlib's valuation subrings `A : ValuationSubring L`.
  "$`v` is trivial on $`M`" is `∀ x : M, algebraMap M L x ∈ A`, and $`v(b) > 0` is
  `A.valuation b < 1`, since Mathlib's valuations are multiplicative.
  The value group is $`L^\times / O^\times`, with $`O^\times` = `A.unitGroup`.
* _Differentials._ $`\Omega_{E|l}` is `Ω[E⁄l]` and $`d` is `KaehlerDifferential.D l E`.
  "$`E` is separable algebraic over $`l(A)`" is
  `Algebra.IsSeparable (IntermediateField.adjoin l (Set.range a)) E` for a family `a : ι → E`.
* _Levels._ {ref "sec:levels"}[Chapters 3–5] work with elements instead of sets of levels:
  points are given by transcendental elements, levels by level differences
  {name}`levDiff` `l p s t` $`= \lev(s) - \lev(t)`, level triples by
  {name}`levelTriple` `l p x y z`, and the model level by heights {name}`hgt` `l p B y`.
  The dictionary is in {cref "ss:elementwise"}[].

# Blueprint items and Lean declarations
%%%
tag := "ss:table"
%%%

:::table +header
*
  * Blueprint
  * Lean
*
  * Theorem A
  * {name}`theoremA_perfect`, {name}`theoremA`,
    {name}`theoremA_perfect_unique`, {name}`theoremA_unique`
*
  * converse of Theorem A (1.1)
  * {name}`theoremA_converse`, {name}`theoremA_converse_perfectClosure`,
    {name}`theoremA_perfect_hypotheses`, {name}`theoremA_perfect_hypotheses_ratFunc`,
    {name}`theoremA_hypotheses`, {name}`theoremA_hypotheses_ratFunc_charP`
*
  * Theorems B, C, D
  * {name}`theoremB`, {name}`theoremB_unique`,
    {name}`theoremC`, {name}`theoremC_unique`,
    {name}`theoremD`
*
  * $`V_{L|l}`, $`[a]` (1.1, 2.3)
  * {name}`V`, {name}`VOf`, {name}`VOf.cls`
*
  * algebraic independence in $`V_{L|l}`
  * {name}`VAlgIndep`, {name}`VAlgIndep.iff_of_nsmul_eq_cls`
*
  * points (2.1)
  * {name}`point`, {name}`point_eq_point_iff_not_algebraicIndependent`,
    {name}`point_inf_point_eq_bot`
*
  * (V1), (V2)
  * {name}`V.cls_eq_zero_iff`, {name}`V.exists_rep_coprime`,
    {name}`V.rep_unique`
*
  * (V3)
  * {name}`pointV`, {name}`pointGroup`,
    {name}`mem_pointGroup_point_iff`, {name}`vAlgIndep_pair_iff`
*
  * $`V_{L|l} = V_{L^i|l^i}`
  * {name}`perfectClosureIn`, {name}`V.toPerfectClosure_bijective`
*
  * Lemma 2.1 (S1)
  * {name}`exists_eq_pow_of_pderiv_eq_zero`, {name}`eq_C_of_pderiv_eq_zero`
*
  * Lemma 2.1 (S2)
  * {name}`kaehlerBasis`, {name}`kaehler_D_mem_span_range_of_isSeparable`,
    {name}`kaehler_D_pow_char`
*
  * Lemma 2.1 (S3)
  * {name}`kaehler_D_eq_zero_iff_exists_pow_eq`,
    {name}`exists_pow_pow_eq_kaehler_D_ne_zero`,
    {name}`kaehler_D_eq_zero_iff_isAlgebraic`
*
  * Lemma 2.2
  * {name}`eigenvalue_mem_primeField`
*
  * algebraically dependent elements have dependent differentials (general form of Lemma A.1)
  * {name}`algebraicIndependent_of_linearIndependent_kaehler_D`,
    {name}`algebraicIndependent_iff_linearIndependent_kaehler_D`
*
  * $`\Frob^j`; $`l` is perfect (Chapter 3)
  * {name}`frobZ`, {name}`IsRelAlgClosed.perfectField`, {name}`point_frobZ`
*
  * Lemma 3.1
  * not formalized; replaced by {name}`isSeparable_adjoin_of_linearIndependent_kaehler_D`,
    {name}`isSeparable_of_linearIndependent_modelD`
*
  * same point, $`s \approx t`
  * {name}`SamePoint`, {name}`SepEquiv`
*
  * Lemma 3.2
  * {name}`existsUnique_sepEquiv_frobZ`, {name}`SepEquiv.trans`
*
  * Definition 3.3 (levels)
  * {name}`levDiff`, {name}`levDiff_eq_iff`, {name}`levDiff_nonneg_iff`
*
  * Definition 3.4 (normalized triples)
  * {name}`IsCollinearTriple`, {name}`IsNormalized`
*
  * Lemma 3.5, level triples
  * {name}`exists_isNormalized`, {name}`IsNormalized.isNormalized_iff`,
    {name}`levelTriple`, {name}`isNormalized_levelTriple`,
    {name}`levelTriple_eq_of_isNormalized`
*
  * Definition 4.1 (models)
  * {name}`model`, {name}`modelD`
*
  * Lemma 4.2
  * {name}`modelBasis`, {name}`mem_model_of_isSeparable`,
    {name}`exists_pow_pow_mem_model`
*
  * Lemma 4.3
  * {name}`frobZ_neg_mem_model_iff`, {name}`hgt_eq_zero_iff`,
    {name}`span_modelD_eq_of_hgt_eq_zero`
*
  * Definition 4.4 (height, line)
  * {name}`hgt`, {name}`hgt_sub_hgt`, {name}`omega`,
    {name}`omega_eq_of_samePoint`
*
  * Chapter 5: levels and heights of elements of $`V`, (eq:htlev)
  * {name}`IsVRep`, {name}`levDiffV`, {name}`levDiffV_eq`, {name}`levDiffV_smul_left`,
    {name}`hgtV`, {name}`hgtV_sub_hgtV`
*
  * Lemma 5.1 (a)–(c), $`\Gamma = \ZZ`
  * {name}`W`, {name}`mem_W_iff`, {name}`dlogA`, {name}`dlogA_eq`, {name}`dlogA_add`,
    {name}`dlogA_ne_zero_iff`, {name}`span_dlogA_eq_omega`, {name}`dlogA_eq_zero_iff`,
    {name}`exists_pow_nsmul_mem_W`, {name}`eq_zero_of_forall_mem_pow_nsmul_W`
*
  * Lemma 5.1 (d), adapted transcendence bases
  * {name}`exists_trBasis_dlogA`, {name}`exists_trBasis_pair`
*
  * leading terms, (eq:sigma), Lemma 5.2
  * {name}`symbolV`, {name}`symbolV_ne_zero`, {name}`symbolV_mem_span`, {name}`ite_symbolV_add`,
    {name}`hgtV_lt_of_add_eq`, {name}`hgtV_eq_of_add_eq`
*
  * Section 6.1
  * {name}`extendPsi`, {name}`theoremA_perfect_of_isPRadical`,
    {name}`theoremA_perfect_aux`, {name}`theoremA_aux`
*
  * Section 6.1, $`\Gamma = \ZZ`: hypotheses
  * {name}`CharPHyp`, {name}`CharPHyp.ψK`, {name}`CharPHyp.ρ`
*
  * Proposition 6.1; $`n`, (eq:nht), (eq:defect), (eq:u)
  * {name}`CharPHyp.n`, {name}`CharPHyp.hgtV_ψK_one_sub`, {name}`CharPHyp.n_one_sub`,
    {name}`CharPHyp.n_inv_nonneg_of_n_eq_zero`, {name}`CharPHyp.ψK_u`,
    {name}`CharPHyp.ψK_one_sub_mul`, {name}`CharPHyp.n_eq_zero`,
    {name}`CharPHyp.levDiffV_one_sub`, {name}`CharPHyp.hgtV_one_sub`
*
  * Lemma 6.2
  * {name}`CharPHyp.n_lt_n_mul`
*
  * Lemma 6.3
  * {name}`CharPHyp.n_mul_eq`
*
  * Lemma 6.4, (eq:nroot), (eq:chain)
  * {name}`CharPHyp.not_vAlgIndep_of_pos`, {name}`CharPHyp.n_eq_of_pow_eq`,
    {name}`CharPHyp.exists_pow_eq`, {name}`CharPHyp.n_pow_mul_ge`
*
  * Lemma 5.1, $`\Gamma = 0`
  * {name}`dlog`, {name}`dlog_injective`,
    {name}`exists_mem_pointV_dlog_eq_smul`
*
  * Lemma 6.5, $`\Gamma = 0`
  * {name}`Char0Hyp.data_Δ_eq_zero_iff`, {name}`Char0Hyp.μ_mem_pointV`,
    {name}`Char0Hyp.exists_Δhom_notMem_span`
*
  * adapted model (6.3)
  * {name}`CharPHyp.trBasis`, {name}`CharPHyp.F`
*
  * $`K_0`, $`\Delta` (6.3), Lemma 6.5, $`\Gamma = \ZZ`
  * {name}`CharPHyp.K₀`, {name}`CharPHyp.Δhom`, {name}`CharPHyp.Δhom_eq_zero_iff_one_sub`,
    {name}`CharPHyp.Δhom_one_sub_mem_span`, {name}`CharPHyp.μ_mem_pointV`,
    {name}`CharPHyp.linearIndependent_Δhom_x`, {name}`CharPHyp.exists_Δhom_notMem_span`,
    {name}`CharPHyp.data`
*
  * hypotheses of Step B
  * {name}`StepBData`
*
  * Lemma 6.6
  * {name}`StepBData.μ_one_sub`, {name}`StepBData.μ_inv`,
    {name}`StepBData.μ_ne_one`, {name}`StepBData.t_one_sub`,
    {name}`StepBData.t_inv`
*
  * Lemma 6.7
  * {name}`StepBData.Transverse.t_mul`
*
  * Lemma 6.8
  * {name}`StepBData.t_mul_of_Δ_eq_zero`, {name}`StepBData.τ₀_neg_one`,
    {name}`StepBData.Transverse.t_add`
*
  * (P3)
  * {name}`StepBData.t_mul_of_notMem_span`
*
  * Proposition 6.9
  * {name}`StepBData.τ`, {name}`StepBData.exists_ringHom`,
    {name}`Char0Hyp.τ`, {name}`CharPHyp.τ`, {name}`CharPHyp.ringChar_eq`
*
  * (eq:roots)
  * {name}`CharPHyp.pow_mem_K₀`, {name}`CharPHyp.exists_pow_pow_mem_K₀`,
    {name}`CharPHyp.exists_primitive_root`, {name}`CharPHyp.hgtV_pow_pow_of_primitive`
*
  * Lemma 6.10, $`\Gamma = 0`
  * {name}`Char0Hyp.τ_mem_pointV`, {name}`Char0Hyp.τ_mem_range_of_mem`,
    {name}`Char0Hyp.τ_notMem_range`
*
  * Lemma 6.11, $`\Gamma = 0`
  * {name}`Char0Hyp.exists_rat_Δ_eq_smul_dlogL_τ`
*
  * Proposition 6.12, $`\Gamma = 0`
  * {name}`Char0Hyp.exists_rat_ψ_eq`
*
  * eigenvalue lemma in a model (6.6.2)
  * {name}`exists_intCast_of_modelDLog_eq`
*
  * Lemma 6.10, $`\Gamma = \ZZ`
  * {name}`CharPHyp.τ_mem_pointV`, {name}`CharPHyp.τ_mem_range_of_mem`,
    {name}`CharPHyp.τ_notMem_range`
*
  * Lemma 6.11, $`\Gamma = \ZZ`
  * {name}`CharPHyp.hgt_τ_eq_of_transverse`, {name}`CharPHyp.exists_hgt_τ_coeff`,
    {name}`CharPHyp.hgt_τ_eq_zero`, {name}`CharPHyp.exists_dlogA_eq_smul`,
    {name}`CharPHyp.exists_θ`
*
  * (eq:lift), (eq:padic)
  * {name}`CharPHyp.exists_lift`, {name}`CharPHyp.exists_padic`
*
  * (eq:Epower), the norm argument
  * {name}`mem_of_pow_pow_mem`, {name}`exists_pow_eq_mul_pow_pow`,
    {name}`exists_dvd_sub_of_forall_pow_eq`, {name}`exists_dvd_sub_of_dvd`
*
  * Proposition 6.12, $`\Gamma = \ZZ`
  * {name}`CharPHyp.exists_rat_ψ₀_eq`, {name}`CharPHyp.zsmul_ψ₀_eq_of_dvd`
*
  * Section 6.7, $`\Gamma = 0`
  * {name}`theoremA_perfect_of_charZero`
*
  * Section 6.7, $`\Gamma = \ZZ`
  * {name}`CharPHyp.τK`, {name}`CharPHyp.exists_rat_ψ_eq`, {name}`CharPHyp.τK_mem_range_iff`,
    {name}`CharPHyp.isRelAlgClosed_k`, {name}`theoremA_core_charP`
*
  * Lemma 6.13
  * {name}`theoremA_perfect_unique_aux`,
    {name}`eq_of_zpow_eq_of_transcendental`
*
  * $`\Kr_*(L)`, $`\Kr_*(L|l)`
  * {name}`MilnorKQ`, {name}`MilnorKQ.grade`,
    {name}`MilnorKQ.gradedAlgebra`
*
  * $`\varphi_1`, $`\tau_*`, $`r^{\deg}`
  * {name}`MilnorKQ.degOne`, {name}`MilnorKQ.map`,
    {name}`MilnorKQ.degScale`
*
  * bilinear maps out of $`\Kr_2`
  * {name}`MilnorKQ.ofBilin`
*
  * $`\Kr_*` and purely inseparable extensions
  * {name}`MilnorKQ.perfectClosureEquiv`
*
  * Lemma 7.1
  * {name}`tameSymbol`, {name}`tameSymbol_symbol_of_mem`
*
  * existence of valuations (7.1)
  * {name}`exists_valuationSubring_of_transcendental`
*
  * Lemma 7.2
  * {name}`symbol_ne_zero_of_algebraicIndependent`,
    {name}`symbol_ne_zero_of_isAlgebraic_of_transcendental`
*
  * remark after Lemma 7.2
  * {name}`not_vAlgIndep_of_ι_mul_ι_eq_zero`
*
  * (eq:dep)
  * {name}`TheoremC.not_vAlgIndep_psi`
*
  * Lemma 7.3
  * {name}`subfieldOfKer`, {name}`TheoremC.psi_eq_zero_of_add_eq_one`
*
  * last step of the proof of Theorem C
  * {name}`TheoremC.degOne_cls_eq_of_proj`
*
  * proof of Theorem D
  * {name}`MilnorKQ.IsGraded.symm`, {name}`TheoremD.exists_eq_of_degOne_bijective`,
    {name}`TheoremD.bijective_of_smul_cls_map_eq`
*
  * Lemma A.1 for points, propagation
  * {name}`not_linearIndependent_modelD_of_not_algebraicIndependent`,
    {name}`omega_le_sup_of_isAlgebraic`, {name}`omega_eq_inf_of_isAlgebraic`
*
  * Lemma A.2
  * {name}`IsNormalized.trichotomy_lt`, {name}`IsNormalized.trichotomy_eq_of_omega_ne`,
    {name}`IsNormalized.trichotomy_eq_of_omega_eq`, {name}`IsNormalized.hgt_le_of_hgt_le`,
    {name}`isNormalized_of_hgt_eq_zero`, {name}`IsNormalized.hgt_eq_of_omega_ne`
*
  * Lemma A.3
  * {name}`quadrangle`, {name}`levelTriple_fst_add_levelTriple_fst`
*
  * (eq:sum) and its consequences (A.3)
  * {name}`CharPHyp.ψK_add`, {name}`CharPHyp.pointV_ψK_one_sub_neg_div`,
    {name}`CharPHyp.isCollinearTriple_add`, {name}`CharPHyp.isAlgebraic_ρ_add`
*
  * $`c` (eq:defc), Lemma A.4
  * {name}`CharPHyp.c`, {name}`CharPHyp.ν`, {name}`CharPHyp.c_eq_ν`,
    {name}`isNormalized_of_coords`
*
  * Lemma A.5
  * {name}`CharPHyp.c_add_c`
*
  * Remark A.6
  * not formalized, except the triviality of homomorphisms $`K^\times \to \ZZ`: {name}`nohom`
:::

The statements of {ref "sec:curves"}[Chapter 9]:

:::table +header
*
  * Blueprint
  * Lean
*
  * no-go for differentials (9.1)
  * {name}`StepBData.derivation`, {name}`StepBData.exists_algebraicIndependent`
*
  * Definitions 9.1, 9.2
  * {name}`Kronecker.CurveData`, {name}`Kronecker.CurveData.C5`,
    {name}`Kronecker.IsTameCompatible`
*
  * Theorem 9.3
  * {name}`MilnorK.exists_eq_mapEquiv_functionField'`,
    {name}`MilnorK.nonempty_ringEquiv_functionField_iff'`; uniqueness:
    {name}`MilnorK.eq_of_eq_mapEquiv_or`, {name}`MilnorK.mapEquiv_ne_trans_negDeg` (and
    {name}`MilnorK.existsUnique_eq_mapEquiv_functionField` when the constants are algebraically
    closed in the fields)
*
  * Theorem 9.4
  * {name}`Kronecker.exists_ringEquiv_of_isAlgebraic`,
    {name}`Kronecker.exists_ringEquiv_of_map_mem_iff`,
    {name}`MilnorK.exists_eq_mapEquiv_of_isAlgebraic`,
    {name}`MilnorK.exists_eq_mapEquiv_of_map_mem_iff`
*
  * Lemma 9.5
  * {name}`MilnorK.degOneEquiv`, {name}`MilnorK.degOneEquiv_symm`,
    {name}`MilnorK.map_neg_one_of_mulEquiv`, {name}`MilnorK.degOneEquiv_mapEquiv`,
    {name}`MilnorK.degOneEquiv_negDeg_mapEquiv`
*
  * Lemmas 9.6, 9.7
  * {name}`MilnorK.tameSymbol`, {name}`MilnorK.tameSymbol_symbol`,
    {name}`MilnorK.isTameCompatible_degOneEquiv`,
    {name}`Kronecker.IsTameCompatible.zpow_mem_oneUnits`,
    {name}`Kronecker.IsTameCompatible.smul_cls_eq`
*
  * Definition 9.8, Lemma 9.9
  * {name}`TamePair`, {name}`Kronecker.tamePair`
*
  * Lemma 9.10, Corollary 9.11
  * {name}`TamePair.rationalValues`, {name}`TamePair.m_one_add_eq_zero_or_eq`,
    {name}`TamePair.const_mul_mem_S`
*
  * Theorem 9.12
  * {name}`TamePair.valuationSubring`, {name}`TamePair.valuation_eq_one_iff`,
    {name}`TamePair.exists_sign`, {name}`TamePair.valuation_lt_one_iff_pos`,
    {name}`TamePair.exists_sign_valuation`
*
  * Lemma 9.13, Proposition 9.14
  * {name}`Kronecker.eq_zero_of_div_pow_eq_one`, {name}`Kronecker.InConst.one_sub`,
    {name}`Kronecker.InConst.of_isAlgebraic`, {name}`Kronecker.constSubfield`,
    {name}`Kronecker.map_mem_iff_mem`, {name}`Kronecker.map_mem_iff_mem_of_le`
*
  * Lemmas 9.16–9.18, Proposition 9.19
  * {name}`Kronecker.CurveData.exists_eq_one_sub_mul_one_sub`,
    {name}`Kronecker.exists_ord_map_eq_mul`, {name}`Kronecker.map_mem_oneUnits_of_ord_eq`,
    {name}`Kronecker.LocalCorrespondence`, {name}`Kronecker.exists_localCorrespondence`
*
  * Lemma 9.20, Proposition 9.21
  * {name}`Kronecker.LocalCorrespondence.finsum_zero_le_finsum_pole`,
    {name}`Kronecker.LocalCorrespondence.r_eq_r`
*
  * Lemmas 9.22–9.24, Proposition 9.25 (no separate declaration: the proof of
    {name}`Kronecker.exists_ringEquiv_of_map_mem_iff`; its case $`r_P = 1` is the last name)
  * {name}`Kronecker.coe_map_one_sub_of_fibre`, {name}`Kronecker.LocalCorrespondence.ext0_one_sub`,
    {name}`Kronecker.LocalCorrespondence.ext0_sub_of_mem`,
    {name}`Kronecker.LocalCorrespondence.ext0_sub_of_notMem`,
    {name}`Kronecker.LocalCorrespondence.exists_ringEquiv`
*
  * Proposition 9.26, Lemma 9.27
  * {name}`Kronecker.functionFieldCurveData`, {name}`Kronecker.FunctionFieldCurve.exists_ord_c5`,
    {name}`Kronecker.functionFieldCurveData_c5`
*
  * Remark 9.28
  * {name}`Kronecker.ratFuncCurveData`, {name}`MilnorK.exists_eq_mapEquiv_ratFunc`
*
  * Remark 9.30
  * {name}`MilnorK.integralTheoremD`, {name}`MilnorK.integralTheoremD_sharp`,
    {name}`MilnorK.exists_twisted_ringEquiv`
:::

:::table +header
*
  * Blueprint 10
  * Lean declaration(s)
*
  * {cref "thm:rationalcurves"}[]
  * {name}`MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`,
    {name}`MilnorKQ.nonempty_algEquiv_functionField_iff'`
*
  * {cref "prop:ratlocal"}[]
  * {name}`Kronecker.RationalCurve.horizontal_of_graded`,
    {name}`Kronecker.RatLocalCorrespondence.ordQ_map`
*
  * {cref "lem:phaseequation"}[], {cref "lem:phasescales"}[]
  * {name}`Kronecker.RationalCurve.phaseRelation_of_horizontal`,
    {name}`Kronecker.RationalCurve.independent_scales`
*
  * {cref "lem:phaseA"}[], {cref "prop:phaseconstants"}[]
  * {name}`Kronecker.RationalCurve.phaseTheoremA`, {name}`Kronecker.RationalCurve.phaseConstants`
*
  * {cref "lem:polynomialpair"}[]
  * {name}`Kronecker.exists_ringHom_pow_eq_of_polynomial_relation`,
    {name}`Kronecker.exists_surjective_ringHom_pow_eq_of_polynomial_relation`
*
  * {cref "lem:ratgerms"}[], {cref "lem:twopowers"}[]
  * {name}`Kronecker.RationalCurve.specialize_injective_places`,
    {name}`Kronecker.RationalCurve.mem_adjoin_power_pair`
*
  * {cref "prop:pairlift"}[], {cref "lem:rattranslate"}[], {cref "prop:ratglue"}[]
  * {name}`Kronecker.RationalCurve.exists_pairLift`, {name}`Kronecker.RationalCurve.translate_pairLift`,
    {name}`Kronecker.RationalCurve.glue`
*
  * {cref "rem:rationalratfunc"}[]
  * {name}`MilnorKQ.exists_eq_degScale_comp_map_ratFunc`
:::

:::table +header
*
  * Blueprint 11
  * Lean declaration(s)
*
  * {cref "def:valder"}[], {cref "thm:valder"}[]
  * {name}`ValDer`, {name}`valuation_or_derivation`, {name}`not_valuation_and_derivation`,
    {name}`existsUnique_valDer_of_isAlternating`, {name}`ValDer.le_of_forall_principalUnitGroup`
*
  * {cref "thm:rigidelements"}[]
  * {name}`RigidPair.exists_valuationSubring_of_sq`, {name}`RigidPair.exists_valuationSubring`
*
  * {cref "thm:alternatingpairs"}[], {cref "prop:altcentre"}[], {cref "prop:tamenoConstants"}[]
  * {name}`theorem_3_1`, {name}`isAlternatingPair_iff`, {name}`proposition_3_7`,
    {name}`exists_valuationSubring_of_tame`
*
  * {cref "thm:integralD"}[], {cref "prop:twistedautomorphisms"}[]
  * {name}`MilnorK.integralTheoremD`, {name}`MilnorK.integralTheoremD_sharp`,
    {name}`MilnorK.exists_twisted_ringEquiv`
*
  * {cref "thm:notwist"}[]
  * {name}`MilnorK.map_eq_self_of_mem_principalUnits`, {name}`MilnorK.eq_id_of_valuationSubring_ne`,
    {name}`MilnorK.existsUnique_eq_mapEquiv_of_valuationSubring_ne`
*
  * {cref "def:relativeintegral"}[], {cref "thm:relativeintegral"}[]
  * {name}`MilnorKRel`, {name}`MilnorKRel.ker_toRel`, {name}`MilnorKRel.ratEquiv`,
    {name}`MilnorKRel.integralTheoremB`, {name}`MilnorKRel.integralTheoremB_of_perfect`,
    {name}`MilnorKRel.integralTheoremD`
*
  * {cref "thm:generalC"}[], {cref "thm:generalD"}[], {cref "thm:relativegeneralintegral"}[]
  * {name}`theoremC_general`, {name}`theoremD_general`, {name}`MilnorKRel.integralTheorem_general`,
    {name}`MilnorKRel.integralTheorem_general_of_saturated`
*
  * {cref "prop:curvespreserveconstants"}[], {cref "thm:curvesarbitraryconstants"}[]
  * {name}`MilnorK.existsUnique_eq_mapEquiv_functionField_of_isAlgebraic_iff`,
    {name}`MilnorK.existsUnique_eq_mapEquiv_functionField_of_charZero`,
    {name}`MilnorK.existsUnique_eq_mapEquiv_functionField_of_not_isAlgebraic`
*
  * {cref "cor:integralfg"}[]
  * {name}`MilnorK.existsUnique_eq_mapEquiv_of_essFiniteType`
*
  * {cref "thm:curvestorsion"}[]
  * {name}`MilnorKRel.exists_eq_mapEquiv_functionField_of_torsion`,
    {name}`MilnorKRel.existsUnique_eq_mapEquiv_functionField_of_torsion`,
    {name}`MilnorKRel.existsUnique_eq_mapEquiv_functionField_mod_torsion`,
    {name}`MilnorKRel.tameSymbol`, {name}`MilnorKRel.eq_mk_of_isSteinberg_functionField`
:::

## Rational reconstruction without finite generation

See {ref "sec:rationalgeneral"}[Chapter 12]. The examples of
{cref "rem:generalcounterexamples"}[] are written arguments, not formalized.

:::table
*
  * Statement
  * Lean declarations
*
  * {cref "thm:rationalone"}[]
  * {name}`MilnorKQ.existsUnique_eq_degScale_comp_map_trdegOne`,
    {name}`MilnorKQ.exists_eq_degScale_comp_map_trdegOne`
*
  * {cref "lem:rationalvalue"}[]
  * {name}`Kronecker.RationalGeneral.Point`, {name}`Kronecker.RationalGeneral.coordinate_nonempty`,
    {name}`Kronecker.RationalGeneral.residue_algebraic`, {name}`Kronecker.RationalGeneral.exists_over`
*
  * {cref "prop:rationalfibre"}[]
  * {name}`Kronecker.RationalGeneral.residue_exact`, {name}`Kronecker.RationalGeneral.tame_symbol`,
    {name}`Kronecker.RationalGeneral.prime_constants`,
    {name}`Kronecker.RationalGeneral.horizontal_of_graded`,
    {name}`Kronecker.RationalGeneral.fibre_rule`
*
  * {cref "lem:rationalfibresample"}[]
  * {name}`Kronecker.RationalGeneral.finite_bad_fibres`, {name}`Kronecker.RationalGeneral.transported_units`,
    {name}`Kronecker.RationalGeneral.specialize_of_eventually_mem`, {name}`Kronecker.RationalGeneral.sample_exists`
*
  * {cref "prop:rationalgenerallift"}[] and the local actions
  * {name}`Kronecker.RationalGeneral.phase_of_horizontal`, {name}`Kronecker.RationalCurve.phaseConstants`,
    {name}`Kronecker.RationalGeneral.pairLift_of_sample`, {name}`Kronecker.RationalGeneral.translate_of_sample`, {name}`Kronecker.RationalGeneral.positive_lift`,
    {name}`Kronecker.RationalGeneral.signed_value`, {name}`Kronecker.RationalGeneral.common_sign`, {name}`Kronecker.RationalGeneral.value_action`, {name}`Kronecker.RationalGeneral.residue_action`
*
  * {cref "thm:rationalcharzero"}[] and the dimension split
  * {name}`MilnorKQ.one_or_independent`, {name}`MilnorKQ.no_gradedEquiv_one_high`,
    {name}`TheoremD.exists_eq_of_degOne_bijective`, {name}`MilnorKQ.existsUnique_eq_degScale_comp_map_charZero`
*
  * {cref "cor:rationalcharzero"}[]
  * {name}`MilnorKQ.nonempty_algEquiv_iff_charZero`, {name}`MilnorK.nonempty_ringEquiv_iff_charZero`
:::

## Number fields with a height

See {ref "sec:height"}[Chapter 13]. The deduction of scale one from a positive height
similarity in {cref "rem:heightscale"}[] is a written argument, not formalized.

:::table
*
  * Statement
  * Lean declarations
*
  * {cref "lem:heightkernel"}[] through {cref "thm:heightsimilarity"}[]
  * {name}`Heights.coord_kernel`, {name}`Heights.log_mass`, {name}`Heights.log_realification`,
    {name}`Heights.extend_similarity`, {name}`Heights.extreme_iff`, {name}`Heights.additive_similarity`
*
  * {cref "thm:heightplaces"}[]
  * {name}`Heights.places_of_height`, {name}`Heights.matched_orders`,
    {name}`Heights.places_of_height_preserving`
*
  * {cref "thm:heightreconstruction"}[]
  * {name}`Heights.numberField_reconstruction`, {name}`Heights.reconstruction_in_normal`
*
  * Construction and height preservation for the converse
  * {name}`MilnorKRel.mapEquiv`, {name}`MilnorKRel.negDeg`, {name}`Heights.inducing_preserves`
*
  * {cref "lem:heightsplit"}[] through {cref "lem:heightinterpolation"}[]
  * {name}`Heights.infinite_split`, {name}`Heights.degree_norms`, {name}`Heights.rational_primes`,
    {name}`Heights.tame_first_units`, {name}`Heights.power_lift`, {name}`Heights.fixed_conjugate`,
    {name}`Heights.translates_descend`, {name}`Heights.full_roots_in_normal`
*
  * {cref "lem:heightsubgroups"}[] and {cref "lem:heightunique"}[]
  * {name}`Heights.quotient_roots`, {name}`Heights.subgroups_match`,
    {name}`Heights.relative_no_twist`, {name}`Heights.unique_inducing`
*
  * {cref "cor:heightreconstruction"}[]
  * {name}`Heights.numberField_reconstruction_absolute`,
    {name}`Heights.numberField_reconstruction_full_roots`,
    {name}`Heights.height_preserving_full_roots_iff`
*
  * {cref "prop:gaussiansquarezero"}[] and {cref "ex:heightexchange"}[]
  * {name}`Heights.gaussian_square_zero`, {name}`Heights.gaussian_exchange`
:::

# Deviations from the blueprint
%%%
tag := "ss:deviations"
%%%

The Lean proofs use the following alternative arguments and encodings.
The library proves Theorems A–D and the integral and rational curve theorems.
The tables give the Lean declarations for component results and indicate replacements and
partial formalizations, including those for Lemmas 3.1 and 4.2 (b).
The rescaling example in {cref "rem:notcovered"}[] is a written calculation.

_Organization._

* _The two characteristics are treated separately._
  The blueprint is uniform in the characteristic, at the price of a characteristic exponent
  $`p = 1` and $`\Gamma = 0` in characteristic $`0`; in Lean that would force case distinctions
  through the whole theory of levels.
  {ref "sec:levels"}[Chapters 3–5] and the characteristic $`p` parts of
  {ref "sec:main"}[Chapter 6] are formalized for $`p` prime only (`MilnorAlgDep/CharP/`), and the
  characteristic $`0` proof uses $`\dlog \colon V_{L|l} \to \Omega_{L|l}` directly
  ({ref "ss:model0"}[Section 6.3.1]).
  The two proofs share the standard facts, the reduction to a perfect field $`L`, the abstract
  Step B and the proof of uniqueness.
* _Step B is abstract_ ({ref "ss:stepB"}[Section 6.4]).
  Lemmas 6.6–6.8 and Proposition 6.9 are proved for any homomorphism $`\Delta` satisfying
  (H0)–(H3), and used in both characteristics.
  No hypothesis beyond (H0)–(H3) is needed; (H0), $`\Delta(-1) = 0`, is listed separately
  because it does not follow from the homomorphism property when $`2 = 0` in $`F` (a priori
  $`K_0` and $`F` may have different characteristics).
  The assertions $`\mu(x) \in Q_x` and $`t(x) \in Q_x` belong to the concrete setting and are
  proved there.
* _Reductions_ ({ref "ss:reductions"}[Section 6.1]).
  Theorem A allows imperfect $`K` subject to (A1)–(A4).
  In positive characteristic the proof reduces to a perfect $`q`-radical extension of
  $`K`. The characteristic $`0` proof works directly with $`K`.

_Standard facts_ ({ref "sec:conv"}[Chapter 2]).

* _(S3) is proved via the perfect core, not a discrete valuation._
  The perfect core $`P = \bigcap_j E^{p^j}` is a perfect field on which $`d` vanishes, so the
  differentials of a transcendence basis stay independent over $`P`; the lax property over $`P`
  then shows that $`P` is algebraic over $`l`.
  This also avoids the blueprint's linear disjointness step.
  The kernel of $`d` (the blueprint's "standard" first step) is proved by a $`p`-basis argument.
* _Algebraically dependent elements have linearly dependent differentials_, for any family in any
  extension of a perfect field, without models (the lax property, Lemma A.1, is the version of
  this fact for points in a model; the general form is used for (S3) and in place of Lemma 3.1);
  in characteristic $`0` its converse holds, which gives the criterion "algebraically independent
  if and only if the differentials are linearly independent".
* _The eigenvalue lemma avoids Gauss's lemma_ ({ref "ss:eigenvalue"}[Section 2.4.5]).
  It works with the minimal polynomial over $`l(a)`, and identifies the eigenvalues of the Euler
  operator on $`l(a)` as differences of orders of vanishing at $`0`.

_Levels and models_ ({ref "sec:levels"}[Chapters 3–5]).

* _Element-wise formulation_ ({cref "ss:elementwise"}[]).
  There is no torsor of levels $`\Lambda(P)`: the formalization uses the relation $`\approx`
  ({name}`SepEquiv`), "same point" ({name}`SamePoint`) and the level difference
  {name}`levDiff` `l p s t` $`= \lev(s) - \lev(t) \in \ZZ` with its calculus.
  Normalized triples are a predicate on elements that includes "three distinct collinear points"
  ({name}`IsNormalized`, {name}`IsCollinearTriple`), and the level triple is recorded relative to
  three elements ({name}`levelTriple`).
  The model level $`\lambda_A(P)` is not defined: heights are defined directly as a supremum
  ({name}`hgt`), and the line of a point through its canonical model generator ({name}`omega`).
* _Lemma 3.1 is not formalized._
  It is replaced by a separability criterion: over a perfect field, if the differentials of a
  family are linearly independent, every element algebraic over the field it generates is
  separable over it ({name}`isSeparable_adjoin_of_linearIndependent_kaehler_D`; proof through the
  minimal polynomial, coordinate derivations and (S3)).
  No irreducible multivariate relation occurs in the formal proofs: Lemma 3.2 is proved in the
  model of the one-element family $`(t)`, Lemma 3.5 (a) in the models of $`(x, y)` and
  $`(x, z_0)`, Lemma 3.5 (b) with the span statements of (S2), and the trichotomy (Lemma A.2)
  from "each of $`dx, dy, dz` lies in the span of the other two".
* _Models are defined for any family_ $`B` ({name}`model`), not only for transcendence bases, and
  the differential {name}`modelD` is a total function, $`0` outside the model.
* _Lemma 4.3_ is proved from two facts, that the height is constant on $`\approx`-classes and
  that $`\hgt(\Frob^j y) = \hgt(y) + j`, instead of the blueprint's case analysis.
_Theorem A_ ({ref "sec:main"}[Chapter 6]).

* _Levels of elements of_ $`V` ({ref "sec:leading"}[Chapter 5]).
  As in Chapters 3 and 4, only level differences {name}`levDiffV` `p v w` $`= \lev(v) - \lev(w)` and
  heights {name}`hgtV` are defined, through fixed representatives prime to $`p`; one rule,
  $`\lev(qv) = \lev(v) + v_p(q)` for $`q \in \QQ^\times`, covers the blueprint's remarks on
  $`pv`, $`-v` and $`Nv`.
  $`\psi` is extended to $`K` by $`\psi(0) = 0` ({name}`CharPHyp.ψK`).
* _Lemma 5.2_ is stated for any $`m` at most the three heights, and its parts (a) and (b) record
  only the conclusions that are used ($`h_1 < h_3`, resp. $`h_1 = h_3`); in (b) the lines are
  replaced by subspaces meeting in $`0`.
* _(eq:defect)_: $`n(1/s) \geq 0` for $`n(s) = 0` is proved with representatives, from the
  separability of $`e/a` over $`l(a)`, instead of an adapted model
  ({name}`CharPHyp.n_inv_nonneg_of_n_eq_zero`).
* _Lemma 6.4_: (eq:nroot) is one statement for $`x = x'^M`, $`1 - x = (1 - x')^M`
  ({name}`CharPHyp.n_eq_of_pow_eq`), with the roots from `iterateFrobeniusEquiv`.
* _Lemma 5.1._
  $`W` is defined as the set of elements with a representative in $`L_A` ({name}`W`), which is
  visibly a subgroup, and identified with $`\{0\} \cup \{\hgt \geq 0\}` afterwards
  ({name}`mem_W_iff`).
  Part (d) is formalized together with the existence of an adapted transcendence basis
  ({name}`exists_trBasis_dlogA`).
* _Lemma 6.8 and Proposition 6.9._
  $`\tau` is defined on $`\mathcal N` with one fixed primitive element $`z_0`, and its
  multiplicativity on $`\mathcal N` is never needed separately; $`\tau(-1) = -1` is obtained from
  two transverse pairs $`(x, y)`, $`(x, xy)`; step (1) of Proposition 6.9 distinguishes
  $`\Delta(y) \notin \ell(x)` from $`\Delta(y) \in \ell(x)` instead of "transverse or not", which
  avoids a symmetry argument.
* _Characteristic $`0` details._
  $`\mu(x) \in Q_x` is proved by pushing forward the basis $`da` of $`\Omega_{Q_a|l}`, without
  injectivity of $`\Omega_{Q_a|l} \to \Omega_{L|l}`; the richness hypothesis (H3) comes from the
  elements $`x_1 x_2^n`; in Lemmas 6.10 and 6.11 representatives may have different
  denominators.

_Function fields of curves_ ({ref "sec:curves"}[Chapter 9]).

* The Lean proof of the integral curve theorem follows the outline in Chapter 9.
  {cref "cor:T1"}[] and {cref "prop:fieldiso"}[] are proved inside
  {name}`Kronecker.exists_ringEquiv_of_isAlgebraic` and
  {name}`Kronecker.exists_ringEquiv_of_map_mem_iff`, respectively.
* {ref "sec:rationalcurves"}[Chapter 10] identifies alternative arguments in the rational
  local correspondence, descent on constants, and the polynomial-pair lemma.

_The appendix_ ({ref "sec:app"}[Appendix A]; not used for Theorems A–D).

* _Lemma A.1_ holds for any algebraically dependent family of transcendental elements, so
  propagation needs no distinctness hypothesis.
* _Lemma A.2 (c)_ holds under the weaker hypothesis $`i \leq j`
  ({name}`IsNormalized.hgt_le_of_hgt_le`).
* _Lemma A.3_ is stated for seven elements and six normalized triples ({name}`quadrangle`) and
  proved in coordinates with respect to {name}`modelBasis`; the incidences
  $`G \notin \{A, C, D, E\}`, $`H \notin \{A, B, C, G\}` come out of the distinctness of the lines
  instead of being proved first, and only the inclusion half of propagation is used.
  The consequence used for Lemma A.5 is {name}`levelTriple_fst_add_levelTriple_fst`.
* _(eq:sum) is used in an unconditional form_: $`Q_{x+y}` lies on $`\la Q_x, Q_y \ra` whenever
  $`x, y, x + y \neq 0` ({name}`CharPHyp.isAlgebraic_ρ_add`).
  This gives the incidences of {cref "lem:cocycle"}[] directly, and the blueprint's proof of
  $`G \neq B` there is not needed.
* _Lemma A.4._
  The function $`\nu` is defined by the case formula of the lemma, which becomes the identity
  $`c(u, w) = \nu(-u/w)` ({name}`CharPHyp.c_eq_ν`).
  In all three cases normality is checked by one criterion, pairwise linearly independent
  differentials in the model of two elements ({name}`isNormalized_of_coords`), instead of the
  irreducible relation of the triple and Lemma 3.1.
* _Remark A.6_ is not formalized.
* _Representatives in characteristic_ $`p`.
  A common denominator for several representatives is used only in {cref "lem:gauge"}[]
  ({name}`exists_isVRep₃`).
  Elsewhere (the proofs of $`\mu(x) \in Q_x` and of Lemmas 6.10, 6.11) the chosen representatives
  $`(N, a)`, $`(M, b)` are used, and $`(NM, a^M)`, $`(NM, b^N)` where a common denominator matters.
* _Lemmas 6.10 and 6.11 in characteristic_ $`p`.
  $`\tau(c) \in Q_x` is shown for every $`x \in K_0 \sm k`, and $`\tau(k) \subset l` follows with
  $`x = x_1, x_2` instead of two transverse elements.
  In {cref "lem:theta"}[], $`e_0 = 0` is proved before $`\theta \in l`, so that $`\tau(x)` is
  already known to be a model generator when the coefficient is shown to lie in $`Q_x`
  ({name}`CharPHyp.exists_dlogA_eq_smul`, shared with (eq:lift)); $`\theta` is an integer prime to
  $`p`.
  The eigenvalue lemma in a model is applied without the injectivity of
  $`\Omega_{E|l} \to \Omega_A` ({name}`exists_intCast_of_modelDLog_eq`).
* _Proposition 6.12._
  The integers $`r_j` of (eq:padic) need not be compatible: the formal statement is "for every
  $`j` there is $`r_j`" ({name}`CharPHyp.exists_padic`).
  The norm argument uses the degree on $`l(s) \cong l(X)` instead of the order at $`s`
  ({name}`exists_dvd_sub_of_forall_pow_eq`), so unique factorization in $`l[s]` and the exponents
  $`\varepsilon_P` do not occur.
  The factorization $`MN = p^\beta n'` is unnecessary (the conclusion holds with $`\beta = 0`), but
  is kept ({name}`exists_dvd_sub_of_dvd`).
* _End of the proof._
  $`\tau` is extended from $`K_0` to $`K` by Mathlib's `PerfectRing.lift`, since $`K` is
  $`p`-radical over $`K_0` and $`L` is perfect ({name}`CharPHyp.τK`).
* _Uniqueness (Lemma 6.13) assumes only $`\psi \neq 0`_, which implies the blueprint's
  hypotheses.
  Instead of dividing logarithmic differentials, the proof applies a derivation $`\delta` with
  $`\delta T = 1`; this does not need $`dS' \neq 0`, and handles negative exponents and $`p = 1`
  uniformly.

_Milnor $`K`-theory_ ({ref "sec:K"}[Chapter 7]).

* _The Milnor ring is defined directly and relatively_, as the tensor algebra over $`\QQ` of
  `VOf H` modulo the Steinberg relations; $`\Kr_*(L|l)` is not defined as a quotient of
  $`\Kr_*(L)`.
  The two definitions agree: the comparison with $`\QQ \otimes \KM_*(L)` and with the quotient
  by the ideal generated by $`l^\times` is formalized in `Milnor/Comparison/`
  ({ref "ss:milnorRing"}[Chapter 7]), but the proofs of Theorems B, C and D do not use it.
* _The tame symbol is defined on all of_ $`\Kr_*(L)` (it vanishes in degrees $`0` and $`1`), and
  part (a) of Lemma 7.2 uses a relative tame symbol on $`\Kr_*(L|l)`, since that ring is not a
  quotient of $`\Kr_*(L)` by definition.
* _Lemma 7.2(a) does not need $`l` relatively algebraically closed_, and uses $`M = l(a)`
  instead of its relative algebraic closure: the residue map is injective on every field on which
  the valuation is trivial.
* _Theorem C._ $`\tau^{-1}(l_0) = k_0` follows directly from the isomorphism of prime fields
  induced by $`\tau`, so $`k' = k_0` is never needed.
  In the last step, the characteristic $`p` case uses $`C_L = 0` (non-zero elements of $`l_0` are
  roots of unity), and the tame symbol argument is only used in characteristic $`0`.
  Case (ii) of Lemma 7.3 uses the finiteness of $`\FF_p(1 - \zeta)`.
* _Theorem D._ Only $`\tau\tau'` has to be a power of Frobenius: this makes $`\tau` surjective.
* The existence of valuations is proved with a valuation subring dominating $`M[b]` instead of an
  extension of the $`b`-adic valuation of $`M(b)`; this is the same argument.

_Statements._

* The uniqueness clauses are separate theorems with fewer hypotheses than in the blueprint (see
  {ref "ss:statementA"}[Section 1.1]).
* Some hypotheses of the frozen statements are not used by the proofs: `[ExpChar L p]` in
  {name}`theoremA` (it documents $`p`).
  Hypotheses that the proofs showed to be unnecessary were removed in the final pass: $`r' \neq 0`
  in {name}`theoremB_unique` and {name}`theoremC_unique`, the perfectness of $`K` in
  {name}`theoremB` and {name}`theoremC`, the relative algebraic closedness of
  $`l` in {name}`symbol_ne_zero_of_algebraicIndependent`, and the gradedness of
  $`\varphi^{-1}` in {name}`theoremD` (it follows from that of $`\varphi`:
  {name}`MilnorKQ.IsGraded.symm`).
* The perfect-closure uniqueness clause of {cref "thm:A"}[] is {name}`theoremA_unique`,
  deduced from {name}`theoremA_perfect_unique`.

# The Tau Ceti dependency
%%%
tag := "ss:taucetidep"
%%%

The project depends on [Tau Ceti](https://github.com/TauCetiProject/TauCeti), a Lean library
built on Mathlib, and through it on Mathlib: the versions of Mathlib and of Lean are the ones
Tau Ceti pins.
Tau Ceti is pinned by commit SHA (currently `fba9bfbf453bcf0d77efdde60fbce2376c2e35a8`, recorded in
`lakefile.toml`) to a commit at or behind its `security-audit` branch (the part of
its history that has passed its security inspection), and its Lake configuration is reviewed by
hand; nothing from the Tau Ceti checkout is run and no prebuilt Tau Ceti build is used, so the
Tau Ceti modules that the library imports are compiled from source
(`scripts/check-tauceti-pin.py` checks all this).
The direct imports of Tau Ceti are in `Kronecker/` and `Milnor/Comparison/TauCeti.lean`.
The comparison file identifies the two definitions of the integral Milnor ring.
The curve results use Tau Ceti for places and divisors, the product formula, Riemann's theorem,
the different, the valuation tame symbol, and the places of $`k(t)`.
The formalizations of Lang's and Tate's theorems also import Tau Ceti.

# Status
%%%
tag := "ss:formalStatus"
%%%

The library has no `sorry`. Running `#print axioms` on the main declarations in the tables,
including Chapters 10–13, reports only `propext`, `Classical.choice` and
`Quot.sound`. For example, the following commands all report that list.

```lean
open MilnorAlgDep.MilnorKQ
#print axioms
  existsUnique_eq_degScale_comp_map_functionField'

open MilnorAlgDep.Kronecker
#print axioms exists_ringHom_pow_eq_of_polynomial_relation

#print axioms valuation_or_derivation
#print axioms existsUnique_valDer_of_isAlternating
#print axioms MilnorK.integralTheoremD_sharp
#print axioms MilnorK.eq_id_of_valuationSubring_ne
#print axioms MilnorKRel.integralTheorem_general

open MilnorAlgDep.MilnorK
#print axioms
  existsUnique_eq_mapEquiv_functionField_of_charZero
#print axioms existsUnique_eq_mapEquiv_of_essFiniteType

open MilnorAlgDep.MilnorKRel
#print axioms exists_eq_mapEquiv_functionField_of_torsion
#print axioms
  existsUnique_eq_mapEquiv_functionField_of_torsion
#print axioms
  existsUnique_eq_mapEquiv_functionField_mod_torsion

#print axioms
  MilnorKQ.existsUnique_eq_degScale_comp_map_trdegOne
#print axioms
  MilnorKQ.existsUnique_eq_degScale_comp_map_charZero
#print axioms MilnorKQ.nonempty_algEquiv_iff_charZero
#print axioms MilnorK.nonempty_ringEquiv_iff_charZero
#print axioms Heights.places_of_height
#print axioms Heights.numberField_reconstruction
#print axioms Heights.numberField_reconstruction_absolute
#print axioms Heights.numberField_reconstruction_full_roots
#print axioms Heights.height_preserving_full_roots_iff
#print axioms Heights.gaussian_square_zero
#print axioms Heights.gaussian_exchange
```

The checks for Theorems A–D and the original integral curve theorem are listed in
{ref "ss:status"}[Section 1.5].
