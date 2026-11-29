# Formalizing places from height and number-field reconstruction

Paper proof, **not yet formalized**. The mathematical arguments and lemma numbers are in
[Number fields from the height on Milnor degree one](heights.md). The first release target
is A1, including the archimedean correspondence, using only Mathlib. For A2 the relative
integral tame at a pair with orders one and zero supplies the principal-unit correspondence.

Use `MilnorAlgDep/Heights/`. The zero-sum space and the number-field height theorem have no
dependency on Milnor theory or the curve programme. Keep the project imports on the A2 side
of this boundary. Use the existing relative ring for all subgroups, including `⊥`, with
`MilnorKRel.botEquiv` for the absolute-ring formulation. The curve reconstruction theorems
assume transcendence degree one.

## Interfaces and verification

The Lean blocks below, in order, give a single scratch file. All declarations were checked
with `lake env lean` against Lean `v4.37.0-rc1` and Mathlib
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Stage I prefix was also checked with
`import Mathlib` alone. The `sorry` bodies designate future proofs, including the construction
of `logVector`, whose evaluation is specified by `logVector_mk`. No theorem below has been
added to the library. The module names in the tables are proposed paths relative to
`MilnorAlgDep/Heights/`. Estimates are additional lines of Lean proof and local helpers,
per declaration or per explicitly grouped pair.

```lean
import Mathlib
import MilnorAlgDep.Kronecker.Integral.Relative.Tame
import MilnorAlgDep.Milnor.Integral.NoTwist

noncomputable section
open NumberField WithZero
open scoped TensorProduct NumberField
set_option autoImplicit false
namespace MilnorAlgDep.Heights
```

## Stage I. The zero-sum space, its arithmetic realization and A1

### The real space

Use an explicit sum of absolute values on a kernel. This avoids choosing a norm instance on
`Finsupp` or passing to the Banach completion. In particular `extreme_iff` concerns the ball
of *half* the usual norm, so the roots have mass one. `ℤˣ` encodes the two signs without an
extra predicate. The hypotheses `Infinite I` and `Infinite J` cover every application here.

```lean
abbrev X (I : Type*) :=
  LinearMap.ker (Finsupp.linearCombination ℝ (fun _ : I ↦ (1 : ℝ)))

def mass {I : Type*} (x : X I) : ℝ := x.val.sum (fun _ a ↦ |a|) / 2

def IsRoot {I : Type*} (x : X I) : Prop :=
  ∃ i j : I, i ≠ j ∧ x.val = Finsupp.single i 1 - Finsupp.single j 1

variable {I J : Type*} [Infinite I] [Infinite J]

def root (i j : I) : X I :=
  ⟨Finsupp.single i 1 - Finsupp.single j 1, by simp [LinearMap.mem_ker]⟩

def IsRootClique (S : Set (X I)) : Prop :=
  (∀ x ∈ S, IsRoot x) ∧ S.Pairwise (fun x y ↦ IsRoot (x - y))

def headStar (i : I) : Set (X I) := {x | ∃ j, i ≠ j ∧ x = root i j}

theorem extreme_iff (x : X I) :
    x ∈ ({a : X I | mass a ≤ 1} : Set _).extremePoints ℝ ↔ IsRoot x := by sorry

theorem root_difference {i j k l : I} (h₁ : i ≠ j) (h₂ : k ≠ l)
    (hne : (i, j) ≠ (k, l)) :
    IsRoot (root i j - root k l) ↔ i = k ∨ j = l := by sorry

theorem maximal_stars (S : Set (X I)) :
    (IsRootClique S ∧ ∀ T, IsRootClique T → S ⊆ T → T ⊆ S) ↔
      ∃ i, S = headStar i ∨ S = (fun x ↦ -x) '' headStar i := by sorry

theorem root_stars (A : X I ≃ₗ[ℝ] X J) (hr : ∀ x, IsRoot (A x) ↔ IsRoot x) :
    ∃! g : (I ≃ J) × ℤˣ, ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * x.val i := by sorry

theorem similarity_smul (A : X I ≃+ X J) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, mass (A x) = c * mass x) (r : ℝ) (x : X I) :
    A (r • x) = r • A x := by sorry

theorem additive_similarity (A : X I ≃+ X J) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, mass (A x) = c * mass x) :
    ∃! g : (I ≃ J) × ℤˣ, ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * c * x.val i := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `extreme_iff` | Geometry | `Space` definitions, `Set.extremePoints`, `extremePoints_convexHull_subset`. Show the ball is the convex hull of the roots (finite combinations) using the positive/negative transport coefficients. Use saturated coordinates for the reverse inclusion. | 130–210 |
| `root_difference` | Geometry | `Finsupp.single_apply`, evaluate at the four labels, including opposite roots. | 35–65 |
| `maximal_stars` | Geometry | `root_difference`. Use pairwise adjacency on a set. Extend singletons and use two distinct tails or heads to force the whole star. | 70–120 |
| `root_stars` | Geometry | `maximal_stars`, linearity, negation, root span by differences from a fixed label. Use both directions of `hr` to transport maximality and prove uniqueness. | 110–190 |
| `similarity_smul` | Geometry | Rational homogeneity and the inequality $\lvert x_i\rvert\le 2p(x)$. Approximate one real scalar, use the bound on the mass of the difference to pass to each coordinate. | 40–75 |
| `additive_similarity` | Geometry | `similarity_smul` gives linearity, division by `c` gives a linear equivalence of the balls, and `image_extremePoints`, `extreme_iff`, `root_stars` finish. | 45–85 |

### Which height and which places

`Places` is a sum of existing types. `ordAt` converts the multiplicative valuation using
minus its integer log. `WithZero.log` here is distinct from `Real.log` of the positive
absolute value. The typed finite and infinite bijections in `PlaceAction` *result* from the
theorem. `Matches` quantifies over all representatives so transport has no dependence on a
section of the root quotient. `height` uses Mathlib's absolute height on one representative.
`height_mk` makes this convenient choice independent of the representative.

```lean
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L]
abbrev Mu := CommGroup.torsion Kˣ
abbrev G := Kˣ ⧸ Mu K
abbrev Places := FinitePlace K ⊕ InfinitePlace K
abbrev RealGroup := ℝ ⊗[ℤ] Additive (G K)

def coord (x : Kˣ) : Places K → ℝ
  | .inl v => Real.log (v (x : K)) / Module.finrank ℚ K
  | .inr w => w.mult * Real.log (w (x : K)) / Module.finrank ℚ K

def height {H : Subgroup Kˣ} (_hH : H ≤ Mu K) (x : Kˣ ⧸ H) : ℝ :=
  NumberField.absLogHeight₁ (x.out : K)

variable {K L}

abbrev valAt (v : FinitePlace K) := v.maximalIdeal.valuation K
abbrev ordAt (v : FinitePlace K) (x : Kˣ) : ℤ := -WithZero.log (valAt v (x : K))
abbrev normAt (v : FinitePlace K) := v.maximalIdeal.asIdeal.absNorm

def weight (v : FinitePlace K) : ℝ := Real.log (normAt v) / Module.finrank ℚ K

structure PlaceAction (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] where
  fin : FinitePlace K ≃ FinitePlace L
  arch : InfinitePlace K ≃ InfinitePlace L
  sign : ℤˣ

def Matches (u : G K ≃* G L) (c : ℝ) (a : PlaceAction K L) : Prop :=
  ∀ (x : Kˣ) (y : Lˣ), u (x : G K) = (y : G L) → ∀ v,
    coord L y ((a.fin.sumCongr a.arch) v) = (a.sign : ℤ) * c * coord K x v

variable (K)

theorem abs_height_eq (x : K) :
    NumberField.absLogHeight₁ x = Height.logHeight₁ x / Module.finrank ℚ K := by sorry

theorem height_mk {H : Subgroup Kˣ} (hH : H ≤ Mu K) (x : Kˣ) :
    height K hH (x : Kˣ ⧸ H) = NumberField.absLogHeight₁ (x : K) := by sorry

theorem coord_support_sum (x : Kˣ) :
    (Function.support (coord K x)).Finite ∧ ∑ᶠ v, coord K x v = 0 := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `abs_height_eq` | Coordinates | `NumberField.absLogHeight₁`, `absMulHeight₁`, `NumberField.logHeight₁_eq` and the local-degree sum below. Treat zero directly. | 110–200 |
| `height_mk` | Coordinates | `abs_height_eq`, all absolute values of torsion units are one. Use `Quotient.out_eq` and `QuotientGroup.eq_iff_div_mem`. | 30–55 |
| `coord_support_sum` | Coordinates | `FinitePlace.hasFiniteMulSupport` for nonzero inputs, finiteness of infinity, `NumberField.prod_abs_eq_one`. Restrict to a finite product before taking logs. | 55–95 |

In `NumberTheory/Height/NumberField` the number-field `AdmissibleAbsValues` instance counts
each infinite place `v.mult` times. `NumberField.logHeight₁_eq` is the positive log sum in
the ambient field. `NumberField.totalWeight_eq_finrank` identifies its total weight. The
absolute API computes the height in the simple field generated by the input. I found its
definitions but no theorem equating that API to the ambient log sum divided by the degree.
For this bridge, group the finite terms by contraction. Use
`FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap` for the exponent $ef$ and
`Ideal.sum_ramification_inertia_eq_finrank` for its sum, identifying the module rank of the
rings of integers with the field degree by localization. For the archimedean sum count
extensions of each complex embedding, or use
`InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank` with `InfinitePlace.comap_apply`.
Positive log is homogeneous under positive powers. Apply this extension identity to
$\mathbb Q(x)\subseteq K$, then unfold `absMulHeight₁` and take logs. This is the only
new height-normalization bridge. The special value $h_K(2)=\log 2$ tests it across fields.

### Realification of the group

```lean
variable {K}

open Classical in
theorem principal_powers : ∃ C : ℕ, 0 < C ∧ ∀ v : FinitePlace K, ∃ t : Kˣ,
    ∀ w : FinitePlace K, ordAt w t = if w = v then (C : ℤ) else 0 := by sorry

theorem unit_kernel (x : Kˣ) : (∀ v, ordAt v x = 0) ↔
    ∃ t : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom t = x := by sorry

variable (K)

theorem coord_kernel (x : Kˣ) : (∀ v, coord K x v = 0) ↔ x ∈ Mu K := by sorry

def logVector : Additive (G K) →+ X (Places K) := by sorry

theorem logVector_mk (x : Kˣ) (v : Places K) :
    (logVector K (.ofMul (x : G K))).val v = coord K x v := by sorry

theorem log_mass (x : G K) :
    mass (logVector K (.ofMul x)) = height K le_rfl x := by sorry

theorem log_realification :
    ∃! E : RealGroup K ≃ₗ[ℝ] X (Places K),
      ∀ x : Additive (G K), E (1 ⊗ₜ[ℤ] x) = logVector K x := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `principal_powers` | Realification | `NumberField.RingOfIntegers.instFintypeClassGroup`, `ClassGroup.mk0_eq_one_iff`. Principalize the class-number power of each prime, read all orders by factorization. | 65–115 |
| `unit_kernel` | Realification | `toPrincipalIdeal`, `FractionalIdeal.count` and `finprod_heightOneSpectrum_factorization'`. A generator of the unit fractional ideal and its inverse are integral. | 60–105 |
| `coord_kernel` | Realification | `finite_coord`'s finite-log calculation, `unit_kernel`, Dirichlet's unit kernel. Identify finite-order integral units with finite-order field units. | 45–80 |
| `logVector`, `logVector_mk` | Realification | `coord_support_sum`, `coord_kernel`, `Finsupp.ofSupportFinite`, `QuotientGroup.lift` and multiplicativity of absolute values. | 45–85 |
| `log_mass` | Realification | `logVector_mk`, `coord_support_sum`, `height_mk` and `abs_height_eq`. Use $2\max(0,a)=\lvert a\rvert+a$ and sum. | 35–65 |
| `log_realification` | Realification | `principal_powers`, `unit_kernel`, `logVector_mk`, Dirichlet's lattice basis. Scalar extension plus the explicit spanning family below. | 170–310 |

In `NumberTheory/NumberField/Units/DirichletTheorem`, `NumberField.Units.logEmbedding`
omits a distinguished infinite place. The inner namespace `dirichletUnitTheorem` has
`sum_logEmbedding_component` and `logEmbedding_ker`. In `NumberField.Units`,
`logEmbeddingEquiv`, `basisModTorsion`, `basisUnitLattice`, `instDiscrete_unitLattice` and
`instZLattice_unitLattice` give the quotient and the full lattice. Use
`Module.Basis.ofZLatticeBasis` to obtain a real basis. Restore the omitted coordinate as
minus the sum of the others and divide all entries by the degree.

One implementation of paper Lemma 2 avoids building a chain complex. Choose $t_v$ from
`principal_powers` and adjoin the fundamental units. For the basis argument, observe that
the finite projection of $t_v$ is a nonzero multiple of the single coordinate $v$, and the
remaining archimedean block is the Dirichlet basis. For every $x$,
$x^C/\prod_v t_v^{v(x)}$ is a global unit by `unit_kernel`. Thus their pure tensors span
after division by $C$. The tensor log sends a spanning family to a basis, so is bijective.
Tensor induction gives uniqueness. The paper's exact-sequence route is also available via
`Module.Flat.lTensor_exact` and flatness of torsion-free modules over $\mathbb Z$.
Neither route requires the unit group of the entire field to be finitely generated.

### Assembly and intrinsic place types

```lean
variable {K}

theorem extend_similarity (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∃ A : X (Places K) ≃ₗ[ℝ] X (Places L),
      (∀ x : G K, A (logVector K (.ofMul x)) = logVector L (.ofMul (u x))) ∧
      ∀ z, mass (A z) = c * mass z := by sorry

theorem finite_coord (v : FinitePlace K) :
    Function.Surjective (ordAt v) ∧ 0 < weight v ∧
    ∀ x, coord K x (.inl v) = -(ordAt v x : ℝ) * weight v := by sorry

theorem infinite_coord (w : InfinitePlace K) :
    DenseRange (fun x : Kˣ ↦ coord K x (.inr w)) := by sorry

theorem places_infinite : Infinite (Places K) := by sorry

theorem places_of_height (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∃! a : PlaceAction K L, Matches u c a := by sorry

theorem matched_orders {u : G K ≃* G L} {c : ℝ} (hc : 0 < c)
    {a : PlaceAction K L} (ha : Matches u c a) (v : FinitePlace K) :
    weight (a.fin v) = c * weight v ∧ ∀ (x : Kˣ) (y : Lˣ),
      u (x : G K) = (y : G L) → ordAt (a.fin v) y = (a.sign : ℤ) * ordAt v x := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `extend_similarity` | Places | `log_realification`, `log_mass`, tensor functoriality on `u` and its inverse. Clear rational denominators and use density in a finite coefficient space. | 100–180 |
| `finite_coord` | Coordinates | `FinitePlace.maximalIdeal`, `norm_embedding'`, `HeightOneSpectrum.valuation_surjective`, `one_lt_absNorm`. Take the real log of an integer power. | 50–95 |
| `infinite_coord` | Coordinates | `InfinitePlace` evaluates positive rational casts at their usual value, `mult_ne_zero` and positive degree. Use density via exp/log. | 30–60 |
| `places_infinite` | Coordinates | Infinitely many rational primes and lying over for `ℤ → 𝓞 K`. Choose one prime above each and contract to prove injectivity. | 30–65 |
| `places_of_height` | Places | `extend_similarity`, `additive_similarity`, `finite_coord`, `infinite_coord`, `places_infinite`. Separate the sum types by discrete versus dense image on the original group. Use real span for uniqueness. | 95–170 |
| `matched_orders` | Places | `finite_coord`, surjectivity of `u`. The image has a least positive value on either side. Compare these before cancelling the weights. | 40–75 |

For the continuity step in `extend_similarity`, express a tensor as a finite sum of pure
tensors. On both sides bound the supports on that list by their finite union. There the
mass of a linear combination is a continuous finite sum in the real coefficients, and
the two expressions agree on rational tuples. Include rank-zero unit lattices, infinitely
many finite coordinates, and the inversion map on $G_{\mathbb Q}$ in the Stage I review.

## Stage II. The integral reconstruction

### Arithmetic inputs at the pin

The main transport problem is the comparison between $\mathcal O_K/v$, the residue
field of a localization, and the residue field of `(valAt v).valuationSubring`. Keeping
congruence predicates in the global field lets most consumers avoid the conversions.

| Input | Available in Mathlib or the project | New specialization or deduction |
|---|---|---|
| Common finite normal field | `Field.exists_primitive_element`, `Polynomial.SplittingField`, simple extension/`PowerBasis` equivalences. `IsAlgebraic.exists_integral_multiple` clears denominators. | Use the splitting field over `ℚ` of the product of the minimal polynomials, sending each primitive element to a root. This gives a small carrier even for large-universe inputs. |
| Norms and rational primes | `FinitePlace.equivHeightOneSpectrum`, `Ideal.absNorm`, `Ideal.pow_inertiaDeg`, `Nat.absNorm_under_prime`. | Contraction `Over` on finite places. Compare prime powers after multiplying log weights by both integer degrees and exponentiating. |
| Finitely many bad primes | `NumberField.discr` and `not_dvd_discr_iff_isUnramifiedIn` in `Discriminant/Different` and `Algebra.IsUnramifiedIn.ramificationIdx_eq_one`. | Use the positive modulus $D=\lvert\mathrm{disc}(K)\mathrm{disc}(L)\rvert$. Show that $\operatorname{ord}_v(q)$ is $e_v$ above $q$ and zero off that fiber by factoring $(q)$. |
| Infinite supply of completely split primes | `NumberField/Ideal/KummerDedekind` gives `RingOfIntegers.exponent`, `ZModXQuotSpanEquivQuotSpan`, `NumberField.Ideal.primesOverSpanEquivMonicFactorsMod` and its inertia-degree and ramification-index formulas. | No arbitrary-number-field supply theorem found. Use `prime_values` and the conductor-coprime bijection as in Lemma 7. The linear factor has degree one. Prove the exponent is nonzero for the chosen primitive integer by clearing denominators of an integral basis in its power basis. Exclude discriminant and exponent divisors. |
| Lifting primes and Galois transitivity | `Ideal.exists_ideal_over_prime_of_isIntegral`, `Ideal.exists_comap_galRestrict_eq`, `Ideal.exists_smul_eq_of_isGaloisGroup`, `ramificationIdx_tower`, `inertiaDeg_tower`. | The first Galois lemma already restricts field automorphisms to the integral closure. For transport by $\sigma V=W$ use the comap identity $\sigma^{-1}W=V$. Transport the inequality $v(x)<1$ along each embedding using the positive local exponent. |
| Residues at a split prime | `Ideal.absNorm_apply` counts the quotient, `ZMod.ringEquivOfPrime` at cardinality $p$, `ZMod.natCast_zmod_surjective`. `HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring` and the `IsLocalization` instance identify the DVR. `Ideal.bijective_algebraMap_quotient_residueField` applies to maximal ideals. | Convert a valuation unit to its residue by writing a local fraction with denominator of nonzero residue. Transport the canonical integer lift, and translate equality of residues back to a principal-unit quotient. |
| CRT in both uses | `Nat.chineseRemainder` in `Data/Nat/ModEq` and `Ideal.quotientInfEquivQuotientProd` or `Ideal.quotientInfRingEquivPiQuotient` for coprime ideals. | Match an integer residue mod $p$ and $1$ mod $D$. In the relative step prescribe residues at two maximal ideals even for a fractional input. |
| Finiteness for the fixed conjugate | Finite `Gal(N/ℚ)`, `Finite.exists_infinite_fiber` and `FinitePlace.hasFiniteMulSupport`. | Index the choices by rational primes, take the infinite fiber once, then remove finitely many nonunits of each input. Distinct contractions give distinct primes upstairs. |
| Interpolation | `Lagrange.eq_interpolate`, `eval_interpolate_at_node`, binomial expansion. | Interpolate the $m+1$ values in the subfield, map the polynomial to the ambient field, compare coefficient $m-1$. Handle the zero translate separately. |
| Roots and smaller subgroups | `NumberField.Units.torsionOrder`, `pow_torsionOrder_eq_one`, finite and cyclic instances for `Units.torsion K`, `Ideal.torsionMapQuot_injective` in `NumberField/Ideal/Basic`. Group APIs include `MulEquiv.map_torsion`, `IsCyclic.subgroup_eq_iff_card_eq`. | Identify integral-unit torsion with `Mu K` using integrality of roots and their inverses. Apply the injection at norms prime to the torsion order, then quotient its source and its image by the matched smaller subgroup. |
| Integral symbols and generation | `MilnorKRel.degOneEquiv`, `IsGraded.symm`, `mapEquiv`, `negDeg_of_mem_grade`, `ringHom_ext`, `lift` and `symbol_eq_zero`, plus `MilnorKRel.tameSymbol_mem_of_symbol_eq_zero` for valuation units. | Transport the order-one Steinberg test. The existing absolute and relative no-twist proofs supply the depth factorization. The public relative function-field theorem uses a transcendental element. Prove the cross-field and arithmetic versions below. |

Sources for the last row and the absolute comparison are
[Relative/Defs](../MilnorAlgDep/Milnor/Integral/Relative/Defs.lean),
[Relative/Comparison](../MilnorAlgDep/Milnor/Integral/Relative/Comparison.lean),
[the absolute tame](../MilnorAlgDep/Kronecker/Integral/Milnor.lean),
[the relative tame](../MilnorAlgDep/Kronecker/Integral/Relative/Tame.lean),
[absolute no-twist](../MilnorAlgDep/Milnor/Integral/NoTwist.lean) and
[relative no-twist](../MilnorAlgDep/Kronecker/Integral/Relative/NoTwist.lean).


### Split primes and lifts

```lean
def Over (v : FinitePlace K) (p : ℕ) : Prop :=
  v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p : ℤ)})

def Good (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  ∀ v : FinitePlace K, Over v p → v.maximalIdeal.asIdeal.ramificationIdx ℤ = 1

def Split (K : Type*) [Field K] [NumberField K] (p : ℕ) : Prop :=
  p.Prime ∧ Good K p ∧ ∀ v : FinitePlace K, Over v p → normAt v = p

def natUnit (K : Type*) [Field K] [NumberField K] (n : ℕ) (hn : n ≠ 0) : Kˣ :=
  Units.mk0 (n : K) (Nat.cast_ne_zero.mpr hn)

def badModulus (K : Type*) [Field K] [NumberField K] := (NumberField.discr K).natAbs

theorem prime_good {p : ℕ} (hp : p.Prime) (h : ¬ p ∣ badModulus K) : Good K p := by sorry

theorem prime_values (P : Polynomial ℤ) (hd : 0 < P.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ n : ℤ, P.eval n ≠ 0 ∧ (p : ℤ) ∣ P.eval n}.Infinite := by sorry

theorem infinite_split (N : Type*) [Field N] [NumberField N] [IsGalois ℚ N] :
    {p : ℕ | Split N p}.Infinite := by sorry

theorem common_normal (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] :
    ∃ (N : Type) (_ : Field N) (_ : NumberField N), IsGalois ℚ N ∧
      Nonempty (K →ₐ[ℚ] N) ∧ Nonempty (L →ₐ[ℚ] N) := by sorry

variable {N : Type*} [Field N] [NumberField N]

theorem split_down (i : K →ₐ[ℚ] N) {p : ℕ} (hs : Split N p) : Split K p := by sorry

def Extends (i : K →ₐ[ℚ] N) (v : FinitePlace K) (V : FinitePlace N) : Prop :=
  ∀ x : K, v x < 1 ↔ V (i x) < 1

theorem aligned_lifts [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N) {p : ℕ}
    (hp : p.Prime) {v : FinitePlace K} {w : FinitePlace L} (hv : Over v p) (hw : Over w p) :
    ∃ (V W : FinitePlace N) (σ : N ≃ₐ[ℚ] N), Over V p ∧ Over W p ∧
      Extends i v V ∧ Extends j w W ∧ ∀ z : N, V z < 1 ↔ W (σ z) < 1 := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `prime_good` | PrimePlaces | Discriminant criterion and `ramificationIdx_eq_one`. | 20–40 |
| `prime_values` | SplitPrimes | For an arbitrary nonconstant integer polynomial, first translate to a nonzero constant coefficient $A$. Write $P(X)=A+XQ(X)$ and use $n=A k\prod_{p\in S}p$. Growth gives $\lvert P(n)/A\rvert>1$. | 55–110 |
| `infinite_split` | SplitPrimes | `prime_values`, `prime_good`, integral primitive generator, Kummer–Dedekind at good exponent, Galois equality of residue degrees. | 150–310 |
| `common_normal` | SplitPrimes | Two primitive generators and the splitting field construction. Characteristic zero gives separability of the extension even for repeated polynomial factors. | 60–120 |
| `split_down` | PrimePlaces | Integral lying over, tower multiplication, `pow_inertiaDeg`. Use the algebra induced by the argument `i` locally. | 55–110 |
| `aligned_lifts` | PrimePlaces | Lying over for each of `i,j`, `exists_comap_galRestrict_eq`, valuation restriction. Use separate scopes for the two induced algebra instances. | 110–220 |

`Split` includes primality. Lying over supplies primes in each fiber. The number of primes in
a split fiber then equals the field degree by the fundamental identity. `Extends` retains
the predicate needed to move a congruence on field elements, including nonintegral elements
of the global field. Compare normalized valuations only after accounting for ramification.

### Local and relative units

```lean
open MilnorKRel
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

def U1image {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰) (B : Subgroup Fˣ) :=
  (MilnorK.principalUnits v).map (QuotientGroup.mk' B)

section Local
variable {F E : Type*} [Field F] [Field E] {B : Subgroup Fˣ} {C : Subgroup Eˣ}
theorem tame_first_units (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (hB : B ≤ v.valuationSubring.unitGroup) (hC : C ≤ w.valuationSubring.unitGroup)
    (φ : MilnorKRel B ≃+* MilnorKRel C) (hφ : IsGraded φ.toRingHom) (s : ℤˣ)
    (ho : ∀ (x : Fˣ) (y : Eˣ), degOneEquiv φ hφ (x : Fˣ ⧸ B) = (y : Eˣ ⧸ C) →
      w.ord (y : E) = (s : ℤ) * v.ord (x : F)) :
    (U1image v B).map (degOneEquiv φ hφ).toMonoidHom = U1image w C := by sorry
end Local

theorem faithful_roots (v : FinitePlace K) {p : ℕ} (hp : p.Prime) (hv : Over v p)
    (hm : ¬ p ∣ NumberField.Units.torsionOrder K) (x : Kˣ)
    (hx : x ∈ Mu K) (hU : x ∈ MilnorK.principalUnits (valAt v)) : x = 1 := by sorry

theorem two_prime_CRT (x : Kˣ) {v w : FinitePlace K} (hvw : v ≠ w)
    (hw : ordAt w x = 0) : ∃ a : Kˣ,
      a ∈ MilnorK.principalUnits (valAt v) ∧ a * x ∈ MilnorK.principalUnits (valAt w) := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `tame_first_units` | TameUnits | `degOneEquiv` on generators, relative integral tame, `MilnorK.mem_principalUnits`. Lift both images, divide the depth-one lift by an element of `C` with its residue, factor a deeper unit into depth-one units, then apply the inverse. | 100–195 |
| `faithful_roots` | Residues | Integral-unit torsion, `Ideal.torsionMapQuot_injective` and the valuation-ring residue comparison. | 45–90 |
| `two_prime_CRT` | Residues | Ideal CRT and the DVR localization instance. Lift the residue of $x^{-1}$ at $w$ and prescribe $1$ at $v$. | 50–110 |

In `tame_first_units` the domains can be any two discretely valued fields, the subgroups
can be arbitrary valuation units, and the sign can be negative. The order equation is on
representatives. In particular the output is equality of subgroups *in the quotients*.
The private lemmas of `Kronecker/Integral/Relative/NoTwist` prove related assertions on a
single field after a torsion comparison. Extract the depth factorization locally or follow
their proof. The positive generator of the additive order corresponds to `WithZero.exp (-1)`.

### From primitive orders to a power of a single conjugate

```lean
theorem degree_norms (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N) (hs : ∃ p, Split N p)
    {u : G K ≃* G L} {a : PlaceAction K L} (ha : Matches u 1 a) :
    Module.finrank ℚ K = Module.finrank ℚ L ∧
    ∀ v : FinitePlace K, normAt (a.fin v) = normAt v ∧
      ∀ p : ℕ, p.Prime → (Over (a.fin v) p ↔ Over v p) := by sorry

theorem rational_primes {u : G K ≃* G L} {a : PlaceAction K L}
    (ha : Matches u 1 a) (hs : a.sign = 1) (hd : Module.finrank ℚ K = Module.finrank ℚ L)
    (hp : ∀ v p, p.Prime → (Over (a.fin v) p ↔ Over v p)) :
    (∀ w, (a.arch w).mult = w.mult) ∧ ∀ (q : ℕ) (hq : q.Prime),
      Good K q → Good L q → u (natUnit K q hq.ne_zero : G K) =
        (natUnit L q hq.ne_zero : G L) := by sorry

theorem power_lift (u : G K ≃* G L) :
    ∃ T : Kˣ →* Lˣ, ∀ (x : Kˣ) (y : Lˣ), u (x : G K) = (y : G L) →
      T x = y ^ NumberField.Units.torsionOrder L := by sorry

theorem split_residue_CRT (v : FinitePlace K) {p D : ℕ} (hs : Split K p)
    (hv : Over v p) (hD : D ≠ 0) (hp : ¬ p ∣ D) (x : Kˣ) (hx : ordAt v x = 0) :
    ∃ (n : ℕ) (hn : n ≠ 0), n.Coprime D ∧
      x / natUnit K n hn ∈ MilnorK.principalUnits (valAt v) := by sorry

theorem fixed_conjugate [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hS : {p : ℕ | Split N p}.Infinite) (π : FinitePlace K ≃ FinitePlace L)
    (hp : ∀ v p, p.Prime → (Over (π v) p ↔ Over v p))
    (T : Kˣ →* Lˣ) {m D : ℕ} (hm : 0 < m) (hD : D ≠ 0)
    (hn : ∀ (n : ℕ) (h : n ≠ 0), n.Coprime D → T (natUnit K n h) = natUnit L n h ^ m)
    (hU : ∀ v x, x ∈ MilnorK.principalUnits (valAt v) →
      T x ∈ MilnorK.principalUnits (valAt (π v))) :
    ∃ σ : N ≃ₐ[ℚ] N, ∀ x : Kˣ, j (T x : L) = (σ (i (x : K))) ^ m := by sorry

theorem translates_descend (S : Subfield N) {z : N} {m : ℕ} (hm : 0 < m)
    (h : ∀ j : Fin (m + 1), (z + (j.val : N)) ^ m ∈ S) : z ∈ S := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `degree_norms` | RationalInputs | `matched_orders`, prime powers and `split_down` at one split prime. First derive equality of residue characteristics, then of degrees and norms. | 75–150 |
| `rational_primes` | RationalInputs | `degree_norms`' conclusions, `prime_good`, factorization of $(q)$, `unit_kernel`, Dirichlet discreteness and kernel. Two good rational primes force the same multiplicity at matched infinite places. | 120–230 |
| `power_lift` | PowerMap | Field/integral torsion comparison and `QuotientGroup.lift` of the $m$th-power homomorphism. Compose with `u`. | 30–60 |
| `split_residue_CRT` | Residues | Split quotient cardinality, `ZMod.ringEquivOfPrime`, local fraction reduction and integer CRT. An integer congruent to $1$ mod $D$ is coprime to $D$. | 65–140 |
| `fixed_conjugate` | Conjugacy | `aligned_lifts`, infinite fiber, `split_down`, `split_residue_CRT` and finite support in `N`. The hypothesis `hn` is on actual units. | 110–225 |
| `translates_descend` | Interpolation | Lagrange interpolation over the subfield and the coefficient of $(Z+z)^m$, then divide by the nonzero cast of $m$. | 55–105 |

To prove the two-prime discreteness step in `rational_primes`, another Lean route is to
intersect the unit log lattice with the line $\mathbb R C$. The pullback to $\mathbb R$
is a discrete subgroup if $C\ne0$, hence cyclic. Two nonzero logarithms in that subgroup
have rational ratio, contradicted by prime factorization after exponentiating. The direct
pigeonhole proof in Lemma 8 needs only density of integer combinations on that line.

For `fixed_conjugate`, specialize $D$ to the product of the absolute discriminants only in
the application. Induction on prime factors of $n$ gives `hn` from `rational_primes` and
`power_lift`. The local input `hU` follows by choosing a principal-unit representative by
`tame_first_units` and raising it to $m$. The statement exposes $\exists\sigma\,\forall x$.
A conclusion $\forall x\,\exists\sigma$ would be insufficient for descent.

### Returning to the graded ring

```lean
def HeightPreserving (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : Prop :=
  ∀ x, height L hH' (degOneEquiv φ hφ x) = height K hH x

def Induces (g : (K ≃+* L) × ℤˣ) (φ : MilnorKRel H ≃+* MilnorKRel H') : Prop :=
  ∃ h : H'.comap (Units.map (g.1 : K →* L)) = H,
    φ = if g.2 = 1 then mapEquiv g.1 h else (mapEquiv g.1 h).trans (negDeg H')

theorem full_roots_in_normal [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hS : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L))
    (hφ : IsGraded φ.toRingHom) (hh : HeightPreserving φ hφ le_rfl le_rfl) :
    ∃ g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

theorem quotient_roots (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded φ.toRingHom)
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) :
    ∃ (f : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L)) (hf : IsGraded f.toRingHom),
      ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ H') →
        degOneEquiv f hf (x : G K) = (y : G L) := by sorry

theorem subgroups_match (τ : K ≃+* L) (u : Kˣ ⧸ H ≃* Lˣ ⧸ H')
    (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) : H'.comap (Units.map (τ : K →* L)) = H := by sorry

theorem relative_no_twist (φ : MilnorKRel H ≃+* MilnorKRel H)
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K)
    (h : ∀ x y : Kˣ, degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) → y / x ∈ Mu K) :
    φ = RingEquiv.refl _ := by sorry

theorem unique_inducing {φ : MilnorKRel H ≃+* MilnorKRel H'} (hH' : H' ≤ Mu L)
    {a b : (K ≃+* L) × ℤˣ} (ha : Induces a φ) (hb : Induces b φ) : a = b := by sorry

theorem reconstruction_in_normal [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hs : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

theorem numberField_reconstruction (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

theorem inducing_preserves {φ : MilnorKRel H ≃+* MilnorKRel H'} {g : (K ≃+* L) × ℤˣ}
    (hg : Induces g φ) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) :
    ∃ hφ : IsGraded φ.toRingHom, HeightPreserving φ hφ hH hH' := by sorry
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `full_roots_in_normal` | FullRoots | A1, `degree_norms`, `rational_primes`, `power_lift`, `tame_first_units`, `fixed_conjugate`, `translates_descend`. Identify the two embedded images by equal dimension before comparing representatives in `Lˣ`. Extend equality on degree one by `ringHom_ext`. | 105–200 |
| `quotient_roots` | Relative | `MulEquiv.map_torsion`, torsion in the quotient, `MilnorKRel.lift` on generators. Build maps both ways by projecting transported generators and using the original Steinberg relations. Prove inverse identities and grading on generators. | 85–170 |
| `subgroups_match` | Relative | `degOneEquiv`'s group type suffices. Compare cardinalities of degree-one torsion groups. Use `IsCyclic.subgroup_eq_iff_card_eq` inside the root group. | 65–115 |
| `relative_no_twist` | Relative | `tame_first_units`, `faithful_roots`, `two_prime_CRT`. Choose two places of distinct good residue characteristics away from the support of each $x$. Kill the discrepancy on their principal units, then on $x$. | 80–155 |
| `unique_inducing` | Uniqueness | Evaluate on $2$ to distinguish signs. Kill target torsion by its order. The equality of powers on translates gives equality of the two polynomials (or their interpolants) and their linear-in-$x$ coefficients. | 55–105 |
| `reconstruction_in_normal` | Main | `full_roots_in_normal`, `quotient_roots`, `subgroups_match`, `relative_no_twist`, `unique_inducing`. Undo the field map and the sign before calling no-twist. | 65–120 |
| `numberField_reconstruction` | Main | Supply `common_normal` and `infinite_split` to `reconstruction_in_normal`. | 8–20 |
| `inducing_preserves` | Main | `isGraded_mapEquiv`, `isGraded_trans_negDeg`, `Height.logHeight₁_inv` and invariance of the local height sum under ring equivalences. | 35–80 |

`Induces` includes the exact `comap` equality required by `MilnorKRel.mapEquiv`. This is
equivalent to mapping $H$ onto $H'$. The witnesses of `∃!` are the field isomorphism and
the sign. Proof irrelevance handles the subgroup equality. On grade $n$ the second branch
has factor $(-1)^n$ by `MilnorKRel.negDeg_of_mem_grade`. For the trivial subgroup use
`botEquiv`. For the converse, reindex both prime ideals and complex embeddings along the
field isomorphism, or transport the normalized height from their common simple subfield.

### Negative example, independent of the reconstruction proofs

```lean
abbrev Gaussian := CyclotomicField 4 ℚ

theorem rational_square_zero (x y : Kˣ) :
    MilnorKQ.symbol (⊥ : Subgroup Kˣ) x y = 0 := by sorry

theorem gaussian_exchange :
    ∃ (i a b : Gaussianˣ) (v w : FinitePlace Gaussian) (u : G Gaussian ≃* G Gaussian),
      IsPrimitiveRoot (i : Gaussian) 4 ∧ (a : Gaussian) = 2 + i ∧ (b : Gaussian) = 2 - i ∧
      v ≠ w ∧ ordAt v a = 1 ∧ ordAt w b = 1 ∧
      (∀ x : Gaussianˣ, u (x : G Gaussian) =
        ((x * (b / a) ^ (ordAt v x - ordAt w x) : Gaussianˣ) : G Gaussian)) ∧
      (∀ x, height Gaussian le_rfl (u x) = height Gaussian le_rfl x) ∧
      (∃ f : MilnorKQ (Mu Gaussian) ≃ₐ[ℚ] MilnorKQ (Mu Gaussian),
        MilnorKQ.IsGraded f.toAlgHom ∧ ∀ x y : Gaussianˣ,
          u (x : G Gaussian) = (y : G Gaussian) →
          f (MilnorKQ.ι _ (VOf.cls _ (.ofMul x))) = MilnorKQ.ι _ (VOf.cls _ (.ofMul y))) ∧
      ¬ ∃ (f : MilnorKRel (Mu Gaussian) ≃+* MilnorKRel (Mu Gaussian))
          (hf : IsGraded f.toRingHom), degOneEquiv f hf = u := by sorry

end MilnorAlgDep.Heights
```

| Lemma | Module | Dependencies and proof | Lines |
|---|---|---|---:|
| `rational_square_zero` | GaussianExample | General number-field tame-kernel finiteness and torsion residue groups. `Kronecker/Tate` treats $\mathbb Q$. A general finite-kernel theorem was not found at the pin. | 30–65 after obtaining that arithmetic input. Formalizing the finiteness theorem itself is a separate project |
| `gaussian_exchange` | GaussianExample | `rational_square_zero`, prime factor orders at $2\pm i$, local height formulas, the tame at $(3+2i)$ and Gaussian arithmetic. | 200–410 after identifying $\mathbb Z[i]$ with the integer ring of `CyclotomicField 4 ℚ` |

The formula for `u` uses an integer power of $(2-i)/(2+i)$ and fixes all other prime
orders. On the rational ring modulo roots, generation and vanished products extend the
linear map and its inverse. `MilnorKQ.torsionEquiv` gives the absolute rational version.
The final conjunct already obstructs every signed field isomorphism since each has an
integral lift. Paper Lemma 14 gives the residue computation without a CRT search.

## Dependency graph, parallel packages and acceptance

Arrows point from prerequisites to consumers. W7 takes the split supply as an argument.
W4 discharges that argument only at the final unconditioned theorem.

```text
W0 → W1, W2, W4 (polynomial and common normal field), W5, W6, W8 (quotient and uniqueness)
W1 + W2 → W3 (A1)
W5.prime_good → W4.infinite_split
W3 + W5 + W6 → W7 (full roots, given an infinite split set)
W5 + W6 → W8.relative_no_twist
W7 + W8 relative lemmas → W8.reconstruction_in_normal
W4 + W8.reconstruction_in_normal → W8.numberField_reconstruction
```

| Package | Can start after | Deliverable and acceptance criterion |
|---|---|---|
| W0. Interfaces | Start | `Space`, `Defs`, `IntegralDefs`. Freeze the displayed definitions, order sign, representatives, embeddings and theorem signatures. Keep the geometry importable with only linear algebra and convexity. |
| W1. Geometry | W0 | `Geometry`. Prove `additive_similarity` for arbitrary infinite types with no arithmetic hypotheses, including uniqueness of the sign and permutation. |
| W2. Logarithms and units | W0 | `Coordinates`, `Realification`. Deliver the representative and pure-tensor equations, normalization bridge and bijective log map, including the Dirichlet rank-zero case. |
| W3. A1 | W1, W2 | `Places`. Prove `places_of_height` and `matched_orders` with exact scalar $c>0$. The Stage I entry point depends only on Mathlib and the Stage I modules. |
| W4. Split supply | W0 and W5's `prime_good` | `SplitPrimes`. For arbitrary finite Galois `N/ℚ` produce infinitely many distinct split rational primes and common normal embeddings for any `K,L`. The polynomial argument can start immediately. |
| W5. Arithmetic of places | W0 | `PrimePlaces`, `Residues`. Deliver `split_down`, correctly oriented `aligned_lifts`, both CRT lemmas and faithful good-prime reduction of roots. Test on a fractional unit at the selected place. |
| W6. Integral local test | W0 | `TameUnits`. Prove equality of the images of principal units in arbitrary valuation-unit quotients for both signs, including residue characteristic two. |
| W7. Full roots | W3, W5, W6. Interpolation and power lift can start at W0 | `RationalInputs`, `PowerMap`, `Conjugacy`, `Interpolation`, `FullRoots`. Prove `full_roots_in_normal` with the one automorphism chosen before its input. |
| W8. Relative descent and A2 | W0 for quotient and uniqueness, W5/W6 for no-twist, W4/W7 for assembly | `Relative`, `Uniqueness`, `Main`. Prove the unique signed pair, its converse, and the unconditional theorem for all root subgroups. Verify cases `⊥` and full torsion by specialization. |

Each completed package should build its own modules with no `sorry` and report the axioms
of its public theorems. The two target entry points should have only the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. The Gaussian example is a separate check
of the integral hypothesis and places no dependency on the positive results.

**Riskiest step.** W4 must find a prime avoiding the conductor exponent where the minimal
polynomial has a linear factor, then turn residue degree one into complete splitting in
the normal field. W5 must transport residue congruences of fractional elements through two
explicit embeddings into that field. The pin provides the individual arithmetic theorems
in several representations. If W4 stalls, Lemmas 7–13 of the proof still yield the checked
statement `reconstruction_in_normal`, given embeddings into a specified finite Galois
$N/\mathbb Q$ and an infinite set of split primes there. It retains arbitrary $H,H'$ and
uniqueness. If relative descent lags, `full_roots_in_normal` and `unique_inducing` already
give the full-root case. A1 can ship independently.
