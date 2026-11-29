# Formalizing height reconstruction for global function fields

**Implementation plan.** The [written proof](heights-function-fields.md) gives the mathematical
arguments and lemma numbers. Stage I ends at `places_of_height` and Stage II at
`reconstruction` and `inducing_isometry`. Both targets are unconditional for one-variable
function fields with exact finite constants. The arithmetic inputs for all genera are in
the pinned sources. The larger new proofs concern realification and lifting a collineation.

## Interfaces and verification

Use `MilnorAlgDep/Heights/FunctionField/`. The `lean` blocks below, concatenated in order,
form one scratch file, `Interfaces.lean`, under the following directory.

```text
/tmp/claude-1000/-home-adam-projects-autoformalization-MilnorAlgDep/e4cc3032-6a58-4ff5-8c17-e5c4aa32dd9f/scratchpad/kron/codex/plan-ffheights
```

From the worktree root, `lake env lean "$scratch/Interfaces.lean"` elaborated this file
against the built library. Here `scratch` denotes the displayed directory. The theorem and
construction placeholders are explicit `sorry`s. This checks their types together, including
the coercions, inference of ambient groups and the specialization examples. A second
file `StageI.lean` checks the Stage I prefix with the curve, projectivization and geometry
imports alone. The pin inventory below distinguishes source inspection from this elaboration.
The proof-only modules `RiemannRoch/ClassNumber`, `Place/BoundedDegree` and
`Consequences/HighDegree` have sources at the pin. The interface check needs only the
definitions occurring in their statements and uses existing build products.

| Component | Revision used |
|---|---|
| Project base | `3d18b856313b059f823877126c0fe85242ded42c` |
| Lean | `v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Tau Ceti | `fba9bfbf453bcf0d77efdde60fbce2376c2e35a8` |

For implementation, split the umbrella scratch imports at the module boundaries below.
Stage I gets `constUnits` from `MilnorAlgDep.Foundations.V` and the curve types from
`TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus`. Stage II imports the integral
ring API. Install stubs in their intended modules first so each proof package can build
against the same signatures. Keep the local depth setting for the nested quotient and
`Additive` instances in the tensor signature.

```lean
import MilnorAlgDep.Heights.Geometry
import MilnorAlgDep.Heights.TameUnits
import MilnorAlgDep.Heights.Uniqueness
import MilnorAlgDep.Kronecker.Integral.FunctionField.LemmaR
import MilnorAlgDep.Kronecker.Rational.CurveInterfaces
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.LinearAlgebra.Projectivization.Subspace

noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 10
open TauCeti AlgebraicGeometry MilnorAlgDep MilnorAlgDep.Heights MilnorAlgDep.MilnorKRel
open scoped TensorProduct
namespace MilnorAlgDep.Heights.FunctionField

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]
variable {H : Subgroup Kˣ} {J : Subgroup Lˣ}
```

## Stage I. Places, constants and scale

### Quotients and representatives

In `Defs.lean` use the intrinsic degree over the specified exact constants (Lemma 1).
`PG` is the group of projective points. Its elements are classes of field units. For a user
starting with `B : Subgroup kˣ`, take `H := B.map (Units.map (algebraMap k K : k →* K))`,
which lies in the range defining `constUnits k K`. The order sign is positive at a zero.
`poleHeight` uses a quotient representative and `poleHeight_mk` supplies the independence
proof needed by every consumer. The tower test uses the local-degree identity in its
cross-multiplied form and includes inseparable finite extensions. `Scales` supports both
levels of the quotient. For F1 the equivalence in the uniqueness clause below characterizes
the pair by orders alone.

```lean
abbrev PG (k K : Type*) [Field k] [Field K] [Algebra k K] := Kˣ ⧸ constUnits k K

def poleHeight (hK : IsFunctionField k K) (_hH : H ≤ constUnits k K) (z : Kˣ ⧸ H) : ℝ :=
  (Divisor.degree (Divisor.poles hK z.out) : ℝ)

theorem poleHeight_mk (hK : IsFunctionField k K) (hH : H ≤ constUnits k K) (x : Kˣ) :
    poleHeight hK hH (x : Kˣ ⧸ H) = (Divisor.degree (Divisor.poles hK x) : ℝ) := by sorry

theorem poleHeight_eq_finrank (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    (hH : H ≤ constUnits k K) (x : Kˣ) (hx : x ∉ constUnits k K) :
    poleHeight hK hH (x : Kˣ ⧸ H) =
      (Module.finrank (IntermediateField.adjoin k ({(x : K)} : Set K)) K : ℝ) := by sorry

theorem poleHeight_tower [Algebra k l] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [IsScalarTower k l L] [FiniteDimensional k l] [FiniteDimensional K L]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (x : Kˣ) :
    (Module.finrank k l : ℝ) *
      poleHeight hL le_rfl (Units.map (algebraMap K L : K →* L) x : PG l L) =
      (Module.finrank K L : ℝ) * poleHeight hK le_rfl (x : PG k K) := by sorry

def ordClass (P : Place k K) (x : PG k K) : ℤ := P.ord (x.out : K)

theorem ordClass_mk (P : Place k K) (x : Kˣ) :
    ordClass P (x : PG k K) = P.ord (x : K) := by sorry

abbrev Action (k K l L : Type*) [Field k] [Field K] [Field l] [Field L]
    [Algebra k K] [Algebra l L] := (Place k K ≃ Place l L) × ℤˣ

def Orders (u : PG k K ≃* PG l L) (a : Action k K l L) : Prop :=
  ∀ P x, ordClass (a.1 P) (u x) = (a.2 : ℤ) * ordClass P x

def Scales (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L)
    (u : Kˣ ⧸ H ≃* Lˣ ⧸ J) (c : ℝ) : Prop :=
  ∀ x, poleHeight hL hJ (u x) = c * poleHeight hK hH x
```

### The divisor subgroup and its realification

In `Lattice.lean` prove Lemmas 2–3. Compose `Divisor.principalHom` with restriction to the
degree kernel, then descend modulo constants. The range equality and surjectivity of
`Divisor.degreeZeroClassHom` identify the index with the size of its target. Multiplying a
class by the cardinality of the finite kernel of `degreeClass` kills it, so the principal
multiple required below exists. Notice the two distinct kernels in this argument.

For injectivity after tensoring, compose the injective `divMap` with the inclusion into
all divisors and apply flatness over the integers. Identify the tensor of all divisors with
real finitely supported functions and multiply coordinate $P$ by $-d_P$. For surjectivity
one can avoid a kernel base-change API. Fix $O$ and for $P\ne O$ use
$d_O[P]-d_P[O]$. Its degree is zero, and a positive multiple is principal. Its weighted
vector is a nonzero real multiple of $e_P-e_O$. Every vector $a$ in `X` is
$\sum_P a_P(e_P-e_O)$ since $\sum_P a_P=0$. Thus the range contains the entire space.
No choice of a degree-one place or uniform exponent enters `realification`.

```lean
def PrincipalMultiples (hK : IsFunctionField k K) : Prop :=
  ∀ D : Divisor k K, Divisor.degree D = 0 →
    ∃ (n : ℕ) (x : Kˣ), 0 < n ∧ Divisor.principal hK x = n • D

theorem principalMultiples [Finite k] (hK : IsFunctionField k K) :
    PrincipalMultiples hK := by sorry

def divMap (hK : IsFunctionField k K) :
    Additive (PG k K) →+ (Divisor.degree (k := k) (F := K)).ker := by sorry

theorem divMap_mk (hK : IsFunctionField k K) (x : Kˣ) :
    (divMap hK (.ofMul (x : PG k K)) : Divisor k K) = Divisor.principal hK x := by sorry

theorem lattice (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) :
    Function.Injective (divMap hK) ∧
      (divMap hK).range = (Divisor.degreeZeroClassHom hK).ker := by sorry

theorem lattice_index [Finite k] (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K) :
    (divMap hK).range.FiniteIndex ∧
      (divMap hK).range.index = Nat.card (Divisor.degreeClass hK).ker := by sorry

def logVector (hK : IsFunctionField k K) : Additive (PG k K) →+ X (Place k K) := by sorry

theorem logVector_apply (hK : IsFunctionField k K) (x : PG k K) (P : Place k K) :
    (logVector hK (.ofMul x)).val P = -(P.degree : ℝ) * ordClass P x := by sorry

theorem mass_logVector (hK : IsFunctionField k K) (x : PG k K) :
    mass (logVector hK (.ofMul x)) = poleHeight hK le_rfl x := by sorry

theorem realification (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    (hM : PrincipalMultiples hK) :
    ∃ E : (ℝ ⊗[ℤ] Additive (PG k K)) ≃ₗ[ℝ] X (Place k K),
      ∀ x, E (1 ⊗ₜ[ℤ] x) = logVector hK x := by sorry
```

### Extending the mass identity

`SpanMass.lean` in the parent `Heights/` directory should contain the generic span lemma.
Move the proof of the private `Places.continuous_mass_sum` there and adapt the denominator
and density proof of `Places.mass_sum_log` to an arbitrary additive homomorphism. Leave the
existing number-field `Heights.extend_similarity` signature in place and have its proof use
the generic result. The declaration starting with `_root_` below is the new public signature.

`Places.lean` in the function-field directory conjugates the tensor equivalence by the two
realifications, as in the existing `Heights/Places.lean`. Install `Place.infinite hK` and
its target analogue locally to call `Heights.additive_similarity`. To remove the weights,
evaluate at source and target uniformizers, obtaining both divisibilities between the
coordinate lattices, or identify their least positive elements directly. Lemma 4 proves
uniqueness already for `Orders`. A candidate for this predicate need not supply degrees.

```lean
theorem _root_.MilnorAlgDep.Heights.mass_on_span {I T A : Type*} [AddCommGroup A] (f : A →+ X I)
    (hf : Submodule.span ℝ (Set.range f) = ⊤) (E : X I ≃ₗ[ℝ] X T) {c : ℝ}
    (hc : ∀ x, mass (E (f x)) = c * mass (f x)) : ∀ z, mass (E z) = c * mass z := by sorry

theorem extend_mass (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hM : PrincipalMultiples hK) (hN : PrincipalMultiples hL)
    (u : PG k K ≃* PG l L) {c : ℝ} (h : Scales hK hL le_rfl le_rfl u c) :
    ∃ E : X (Place k K) ≃ₗ[ℝ] X (Place l L),
      (∀ x, E (logVector hK (.ofMul x)) = logVector hL (.ofMul (u x))) ∧
      ∀ z, mass (E z) = c * mass z := by sorry

theorem scaled_places (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hM : PrincipalMultiples hK) (hN : PrincipalMultiples hL)
    (u : PG k K ≃* PG l L) {c : ℝ} (hc : 0 < c) (h : Scales hK hL le_rfl le_rfl u c) :
    ∃ a : Action k K l L, (∀ b, Orders u b ↔ b = a) ∧
      ∀ P, ((a.1 P).degree : ℝ) = c * P.degree := by sorry
```

### Counting and the Stage I entry point

`Counts.lean` identifies projective sections inside the multiplicative quotient. Build
`projectivePoints` by sending a unit to the point of its underlying nonzero vector.
Its inverse sends any nonzero representative to its unit class. The equivalence of the
two relations follows from `mem_constUnits` and the scalar test for equality of projective
points. Restrict to the subspace of sections using the order inequalities for nonzero inputs.
To implement `sections_equiv` send $x$ to $(ux)^s$ where $s=a.2$. This removes the sign,
and reindexing the inequalities suffices for a bijection of sets.

Apply `Projectivization.card_of_finrank` in the source and target. In `count_tail`, work
in $\mathbb Q$ after taking $j$ so large that the integer dimensions are positive. Write
$j=j_0+n$ to express the two numerator powers as fixed factors times $(q^d)^n$ and
$(Q^e)^n$. Use three consecutive counts, cancel the nonzero first difference, then recover
$q$ from the constant term of the recurrence (Lemma 5). The explicit `toNat` converts the
*whole integer dimension* only when forming a range. Positivity permits conversion back.
`StageI.lean` in the library should combine `scaled_places` with `count_invariants` and
the available `LargeRR` witnesses.

```lean
def sections (D : Divisor k K) := {x : PG k K | ∀ P, -D P ≤ ordClass P x}

def projectivePoints : PG k K ≃ Projectivization k K := by sorry

theorem projectivePoints_mk (x : Kˣ) :
    projectivePoints (x : PG k K) = Projectivization.mk k (x : K) x.ne_zero := by sorry

def sectionPoints (D : Divisor k K) : sections D ≃ Projectivization k (riemannRochSpace D) :=
  by sorry

theorem sections_card [Finite k] (hK : IsFunctionField k K) (D : Divisor k K) :
    Nat.card (sections D) = ∑ i ∈ Finset.range (Divisor.dim D), Nat.card k ^ i := by sorry

theorem sections_equiv (u : PG k K ≃* PG l L) (a : Action k K l L) (h : Orders u a)
    (D : Divisor k K) : Nonempty (sections D ≃ sections (Finsupp.domCongr a.1 D)) := by sorry

def LargeRR (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ N : ℤ, ∀ D : Divisor k K, N ≤ Divisor.degree D →
    (Divisor.dim D : ℤ) = Divisor.degree D + 1 - genus k K

theorem count_tail {q Q d e g G : ℕ} (hq : 1 < q) (hQ : 1 < Q) (hd : 0 < d) (he : 0 < e)
    (h : ∃ N : ℕ, ∀ j ≥ N,
      (∑ i ∈ Finset.range ((j : ℤ) * d + 1 - g).toNat, q ^ i) =
        ∑ i ∈ Finset.range ((j : ℤ) * e + 1 - G).toNat, Q ^ i) :
    q = Q ∧ d = e ∧ g = G := by sorry

theorem count_invariants [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (rK : LargeRR k K) (rL : LargeRR l L)
    (u : PG k K ≃* PG l L) (a : Action k K l L) (ha : Orders u a) :
    Nat.card k = Nat.card l ∧ genus k K = genus l L ∧ ∀ P, (a.1 P).degree = P.degree := by sorry

theorem places_of_height [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) {c : ℝ} (hc : 0 < c) (h : Scales hK hL le_rfl le_rfl u c) :
    c = 1 ∧ Nat.card k = Nat.card l ∧ genus k K = genus l L ∧
      ∃ a : Action k K l L, (∀ b, Orders u b ↔ b = a) ∧
        ∀ P, (a.1 P).degree = P.degree := by sorry
```

## Stage II. Integral reconstruction

### Evaluation with a simple pole allowed

`Evaluation.lean` proves Lemma 9. Use `value` only after proving regularity at $W$.
On $\mathcal L(P)$ this follows from $P\ne W$ and `mem_riemannRochSpace_iff`.
Restrict the residue map on $W$-integers or the public map on filtration level zero with
multiplier $1$. Subtracting $[W]$ changes only the inequality at $W$. Split off the zero
section since `Place.ord 0 = 0`. The kernel below is a comap into the *domain* of the map.
Use the inclusion of $\mathcal L(P-W)$ to identify its finrank with that of the comap.
Derive `evalAt_surjective_of_dim` by rank–nullity and then `evalAt_surjective` by two
applications of high-degree equality. All degree subtraction in the bound takes place in
$\mathbb Z$. For `large_auxiliary` remove the finite set of places of degree at most a
natural bound exceeding both $d_W$ and $N+d_W$.

```lean

def evalAt {P W : Place k K} (hPW : P ≠ W) :
    riemannRochSpace (WeilDivisor.ofPoint P) →ₗ[k] W.ResidueField := by sorry

theorem evalAt_apply {P W : Place k K} (hPW : P ≠ W)
    (z : riemannRochSpace (WeilDivisor.ofPoint P)) :
    evalAt hPW z = Kronecker.RationalCurve.value W (z : K) := by sorry

theorem ker_evalAt {P W : Place k K} (hPW : P ≠ W) :
    (evalAt hPW).ker = (riemannRochSpace (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W)).comap
      (riemannRochSpace (WeilDivisor.ofPoint P)).subtype := by sorry

theorem evalAt_surjective_of_dim (hK : IsFunctionField k K) {P W : Place k K} (hPW : P ≠ W)
    (hd : Divisor.dim (WeilDivisor.ofPoint P) =
      Divisor.dim (WeilDivisor.ofPoint P - WeilDivisor.ofPoint W) + W.degree) :
    Function.Surjective (evalAt hPW) := by sorry

theorem evalAt_surjective (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    {P W : Place k K} (hPW : P ≠ W)
    (hd : 2 * (genus k K : ℤ) - 1 ≤ (P.degree : ℤ) - (W.degree : ℤ)) :
    Function.Surjective (evalAt hPW) := by sorry

theorem large_auxiliary [Finite k] (hK : IsFunctionField k K) (W : Place k K) (N : ℤ) :
    ∃ P : Place k K, P ≠ W ∧ N ≤ (P.degree : ℤ) - (W.degree : ℤ) := by sorry
```

### Principal units, sampling and lines

`Lines.lean` takes a positively oriented correspondence as input. First wrap
`Heights.tame_first_units` with `Place.valuation_surjective`, triviality on constants and
`ordClass_mk`. The output `FirstUnits` concerns quotient images of principal units.
`matching_residues` uses the equality of two *source* residues and gives a scalar *inside
the target* residue field. It allows arbitrary representatives. At a simple pole use the
first-unit image directly on $(1+x)/x$. The difference after cancellation lies in
$\mathcal L(0)$ and the two distinct projective points force the constant to be nonzero.

For general $x$, delete its poles and the zeros of $x-a$ for the finitely many $a\in k$.
For every surviving $W$ choose a fresh auxiliary place *relative to $W$*, then any lift in
$\mathcal L(P)$ of $x(W)$. These places need not be distinct as $W$ varies. Apply the
residue lemma twice and `simple_pole` once. If every pair $(A,B)$ failed globally, the
finitely many nonzero functions $b-Ay-B$ would have a finite union of zero sets. The
sampling identity puts every surviving target place in this union. This version avoids
choosing an infinite subsequence in Lean. Prove `lines_of_translates` on representatives,
including coincident endpoints in `OnLine`. For distinct endpoints, multiplication by
the inverse of the first endpoint reduces the other points to $1+t x$ as in Lemma 11.

```lean
def FirstUnits (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) : Prop :=
  ∀ P, (U1image P.valuation (constUnits k K)).map u.toMonoidHom =
    U1image (π P).valuation (constUnits l L)

theorem firstUnits_of_orders
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) (a : Action k K l L) (ha : Orders (degOneEquiv φ hφ) a) :
    FirstUnits (degOneEquiv φ hφ) a.1 := by sorry

theorem matching_residues (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L)
    (ho : Orders u (π, 1)) (hu : FirstUnits u π) (W : Place k K)
    (x z : Kˣ) (y b : Lˣ) (hx : W.ord (x : K) = 0) (hz : W.ord (z : K) = 0)
    (hv : Kronecker.RationalCurve.value W (x : K) = Kronecker.RationalCurve.value W (z : K))
    (hy : u (x : PG k K) = (y : PG l L)) (hb : u (z : PG k K) = (b : PG l L)) :
    ∃ a : lˣ, Kronecker.RationalCurve.value (π W) (y : L) =
      algebraMap l (π W).ResidueField (a : l) * Kronecker.RationalCurve.value (π W) (b : L) :=
  by sorry

def AffinePair (y b : Lˣ) (l : Type*) [Field l] [Algebra l L] : Prop :=
  ∃ A B : lˣ, (b : L) = algebraMap l L (A : l) * (y : L) + algebraMap l L (B : l)

def Translates (u : PG k K ≃* PG l L) : Prop :=
  ∀ (x z : Kˣ) (y b : Lˣ), x ∉ constUnits k K → (z : K) = 1 + (x : K) →
    u (x : PG k K) = (y : PG l L) → u (z : PG k K) = (b : PG l L) → AffinePair y b l

theorem simple_pole (hL : IsFunctionField l L) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) (P : Place k K) (x z : Kˣ) (y b : Lˣ)
    (hx : P.ord (x : K) = -1) (hr : (x : K) ∈ riemannRochSpace (WeilDivisor.ofPoint P))
    (hz : (z : K) = 1 + (x : K)) (hy : u (x : PG k K) = (y : PG l L))
    (hb : u (z : PG k K) = (b : PG l L)) : AffinePair y b l := by sorry

theorem sampled_translates [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) : Translates u := by sorry

def OnLine (a b z : PG k K) : Prop :=
  (z.out : K) ∈ Submodule.span k ({(a.out : K), (b.out : K)} : Set K)

def Lines (u : PG k K ≃* PG l L) : Prop :=
  ∀ a b z, OnLine a b z ↔ OnLine (u a) (u b) (u z)

theorem lines_of_translates (u : PG k K ≃* PG l L) (h : Translates u)
    (hi : Translates u.symm) : Lines u := by sorry
```

### Lifting a multiplicative collineation

`ProjectiveLift.lean` needs neither a valuation nor Milnor theory. Freeze the affine chart
lemma as a separate target for testing in characteristic two. In its hypothesis the entire
affine line is a set, and all parallel translates have the same target direction. For
$v=0$ the asserted image equality is automatic. For independent $v,w$, their two lines
through the origin have independent image directions by injectivity and surjectivity
onto each line. Now implement the parallelogram and scalar comparisons of Lemma 12.

For `semilinear_lift`, the inverse of the point bijection also preserves lines. Taking the
cone of a line-closed point set gives a submodule. Transfer a coatom (a maximal proper
submodule), and choose complementary lines at an origin and its image. One can choose
the origin $[1]$ by taking a complement of the span of $1$ and its matched hyperplane.
Unique affine coordinates then realize the complement of the projective hyperplane.
The direction at infinity gives exactly `hp` below, including for two-point affine lines.
`IsFunctionField.exists_transcendental` supplies independent powers, so a hyperplane has
two independent vectors even in genus zero. Homogenize the result on the entire space.

`Represents` describes the actual action on all unit classes without assigning a projective
point to zero. Multiplication follows by scalar comparison on independent vectors and their
sum, then evaluation at $1$. The same comparison gives uniqueness for an arbitrary second
field isomorphism satisfying `Represents`, since it too is additive and has the same action
on points. Its companion need not be specified in advance.

```lean
def Represents (u : PG k K ≃* PG l L) (f : K → L) : Prop :=
  ∀ x : Kˣ, ∃ y : Lˣ, (y : L) = f (x : K) ∧ u (x : PG k K) = (y : PG l L)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

theorem affine_chart_lift {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module l W] (hd : ∃ a b : V, LinearIndependent k ![a, b])
    (f : V ≃ W) (h0 : f 0 = 0)
    (hp : ∀ a v : V, f '' (Set.range fun t : k ↦ a + t • v) =
      Set.range fun t : l ↦ f a + t • f v) :
    ∃ (θ : k ≃+* l) (S : V ≃ₛₗ[(θ : k →+* l)] W), ∀ x, S x = f x := by sorry

theorem semilinear_lift (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃ (θ : k ≃+* l) (S : K ≃ₛₗ[(θ : k →+* l)] L), S 1 = 1 ∧ Represents u S := by sorry

theorem field_of_lines (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃! σ : K ≃+* L, Represents u σ := by sorry
```

### Relative descent and the Stage II entry points

`Relative.lean` in the function-field directory handles the smaller quotients.
`constUnits_eq_mu` comes from exactness and finiteness. For the inclusion of torsion in
constants use a positive power equal to $1$. Conversely the image of a finite unit group
is torsion. This also gives `Finite (Mu L)` by rewriting. In `Heights/Relative.lean`
factor `subgroups_match` through the following `subgroups_match_finite`, using its existing
private torsion/index lemma. The old number-field theorem supplies `Relative.finite_roots L`
and calls the new lemma with the same conclusions and hypotheses as before.

`two_place_factor` uses any two distinct places outside the support of the divisor of $x$.
Apply simultaneous evaluation indexed by `Fin 2` with residues $1$ and $1/x(W)$.
For `no_twist` use the ratio character in Lemma 13. A constant class in the first-unit
image is trivial by injectivity of the constant field embedding in the residue field.
The factorization kills the character on an arbitrary unit.

`Main.lean` descends by `Heights.quotient_roots` after rewriting both subgroup equalities.
Its implication on representatives lets us lift the degree-one image upstairs and apply
`poleHeight_mk` on both quotients. Apply F1, compose with the grading sign to orient both
the ring map and its inverse, and obtain `signed_lines`. The field isomorphism now comes
from `field_of_lines`. By `field_constants` any other inducing field map gives a semilinear
place transport with positive order orientation. F1 fixes the sign, and projective uniqueness
fixes the field map. Undo the signed field map upstairs and apply `no_twist`. For the
converse, use semilinear transport of divisors and their degrees. `Induces` compares *ring
equivalences* and contains the comap equality for $H,J$ in its definition. Thus the
statement below already gives the action in every degree.

```lean
theorem constUnits_eq_mu [Finite k] (exK : IsIntegrallyClosedIn k K) :
    constUnits k K = Mu K := by sorry

theorem _root_.MilnorAlgDep.Heights.subgroups_match_finite [Finite (Mu L)] (σ : K ≃+* L) (u : Kˣ ⧸ H ≃* Lˣ ⧸ J)
    (hH : H ≤ Mu K) (hJ : J ≤ Mu L) : J.comap (Units.map (σ : K →* L)) = H := by sorry

theorem two_place_factor (hK : IsFunctionField k K) (x : Kˣ) :
    ∃ (P W : Place k K) (a : Kˣ), P ≠ W ∧ a ∈ MilnorK.principalUnits P.valuation ∧
      a * x ∈ MilnorK.principalUnits W.valuation := by sorry

theorem no_twist (hK : IsFunctionField k K) (hH : H ≤ constUnits k K)
    (φ : MilnorKRel H ≃+* MilnorKRel H) (hφ : IsGraded φ.toRingHom)
    (hid : ∀ (x y : Kˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) →
      (x : PG k K) = (y : PG k K)) : φ = RingEquiv.refl _ := by sorry

theorem field_constants [Finite k] [Finite l] (exK : IsIntegrallyClosedIn k K)
    (exL : IsIntegrallyClosedIn l L) (σ : K ≃+* L) :
    ∃ θ : k ≃+* l, ∀ a, σ (algebraMap k K a) = algebraMap l L (θ a) := by sorry

theorem signed_lines [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃ (s : ℤˣ) (u : PG k K ≃* PG l L),
      (∀ x, u x = (degOneEquiv φ hφ x) ^ (s : ℤ)) ∧ Lines u := by sorry

theorem full_reconstruction [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

theorem reconstruction [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (φ : MilnorKRel H ≃+* MilnorKRel J)
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL hH hJ (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by sorry

theorem inducing_isometry [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (g : (K ≃+* L) × ℤˣ)
    (hsub : J.comap (Units.map (g.1 : K →* L)) = H) :
    ∃ (φ : MilnorKRel H ≃+* MilnorKRel J) (hφ : IsGraded φ.toRingHom),
      Induces g φ ∧ Scales hK hL hH hJ (degOneEquiv φ hφ) 1 := by sorry
```

### Specializations

These applications check embedding a subgroup of the constants in the ambient units,
the rational-function case in characteristic two and the absolute subgroup in degree one.
Their proofs check use of the proposed interfaces.
`full_reconstruction` above is also the other endpoint of subgroup descent.

```lean
example (B : Subgroup kˣ) :
    B.map (Units.map (algebraMap k K : k →* K)) ≤ constUnits k K := by
  rintro _ ⟨x, _, rfl⟩
  exact ⟨x, rfl⟩

example (u : PG (ZMod 2) (RatFunc (ZMod 2)) ≃* PG l L) [Finite l]
    (hL : IsFunctionField l L) (exL : IsIntegrallyClosedIn l L) {c : ℝ} (hc : 0 < c)
    (h : Scales (IsFunctionField.ratFunc (ZMod 2)) hL le_rfl le_rfl u c) : c = 1 :=
  (places_of_height (IsFunctionField.ratFunc _) hL (by infer_instance) exL u hc h).1

example [Finite k] [Finite l] (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (⊥ : Subgroup Kˣ) ≃+* MilnorKRel (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toRingHom) (h : Scales hK hL bot_le bot_le (degOneEquiv φ hφ) 1) :
    ∃! g : (K ≃+* L) × ℤˣ, Induces g φ :=
  (reconstruction hK hL exK exL bot_le bot_le φ hφ zero_lt_one h).2

end MilnorAlgDep.Heights.FunctionField
```

## Inputs at the pin

In the first table paths are relative to `TauCeti/FieldTheory/FunctionField/` inside the
Tau Ceti package. Prefix every declaration in its middle column with `TauCeti.`.
These are arithmetic facts about the installed sources. A `Finite` conclusion is often a
theorem applied to `hK`, so introduce it with `letI` where a downstream API expects it.

| File | Declaration(s) | What the proof uses |
|---|---|---|
| `Basic.lean` | `IsFunctionField`, `IsFunctionField.exists_transcendental`, `IsFunctionField.finiteDimensional_adjoin`, `IsFunctionField.ratFunc` | Existential transcendental parameter with a finite extension of its simple field. No parameter in F1 or F2. |
| `Place/Basic.lean` | `Place.valuation`, `Place.valuation_surjective`, `Place.ord`, `Place.ord_valuation`, `Place.ord_algebraMap`, `Place.exists_ne_zero_ord_eq`, `Place.mem_unitGroup_iff_ord_eq_zero` | Surjective multiplicative valuation to `ℤᵐ⁰`, additive order on field elements, triviality on constants and a nonzero representative of order one. |
| `Place/Basic.lean` | `Place.ResidueField`, `Place.degree`, `Place.algebraMap_residueField`, `Place.mem_integers_iff_ord_nonneg`, `Place.residue_eq_zero_iff_valuation_lt_one`, `Place.residue_eq_zero_iff_ord_pos` | Constant embedding in the residue field, evaluation on regular elements, positive order for nonzero elements of its kernel. |
| `Place/Degree.lean` | `Place.finiteDimensional_residueField`, `Place.one_le_degree_of_isFunctionField` | Residue dimension is the place degree and is positive. |
| `Place/Zeros.lean`, `Place/Existence.lean`, `Place/BoundedDegree.lean` respectively | `Place.finite_setOf_ord_ne_zero`, `Place.infinite`, `Place.finite_setOf_degree_le` | Finite support on each input, infinitely many places, finite set of degree at most a given natural number over a finite base. Together these supply arbitrarily large auxiliary degrees. |
| `Divisor/Basic.lean` | `Divisor`, `Divisor.degree`, `Divisor.degree_eq_sum_support`, `Divisor.degree_ofPoint`, `Divisor.degree_zsmul`, `Divisor.degree_sub` | Divisors are Weil divisors on the type of places, with weighted integer degree. The point constructor is `AlgebraicGeometry.WeilDivisor.ofPoint` in `TauCeti/AlgebraicGeometry/WeilDivisor/Basic.lean`. |
| `Divisor/Principal.lean` | `Divisor.principalHom`, `Divisor.principal`, `Divisor.coeff_principal`, `Divisor.principal_eq_zero_iff`, `Divisor.poles`, `Divisor.coeff_poles`, `Divisor.poles_eq_zeros_inv` | The homomorphism starts on `Additive Kˣ`. Its kernel description takes both `hK` and `exK`. The coefficient of the pole divisor is the positive part of the negative order. |
| `Divisor/ProductFormula.lean` | `Divisor.degree_principal`, `Divisor.degree_poles`, `Divisor.degree_zeros_eq_degree_poles`, `Divisor.degreeClass`, `Divisor.degreeZeroClassHom`, `Divisor.degreeZeroClassHom_surjective`, `Divisor.degreeZeroClassHom_eq_zero_iff` | Product formula, full extension degree for transcendental inputs, and the map from the degree kernel onto the kernel in the class group with principality criterion. |
| `Divisor/Conorm.lean` | `Divisor.conorm_poles`, `Divisor.finrank_mul_degree_conorm` | Direct proof of the tower test, with both scalar towers and no separability requirement. Rewrite with the former, apply the latter, cast from integers. |
| `RiemannRoch/ClassNumber.lean` | `Divisor.finite_setOf_nonneg_degree_le`, `Divisor.finite_ker_degreeClass` | Finiteness for effective divisors of bounded degree and for `(Divisor.degreeClass hK).ker`. Neither a Jacobian nor finiteness of the whole class group is an input. |
| `RiemannRoch/Basic.lean` | `riemannRochSpace`, `Divisor.dim`, `mem_riemannRochSpace_iff_neg_le_ord`, `mem_riemannRochSpace_iff`, `riemannRochSpace_mono`, `finiteDimensional_riemannRochSpace`, `riemannRochSpace_zero_of_isIntegrallyClosedIn` | The space is a submodule of the ambient field. The order description requires a nonzero input. The zero divisor gives exactly the range of the constant linear map. |
| `RiemannRoch/Genus.lean` | `genus`, `Divisor.degree_add_one_sub_genus_le_dim`, `exists_forall_dim_eq_degree_add_one_sub_genus` | Riemann's lower bound and a **uniform eventual equality** for arbitrary divisors over exact constants. The last statement gives `LargeRR` directly. |
| `Consequences/HighDegree.lean` | `Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree` | Takes `hK`, `exK` and the bound `2 * (genus k K : ℤ) - 1 ≤ Divisor.degree D`. Delivers an equality in integers for arbitrary exact constants. |
| `Place/Filtration.lean` | `Place.filtrationResidue`, `Place.filtrationResidue_apply`, `Place.filtrationResidue_eq_zero_iff` | Public linear map and kernel criterion on a local filtration step. The space-restricted `residueEval` and `ker_residueEval` in `RiemannRoch/Basic.lean` are private. Specializing their construction at $D=P-W$, multiplier $1$, gives ordinary evaluation at $W$. |
| `Place/Approximation.lean` | `Place.exists_forall_ord_sub_eq`, `Place.exists_forall_residue_eq` | Weak approximation and simultaneous residues at a finite injective family of places. The latter returns global integrality at the selected places together with residue equalities. |
| `Consequences/StrongApproximation.lean` | `Place.exists_forall_mem_ord_sub_eq_and_forall_mem_integers` | Strong approximation is present too. It prescribes orders of differences on a finite subset of a proper set of places and integrality on the rest of that set. It supplies no bound of one on an outside pole. |
| `Place/Equiv.lean` | `Place.equivOfRingEquiv`, `Place.ord_equivOfRingEquiv`, `Place.degree_equivOfRingEquiv` | Takes a constant equivalence, an ambient ring equivalence and their commutation with the two algebra maps. Transport goes from source places to target places. |
| `Divisor/Equiv.lean` | `Divisor.degree_domCongr_equivOfRingEquiv`, `Divisor.domCongr_equivOfRingEquiv_principal` | Degree invariance and transport of principal divisors. Transport of poles follows coefficientwise or by taking the negative part. |
| `Place/RatFunc/Basic.lean`, `Divisor/RatFunc.lean`, `RiemannRoch/RatFunc.lean` | `Place.ratFuncEquivMonicIrreducible`, `Place.ratFuncDegreeOneEquiv`, `Divisor.degree_poles_eq_max_natDegree`, `genus_ratFunc`, `Divisor.dim_ratFunc`, `Divisor.ker_degreeClass_ratFunc_eq_bot` | Rational-field checks and independent class-group and dimension inputs for the genus-zero specialization. `TauCeti.isIntegrallyClosedIn_ratFunc` is in `TauCeti/FieldTheory/RatFunc/Transcendental.lean`. |

The next table gives the Mathlib inputs behind the proposed proof routes. Paths are relative
to `Mathlib/`. Ordinary quotient, scalar, finite-set and linear-map operations use their
standard APIs. No theorem classifying arbitrary projective collineations was located at the pin.

| File | Declaration(s) | Application |
|---|---|---|
| `RingTheory/IntegralClosure/IntegrallyClosed.lean`, `RingTheory/Algebraic/Integral.lean` | `IsIntegrallyClosedIn`, `isAlgebraic_iff_isIntegral` | Exactness of the finite constants in the field. |
| `GroupTheory/Index.lean` | `AddSubgroup.index_ker`, `AddSubgroup.finiteIndex_ker` | Rewrite the divisor range by the class-map kernel and use surjectivity to identify its range with its target. |
| `GroupTheory/OrderOfElement.lean` | `card_nsmul_eq_zero'`, `pow_card_eq_one'` | Annihilate a degree-zero class by the group cardinality, or kill a constant unit by its finite order. |
| `RingTheory/Flat/TorsionFree.lean`, `RingTheory/Flat/Basic.lean` | `Module.Flat` instance over a Dedekind domain for torsion-free modules, `Module.Flat.lTensor_preserves_injective_linearMap`, `Module.Flat.iff_lTensor_exact` | Tensor injectively over `ℤ` with `ℝ`. Applying the injectivity lemma to the composite into divisors suffices for the root-vector surjectivity proof. |
| `LinearAlgebra/DirectSum/Finsupp.lean`, `LinearAlgebra/TensorProduct/Tower.lean` | `TensorProduct.finsuppScalarRight`, `TensorProduct.finsuppScalarRight_apply_tmul_apply`, `TensorProduct.AlgebraTensorModule.congr` | Identify the tensor of finitely supported integer coordinates and tensor the additive group equivalence. |
| `RingTheory/Localization/Integer.lean`, `Topology/Algebra/Order/Archimedean.lean`, `Topology/NhdsWithin.lean`, `Topology/DenseEmbedding.lean` | `IsLocalization.exist_integer_multiples_of_finite`, `Rat.denseRange_cast`, `DenseRange.piMap`, `isClosed_property` | Clear one positive denominator and extend an identity on rational tuples. The finite-support continuity proof is in the existing number-field module. |
| `Data/Finsupp/Basic.lean` | `Finsupp.domCongr` | Reindex divisor coefficients through a place equivalence before a field map is known. |
| `LinearAlgebra/Projectivization/Basic.lean`, `LinearAlgebra/Projectivization/Cardinality.lean` | `Projectivization.mk`, `Projectivization.mk_eq_mk_iff`, `Projectivization.equivQuotientOrbitRel`, `Projectivization.card_of_finrank` | Projective points and the geometric-sum cardinality. The group quotient and the scalar orbit quotient need a short equivalence. |
| `LinearAlgebra/FiniteDimensional/Lemmas.lean` | `LinearMap.finrank_range_add_finrank_ker` | Rank–nullity on the restriction of evaluation. |
| `LinearAlgebra/Projectivization/Subspace.lean`, `LinearAlgebra/Projectivization/Collinear.lean` | `Projectivization.Subspace.submodule`, `Projectivization.IsCollinear` | Order isomorphism with submodules and a collinearity predicate valid in infinite dimension. The predicate `OnLine` fixes the two endpoints. |
| `LinearAlgebra/Basis/VectorSpace.lean`, `Algebra/Ring/CompTypeclasses.lean` | `Submodule.exists_isCompl`, `RingHomInvPair.of_ringEquiv`, `RingHomInvPair.of_ringEquiv_symm` | Complement of a one-dimensional space, and the two local instances for writing the semilinear equivalence. |
| `RingTheory/IntegralDomain.lean`, `GroupTheory/SpecificGroups/Cyclic.lean` | `isCyclic_subgroup_units`, `IsCyclic.subgroup_eq_iff_index_eq` | Equal indices in finite cyclic torsion imply equal subgroups. |

In addition, `LinearEquiv.mapProjectivization` in Tau Ceti's
`LinearAlgebra/Projectivization/Basic.lean` takes a semilinear equivalence to a point
bijection. The direction required in `semilinear_lift` starts with a point bijection.

The estimated new pieces inside those packages are 25–50 lines for the two projective
quotient equivalences, 100–190 for weighting and tensoring the divisor embedding, 60–110
for the eventual-count calculation, 50–90 for restricted evaluation and rank–nullity,
and 100–180 for sampling after the simple-pole calculation. The chart construction and
its affine scalar argument account for most of FF6. The remaining shared algebra changes
reuse proofs that already compile for number fields.

### Existing project declarations

Paths below are relative to `MilnorAlgDep/`. All names are under `MilnorAlgDep`.

| File | Reuse or change |
|---|---|
| `Foundations/V.lean` | Reuse `constUnits`, `mem_constUnits` and `V.isAlgebraic_of_pow_mem`. This is the ambient image of the constant units. The rational vector space `V` plays no role. |
| `Heights/Space.lean`, `Heights/Geometry.lean` | Reuse `Heights.X`, `Heights.mass`, `Heights.mass_smul`, `Heights.root` and `Heights.additive_similarity` verbatim. The last theorem requires two infinite index types, an additive equivalence on the whole space, a positive scalar, and the mass equality on every vector. |
| `Heights/Defs.lean`, `Heights/IntegralDefs.lean` | `Heights.Mu`, `Heights.G`, `Heights.RealGroup`, `Heights.U1image` and `Heights.Induces` elaborate for arbitrary fields. Rewrite `constUnits_eq_mu` to use the first three. The last predicate already gives a signed equality on the entire relative ring. `Heights.height`, `Places`, `coord`, `PlaceAction`, `Matches` and `HeightPreserving` use number-field data. |
| `Heights/Places.lean`, `Heights/Realification.lean` | Extract the generic density argument as `Heights.mass_on_span` with the signature above. Preserve the public number-field statements. Number-field `log_realification`, `principal_powers`, `places_of_height` and `matched_orders` use Dirichlet units or finite/infinite place coordinates. The divisor realization and its arithmetic assembly are new. |
| `Heights/TameUnits.lean`, `Milnor/Integral/NoTwist.lean`, `Kronecker/Integral/Relative/Tame.lean` | Reuse `Heights.tame_first_units`, `MilnorK.principalUnits`, `MilnorK.mem_principalUnits` and the underlying `MilnorKRel.tameSymbol_mem_of_symbol_eq_zero`. The quotient images, surjective valuations, arbitrary valuation-unit subgroups, sign and order equation on **all** matched representatives agree with the curve application. |
| `Heights/Relative.lean`, `Heights/Uniqueness.lean` | `Heights.quotient_roots` and `Heights.Uniqueness.induces_ι` omit both number-field instances. `Heights.subgroups_match` omits only the source instance. Abstract its use of target torsion finiteness into the displayed `Heights.subgroups_match_finite`. `Heights.relative_no_twist` uses number-field good primes, and `Heights.unique_inducing` uses $2$ and characteristic-zero translates. Replace those proofs for function fields using Lemmas 12–14. |
| `Milnor/Integral/Relative/Defs.lean`, `Milnor/Integral/Relative/Comparison.lean` | Reuse `MilnorKRel.degOneEquiv`, `degOneEquiv_symm`, `apply_ι_ofMul`, `ringHom_ext`, `mapEquiv`, `negDeg`, `negDeg_of_mem_grade`, `isGraded_mapEquiv`, `isGraded_trans_negDeg`, `eq_mapEquiv_of_apply_ι` and `eq_trans_negDeg_of_apply_ι` in the same namespace. `MilnorKRel.botEquiv` in `Comparison` identifies the bottom quotient with the absolute integral ring. |
| `Kronecker/Integral/FunctionField/Basic.lean`, `Ramification.lean`, `LemmaR.lean` in that directory | `Kronecker.FunctionFieldCurve.constants`, `valuation_eq_one_of_mem_constants`, `ord_eq_zero_iff_valuation_eq_one`, `transcendental_of_notMem_constants` and `ord_sub_algebraMap_eq_of_ord_neg` use arbitrary characteristic. `functionFieldCurveData` in `CurveData.lean` uses characteristic zero, and the point-pair construction `exists_pair` in `LemmaR.lean` uses infinite constants. |
| `Kronecker/Rational/CurveInterfaces.lean`, `Fiber.lean`, `PencilLift.lean` in that directory | Reuse `Kronecker.RationalCurve.value`, `value_of_mem`, `value_eq_zero_iff`, `value_add`, `value_mul`, `value_algebraMap` from the first file. The `horizontal_of_graded` and `recover_powers` routes in the latter files use rationalized groups and characteristic-zero hypotheses. Here direct residue sampling works before any powers or field embedding are known. |

The number-field split-prime, power-lift and interpolation modules have no function-field
proof obligations in this plan. The different used by the integral characteristic-zero
curve data controls ramification of separating maps. The bounds here come from divisors
and dimensions for arbitrary nonconstant inputs. No splitting theorem is needed.

## Dependencies, ownership and acceptance

Each package owns the proofs in its listed modules. FF0 can commit stubs for every boundary
before the branches split. After that, branches may use those stubs while their prerequisites
are being proved. Arrows give the proof dependencies for a release.

```text
FF0 → FF1 (lattice), FF2 (mass), FF3 (counts), FF4 (evaluation),
      FF5 (first units and simple poles), FF6 (projective lift), FF7 (relative lemmas)
FF3.projectivePoints → FF6 (if using Mathlib projective subspaces)
FF1 + FF2 → FF2.scaled_places
FF2.scaled_places + FF3.count_invariants → FF3.places_of_height
FF4 + FF5 local lemmas → FF5.sampled_translates → FF5.lines_of_translates application
FF3 + FF5 → FF8.signed_lines
FF6 + FF8.signed_lines → FF8.full_reconstruction
FF7 + FF8.full_reconstruction → FF8.reconstruction
FF7.field_constants + divisor transport → FF8.inducing_isometry
```

Estimates are new or adapted Lean lines including proof helpers, exclusive of interface stubs.

| Package | Files and acceptance | Estimate |
|---|---|---|
| FF0. Interfaces | `Defs`, `IntegralDefs` and stubs in the modules below. Freeze constants, representatives, signs, integer degree casts, the two main targets and converse. Compile the characteristic-two and bottom-subgroup examples. | 220–350 |
| FF1. Lattice | `Lattice`. Prove the representative, kernel, mass and pure-tensor equations. Obtain `PrincipalMultiples` from the degree-zero class group. Produce an equivalence onto the algebraic finite-support space. Complete the tower test in `Defs`. | 220–390 |
| FF2. Mass and places | `Heights/SpanMass`, the adaptation in `Heights/Places`, and function-field `Places`. Prove `mass_on_span`, `extend_mass` and `scaled_places` for torsion divisor class quotients. Check uniqueness among all primitive-order matches. | 140–260 |
| FF3. Counts and F1 | `Counts`, `StageI`. Build the section equivalence for arbitrary divisors and both signs. Recover $q,d,g$ from the eventual counts and prove scale one, including on curves with no supplied rational point. | 180–330 |
| FF4. Evaluation | `Evaluation`. Deliver the residue value, exact kernel, rank criterion, sharp integer-bound surjectivity and unbounded auxiliary degree. Test the inequality at genus zero and $\deg W>\deg P$. | 90–170 |
| FF5. First units and lines | `Lines`. Apply the integral test for either sign. After orientation, prove the simple-pole affine relation, global translates and preservation of lines in both directions. Include the two-point affine line over $\mathbb F_2$. | 240–430 |
| FF6. Projective lift | `ProjectiveLift`. Produce the companion isomorphism and normalized semilinear lift, then `field_of_lines` with uniqueness. Run the chart proof in infinite dimension with finite constants. | 360–700 |
| FF7. Relative algebra | `Heights/Relative` and function-field `Relative`. Factor the finite-torsion helper, build the constant-field restriction, two-place factorization and twist removal for every $H$. Check residue injectivity on $k^\times/H$. | 140–270 |
| FF8. F2 and converse | `Main`. Deliver `signed_lines`, full and arbitrary subgroups, uniqueness and `inducing_isometry`. Specialize at $c=1$, $H=1$ and $H=k^\times$, and run the number-field entry points through the two shared helper changes. | 130–250 |

Each package builds its modules with no remaining placeholders and reports `#print axioms`
on its public results. FF8 checks both main entry points for only `propext`, `Classical.choice`
and `Quot.sound`. `StageI` has no dependency on integral Milnor reconstruction. No package
needs to change the pinned dependencies.

**Riskiest package.** FF6 must construct a lift on an infinite-dimensional space. The pin
supplies projective subspaces and forward semilinear transport. The new step is realizing
a hyperplane complement as an affine chart on both sides and deriving parallelism from the
point at infinity. The checked `affine_chart_lift` isolates the vector-space calculation,
which includes the case $u+v=0$ in characteristic two. If the incidence construction takes
longer, `signed_lines` is a ring-theoretic release target for full constants in every genus.
`field_of_lines` makes the extra hypothesis needed for a field conclusion explicit.

**Arithmetic fallbacks.** Finite class number and sharp Riemann–Roch both exist at this pin.
If a build initially exposes only the previously imported curve modules, the strongest
algebraic statement `scaled_places` already works with `PrincipalMultiples` separately
on the two fields, even for infinite exact constants. Combined with `count_invariants` for
finite constants and `LargeRR`, it gives the entire F1 conclusion. The weaker eventual
equality in `RiemannRoch/Genus` suffices for F1 and, together with unbounded degrees and
`evalAt_surjective_of_dim`, also for residue sampling in F2. If only the lower bound were
available, finiteness of bounded-degree places would still prove class finiteness by
Lemma 2, hence give the signed orders and proportional degrees. The numerical scale and
genera would still require a count argument. For rational fields the explicit
`Divisor.dim_ratFunc` and `Divisor.ker_degreeClass_ratFunc_eq_bot` discharge both arithmetic
hypotheses independently. For arbitrary genus, the arithmetic inputs at the pin support the full
targets once the package proofs are in place.
