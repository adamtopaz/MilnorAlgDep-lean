# The alternating pair theorem (Lean 4 port)

Work package `alternating-pairs`. Port and generalization of the *alternating pair theorem*:
A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, Theorem 3.1 (the paper
gives no proof and refers to the Lean 3 formalization `adamtopaz/lean-acl-pairs`); the written
proof is in A. Topaz, *Commuting-liftable subgroups of Galois groups II*, arXiv:1208.0583,
§3.1 (Theorem 4, a summary of Arason–Elman–Jacob) and §11 (Claims 11.1, 11.2, and the proof of
the Key Claim for `n = 1`). This directory is **not** part of the blueprint
`blueprint/milnor-k-fields.tex`.

## Status

| Stage | Content | File | Status |
|---|---|---|---|
| 1 | this plan | `README.md` | done |
| 2a | layer (A): rigid elements give a valuation (coefficient-free) | `RigidElements.lean` | done |
| 2b | layer (B): collinearity and additive coordinates (any coefficient field) | `Collinear.lean` | done |
| 2c | layer (C): the Key Claim (prime coefficient fields; char `p` variant) | `KeyClaim.lean` | done |
| 2d | map form (Claim 11.1 of 1208.0583), converse, pair form | `Main.lean` | done |
| 3a | Theorem 3.1 for subspaces (no topology; closed version) | `Subspace.lean` | todo |
| 3b | Proposition 3.7 (centre form) | `Centre.lean` | todo |
| 4 | tame pairs without constants; comparison with `TamePair.valuationSubring` | `TamePairs.lean` | todo |

(The table is updated at every push; see the bottom of this file for the remaining `sorry`s.)
Definitions shared by all files are in `Basic.lean`. Statements below are the targets; the
proved versions in the `.lean` files may differ in inessential details (names of hypotheses).

## Notation and conventions

`K` a field, `Λ` a field of coefficients, `V` a `Λ`-vector space. Homomorphisms out of `Kˣ` are
bundled as `Additive Kˣ →+ V` (so `Ψ (.ofMul (x * y)) = Ψ (.ofMul x) + Ψ (.ofMul y)`); internally
they are extended to total functions `K → V` with value `0` at `0`. Valuations are
`ValuationSubring K`; `R.unitGroup` and `R.principalUnitGroup` (`1 + 𝔪`) are Mathlib's subgroups
of `Kˣ`. In the paper's notation `I_v = (R.unitGroup)^⊥`, `D_v = (R.principalUnitGroup)^⊥`.

Everything lives in `namespace MilnorAlgDep.AlternatingPairs`.

```lean
/-- Paper §2.3: `f, g` are an alternating pair. -/
def IsAlternatingPair (f g : Additive Kˣ →+ Λ) : Prop :=
  ∀ x y : Kˣ, (x : K) + y = 1 → f (.ofMul x) * g (.ofMul y) = f (.ofMul y) * g (.ofMul x)

/-- Map form: `Ψ x` and `Ψ y` are linearly dependent whenever `x + y = 1`. For `V = Λ × Λ`
this is `IsAlternatingPair` of the two coordinates; in general it says that all pairs of
coordinates of `Ψ` are alternating. -/
def IsAlternating (Λ : Type*) [Field Λ] (Ψ : Additive Kˣ →+ V) : Prop :=
  ∀ x y : Kˣ, (x : K) + y = 1 → ¬ LinearIndependent Λ ![Ψ (.ofMul x), Ψ (.ofMul y)]

/-- `x` is non-rigid for `Ψ` (for `T = ker Ψ`: `x ∉ T` and `1 + x ∉ T ∪ x T`). -/
def IsNonrigid (Ψ : Additive Kˣ →+ V) (x : Kˣ) : Prop :=
  Ψ (.ofMul x) ≠ 0 ∧ ∀ y : Kˣ, (y : K) = 1 + x → Ψ (.ofMul y) ≠ 0 ∧ Ψ (.ofMul y) ≠ Ψ (.ofMul x)

/-- The conclusion of the Key Claim (1208.0583, Claim 11.2) for coefficients `Λ`, stated for
`Λ²`-valued maps (the general case reduces to it by a projection). -/
def KeyClaim (K Λ : Type*) [Field K] [Field Λ] : Prop :=
  ∀ ψ : Additive Kˣ →+ Λ × Λ, IsAlternating Λ ψ → ψ (.ofMul (-1)) = 0 →
    ∀ x y : Kˣ, IsNonrigid ψ x → IsNonrigid ψ y →
      ¬ LinearIndependent Λ ![ψ (.ofMul x), ψ (.ofMul y)]

/-- Every element is a quotient of two integers (`ℚ`, `ZMod p`). -/
class IsPrimeField (Λ : Type*) [Field Λ] : Prop where
  exists_eq_intCast_div : ∀ a : Λ, ∃ p q : ℤ, (q : Λ) ≠ 0 ∧ a = p / q
```

## Main statements (targets)

**Layer (A), coefficient-free** (`RigidElements.lean`). Subgroups of `Kˣ` are handled as subsets
of `K` (`IsMulSubgroup S`: `0 ∉ S`, `1 ∈ S`, closed under `*` and `⁻¹`).

```lean
/-- AEJ: `T ⊆ H` subgroups of `Kˣ`, `-1 ∈ T`, and every `x ∉ H` is `T`-rigid. -/
structure RigidPair (T H : Set K) : Prop where
  isMulSubgroup_T : IsMulSubgroup T
  isMulSubgroup_H : IsMulSubgroup H
  subset : T ⊆ H
  neg_one_mem : (-1 : K) ∈ T
  rigid : ∀ x, x ≠ 0 → x ∉ H → 1 + x ∈ T ∨ 1 + x⁻¹ ∈ T

theorem RigidPair.exists_valuationSubring (rp : RigidPair T H)
    (hsat : ∀ x : K, x * x ∈ H → x ∈ H) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.unitGroup, (x : K) ∈ H) ∧
      ∀ x ∈ R.principalUnitGroup, (x : K) ∈ T
```

**Layers (B)+(C)** (`Collinear.lean`, `KeyClaim.lean`).

```lean
theorem keyClaim_of_isPrimeField [IsPrimeField Λ] : KeyClaim K Λ
theorem keyClaim_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] (hp : (p : Λ) ≠ 0)
    (h2 : (2 : Λ) ≠ 0) : KeyClaim K Λ
```

**Map form = Claim 11.1 of 1208.0583 = Theorem 3.1 of 2211.14665** (`Main.lean`).

```lean
theorem exists_valuationSubring_of_isAlternating (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {Ψ : Additive Kˣ →+ V} (hΨ : IsAlternating Λ Ψ) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w

theorem isAlternating_iff (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ) (Ψ : Additive Kˣ →+ V) :
    IsAlternating Λ Ψ ↔ ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w

/-- Pair form. -/
theorem IsAlternatingPair.exists_valuationSubring (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {f g : Additive Kˣ →+ Λ} (h : IsAlternatingPair f g) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0 ∧ g (.ofMul x) = 0) ∧
      ∃ a b : Λ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ R.unitGroup, a * f (.ofMul x) + b * g (.ofMul x) = 0
```

with specializations to `Λ = ℚ` (`hkey := keyClaim_of_isPrimeField`).

**Subspace form, Theorem 3.1** (`Subspace.lean`), for an arbitrary (not necessarily closed)
`D : Submodule Λ (Additive Kˣ →+ Λ)`:

```lean
theorem theorem_3_1 (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ) (D : Submodule Λ (Additive Kˣ →+ Λ)) :
    (∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g) ↔
      ∃ (R : ValuationSubring K) (I : Submodule Λ (Additive Kˣ →+ Λ)), I ≤ D ∧
        (∃ h, D ≤ I ⊔ Λ ∙ h) ∧ (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
        ∀ f ∈ I, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0
```

In `⟹`, `I` is `D ⊓ ker (evaluation at x₀)` for some unit `x₀`, so it is closed in the weak
topology whenever `D` is; this gives the closed-subspace statement of the paper (with the weak
topology defined locally, as in the Lean 3 files).

**Centre form, Proposition 3.7** (`Centre.lean`):

```lean
def centre (D : Submodule Λ (Additive Kˣ →+ Λ)) : Submodule Λ (Additive Kˣ →+ Λ)
  -- {f ∈ D | ∀ g ∈ D, IsAlternatingPair f g}

theorem proposition_3_7 (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    (D : Submodule Λ (Additive Kˣ →+ Λ)) (hD : centre D ≠ D) :
    ∃ R : ValuationSubring K, (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
      ∀ f ∈ centre D, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0
```

(The paper also says `v = v_I` is the minimal valuation of Lemma 3.3; any `v` with
`Z(D) ⊆ I_v` refines `v_I`, so `D ⊆ D_v ⊆ D_{v_I}`: the statement above implies the paper's once
Lemma 3.3 is available. Lemmas 3.3 and 3.6 are not needed for the proof below.)

**Stage 4** (`TamePairs.lean`), no subfield of constants:

```lean
theorem exists_valuationSubring_of_tame {A : Type*} [AddCommGroup A] [Module ℚ A]
    (m : Additive Kˣ →+ ℚ) (u : Additive Kˣ →+ A)
    (h : ∀ x y : Kˣ, (x : K) + y = 1 → m (.ofMul x) • u (.ofMul y) = m (.ofMul y) • u (.ofMul x)) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, m (.ofMul x) = 0 ∧ u (.ofMul x) = 0) ∧
      ((∀ x ∈ R.unitGroup, m (.ofMul x) = 0) ∨
        ∃ c : A, ∀ x ∈ R.unitGroup, u (.ofMul x) = m (.ofMul x) • c)
```

plus: for a `TamePair P` (with `CharZero K`), `RigidPair (ker m) (ker m)` holds and the
valuation ring of `RigidPair.valuationSubring` is `P.valuationSubring` of `Kronecker/Places.lean`.

## Structure of the proof

### Layer (A): rigid elements (Arason–Elman–Jacob)

Lean 3: `src/rigid_elements/{basic,rigid_pair,valuation_subring_of_preadditive,
preadditive_conditions,main}.lean`. With `𝒪⁻ = {x ∉ H | 1 + x ∈ T}`,
`𝒪⁺ = {x ∈ H | x 𝒪⁻ ⊆ 𝒪⁻}`, `𝒪 = 𝒪⁻ ∪ 𝒪⁺`; the pair is *preadditive* if `1 + 𝒪⁻ ⊆ 𝒪⁺`
(AEJ Lemma 2.6: iff `1 - x y ∈ T` for `x, y ∈ 𝒪⁻`). Chain (Lean 3 names):
`rigid_pair.mk_of_le`; Observation 2.3 (`OO_p_mul_mem`, `OO_m_mem_iff_inv_nmem`,
`exists_inv_eq_mul`, `OO_m_neg_div_one_plus_mem_of_mem`); Lemma 2.6 (`preadditive_iff`,
`preadditive.one_sub_mul_mem`); Lemma 2.9 (`mul_mem_of_mem`, `inv_mem_of_nmem`, `neg_one_mem`);
then `valuation_subring_of_preadditive.lean`: `𝒪` is a valuation ring (`mul_mem`,
`one_plus_mem`, `add_mem`, `mem_or_inv_mem`), units `⊆ H` (`units_eq`), `1 + 𝔪 ⊆ T`
(`mem_of_mem_principal_units`).

**Simplification used here.** Lean 3 proves preadditivity after adjoining a square root
(`rigid_pair.exists_preadditive`, using AEJ Prop. 2.12 and Lemma 2.13 from
`preadditive_conditions.lean`): there is `t` with `t² ∈ H` such that `(T, H⟨t⟩)` is preadditive.
When `H` is *2-saturated* (`x² ∈ H → x ∈ H`), the first half of that proof already gives a
contradiction: if `a, b ∈ 𝒪⁻` and `1 - ab ∉ T`, rigidity gives `(-a)⁻¹(1 - ab) ∈ T`,
`a b⁻¹ ∈ T` and `ab ∈ T`, hence `a² ∈ T ⊆ H`, hence `a ∈ H`, contradicting `a ∈ 𝒪⁻`. So `(T, H)`
itself is preadditive. This is all that is needed when `2 ≠ 0` in `Λ` (then `H = Ψ⁻¹(line)` is
2-saturated). The general AEJ statement (index `≤ 2`, Theorem 4(1) of 1208.0583) is the Lean 3
`exists_preadditive` and is left for later (it is what characteristic 2 needs).

`Kronecker/Places.lean` (`TamePair.valuationSubring`) is the special case `T = H = ker m`; it
cannot be reused for general `(T, H)` (its proofs use the `ℚ`-values of `m` and the subfield
`k`), and existing files are not touched here. Stage 4 proves that the two constructions agree.

### Layer (B): collinearity and additive coordinates (any `Λ`)

Lean 3: `src/bridge.lean` (`bridge.setup`, `ψ_dep`, `φ_dependent_pos`, `transform`),
`src/main_induction_step.lean` (`setup`, nine `configuration`s, `map_to_frac`,
`map_to_frac_horizontal`, `main_theorem`), `src/for_mathlib/projective_space/*.lean`
(`eq_of_config`: two distinct lines meet in one point). Here the projective geometry is
replaced by explicit `3 × 3` determinants, and the nine configurations by one *step lemma*.

Given `ψ : Kˣ → Λ²` alternating with `ψ(-1) = 0`, put `Φ t = (1, ψ t) ∈ Λ³` (`Φ 0 = (1,0,0)`).
Alternation says `det (Φ x, Φ y, Φ (x + y)) = 0` for all `x, y ∈ K`. Suppose `u, v` are
non-rigid with `ψ u, ψ v` independent; normalize `ψ u = (1,0)`, `ψ v = (0,1)`,
`ψ (1+u) = (A,0)`, `ψ (1+v) = (0,B)`, `A, B ∉ {0,1}`. For `(a,b,c) ∈ ℤ³` put
`t(a,b,c) = a + b u + c v ∈ K` and

`N(a,b,c) = (a(1-A)(1-B) + bA(1-B) + cB(1-A), bA(1-B), cB(1-A)) ∈ Λ³`

(linear in `(a,b,c)`), and `Q(a,b,c) :⟺ Φ (t(a,b,c)) ∈ Λ · N(a,b,c)`. This is the paper's
`Ψ′(i + jx + ky) = (j - i + k : j : k)` in original coordinates.

* *Step lemma.* If `Q(X), Q(Y), Q(Z), Q(X + Y - Z)` and `det(X,Y,Z) ≠ 0` in `Λ`, then
  `Q(X + Y)` (`Φ(t(X+Y))` lies on the lines `Φ(tX)Φ(tY)` and `Φ(tZ)Φ(tW)`; Cramer's rule).
* `Q` holds at `(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1)`, and `Q(-X) ↔ Q(X)`.
* By the step lemma: `Q(1,1,1)`; `Q(a,1,0)` and `Q(a,1,1)` for all `a ∈ ℤ` (induction up and
  down); `Q(a,b,1)` for all `a` and `Q(a,b,0)` for `(a : Λ) ≠ 0`, for all `b ≥ 1` (induction on
  `b`); hence `Q(a,b,0)` for all `b ≠ 0` and `(a : Λ) ≠ 0`. All determinants are `±1`, `±a`,
  `±(a-1)`. (1208.0583, §11, steps (1)–(5).)

### Layer (C): the Key Claim

`N(a,b,0) = (1-B)(a(1-A) + bA, bA, 0)`, while `Φ` never has first coordinate `0`.

* *Prime field* (Lean 3 `bridge`, via `main_theorem`): write `A = p/q`; then `(a,b) = (p, p-q)`
  gives `a(1-A) + bA = 0` and `bA ≠ 0`: contradiction.
* *Characteristic `p` of `K`, `p ≠ 0` in `Λ`* (Lean 3 `bridge_char`, via `main_theorem_char`):
  `t(kp-1, kp, 0) = -1` in `K`, so `Φ = (1,0,0)`, but the second coordinate of `N` is
  `kpA(1-B) ≠ 0` (`k = 1`, or `k = 2` if `p = 1` in `Λ`).

This is the only place where the coefficient field matters.

### Map form (`Main.lean`)

Lean 3: `src/cl.lean` (`acl`, `dependent_of_acl`), `src/bridge.lean` (`nonrig`,
`bridge_codim`), `src/recover.lean` (`main_theorem_mul_setup.mk_rigid_pair`,
`main_theorem_mul_char_ne_two`), `src/main_theorem.lean` (dualization).
Here: `T = ker Ψ`, `w` spans the images of all non-rigid elements (Key Claim, lifted from `Λ²`
to `V` by a linear projection), `H = Ψ⁻¹(Λ ∙ w)`. `(T, H)` is a rigid pair by definition of
non-rigid, and `H` is 2-saturated because `2 ≠ 0`. Layer (A) gives `R`. No duality, no
topology. The converse (Lean 3 `main_converse.lean`) is a case analysis on the valuation of `x`
with `x + y = 1`.

### Subspace form and centre (`Subspace.lean`, `Centre.lean`)

* Theorem 3.1: apply the map form to `Ψ x = (f ↦ f x) : Kˣ → (D → Λ)`; `Ψ x, Ψ y` are dependent
  iff all pairs of `D` alternate at `(x, y)`. No closedness is needed for `⟹`.
* Proposition 3.7 (new route, avoiding Lemmas 3.3 and 3.6): show directly that
  `(T, H) = (D^⊥, Z(D)^⊥)` is a rigid pair. If `f ∈ Z(D)`, `f x ≠ 0` and `x` were non-rigid, take
  `g, h ∈ D` not alternating and apply Theorem 3.1 to `D₁ = Z(D) + Λ g`, `D₂ = Z(D) + Λ h`
  (valuations `R₁, R₂`; `x` is a unit of both). If `R₁, R₂` are incomparable, an element
  `e ∈ 𝔪₁` with `1 - e ∈ 𝔪₂` (from `s ∈ R₁ ∖ R₂`, `t ∈ R₂ ∖ R₁`:
  `e = t⁻¹ / (t⁻¹ + s⁻¹)`) writes `x ∈ (1 + 𝔪₁)(1 + 𝔪₂)`, so `f x = 0`. If `R₂ ≤ R₁`, all of
  `D₁ + D₂` kills `1 + 𝔪₂` and has rank `≤ 1` on `R₂ˣ`, so it is alternating by the converse
  (Lemma 3.2): contradiction with `g, h`. Then layer (A) gives `R`.

### Stage 4

`D = ℚ m + {λ ∘ u}`: `m ∈ Z(D)`. If `Z(D) ≠ D`, Proposition 3.7 gives `m(R^×) = 0`; otherwise
Theorem 3.1 gives rank `≤ 1` on units, i.e. `u = m · c` on `R^×` when `m ≠ 0` there.

## Coefficient generality

* Layer (A): no coefficients. The formalized version needs `H` 2-saturated.
* Layer (B): any field `Λ`; needs `Ψ(-1) = 0` (automatic when `2 ≠ 0` in `Λ`).
* Layer (C): `Λ` a prime field (`ℚ`, `𝔽_ℓ`), or `char K = p > 0` with `p ≠ 0` in `Λ` (and
  `2 ≠ 0`). The main theorems take `KeyClaim K Λ` as a hypothesis, so a later generalization
  (for instance the dichotomy "rank `≤ 1` or a differential", Theorem PB of R8) only has to
  replace this one lemma.
* `2 ≠ 0` in `Λ`: used for `Ψ(-1) = 0` and for 2-saturation of `H`. For `Λ = 𝔽_2`
  (`ℤ/2`) the Lean 3 proof uses the full AEJ theorem with the pair `(T, T)` and a hypothesis
  `f(-1) = 0` (`main_theorem_mul_char_two`); not ported yet.
* `ℤ/ℓ` with `ℓ` odd is covered (`ZMod ℓ` is a prime field). `ℤ/ℓⁿ`, `ℤ_ℓ`: not covered.
* Torsion-free abelian groups `A`: a homomorphism `Kˣ → A` with `ℤ`-dependent values at
  `x, 1 - x` is the case `V = ℚ ⊗ A`, `Λ = ℚ`, of the map form.
* A general field `Λ` (even algebraic over its prime field, e.g. `ℚ(i)`): the proof of the Key
  Claim fails (it needs `A = ψ(1+u)/ψ(u)` to be a ratio of integers); whether the statement holds
  is not decided here.

## Remaining `sorry`s

None yet.

## Next steps

Follow the status table.
