# The alternating pair theorem (Lean 4 port)

Work package `alternating-pairs`. Port and generalization of the *alternating pair theorem*:
A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, Theorem 3.1 (the paper
gives no proof and refers to the Lean 3 formalization `adamtopaz/lean-acl-pairs`); the written
proof is in A. Topaz, *Commuting-liftable subgroups of Galois groups II*, arXiv:1208.0583,
§3.1 (Theorem 4, a summary of Arason–Elman–Jacob) and §11 (Claims 11.1, 11.2, and the proof of
the Key Claim for `n = 1`). Blueprint §11.1 presents these results and the
valuation-or-derivation theorem.

## Status

All four stages of the work package are done, with **no `sorry`**; every main result depends
only on `propext`, `Classical.choice`, `Quot.sound`.

| Stage | Content | File | Status |
|---|---|---|---|
| 1 | this plan | `README.md` | done |
| 2 | definitions shared by all files | `Basic.lean` | done |
| 2a | layer (A): rigid elements give a valuation (2-saturated case) | `RigidElements.lean` | done |
| 2b | layer (B): collinearity, additive coordinates (any `Λ`) | `Collinear.lean` | done |
| 2c | layer (C): the Key Claim (prime fields; char `p` variant) | `KeyClaim.lean` | done |
| 2d | map form (Claim 11.1 of 1208.0583), converse, pair form | `Main.lean` | done |
| 3a | Theorem 3.1 for subspaces (no topology needed; closed version) | `Subspace.lean` | done |
| 3b | Proposition 3.7 (centre form) | `Centre.lean` | done |
| 4 | tame pairs without constants; comparison with `Places.lean` | `TamePairs.lean` | done |
| + | layer (A), general case (AEJ Thm 2.16, index `≤ 2`) | `RigidElementsGeneral.lean` | done |
| + | coefficients `𝔽₂`; map and pair form over every prime field | `CharTwo.lean` | done |
| VD | the valuation-or-derivation theorem (any coefficient field with `2 ≠ 0`) | see below | done |

The **valuation-or-derivation theorem** (work package `valuation-derivation`; written proof:
`notes/valuation-derivation.md`) removes the hypothesis `KeyClaim` and replaces the conclusion of
the map form by a dichotomy between a valuation with rank at most one on units and a
logarithmic derivation of a valuation with residual rank at least two. It generalizes Topaz's
rational-coefficient Theorem 3.1 to fields with `2 ≠ 0` and generalizes abstract Step B
(Blueprint Proposition 6.9). The Key Claim excludes the residual-rank-two case in the
generalized map form. The dichotomy is
the new result of the notes and appears as Theorem 11.2 in the blueprint. The declarations use
only `propext`, `Classical.choice` and `Quot.sound`.

| Step | Content | File |
|---|---|---|
| S0 | case (I) without the Key Claim; (L4) | `Main.lean` (refactor) |
| S1 | the multiplier `μ`, (L0)–(L3) | `Multiplier.lean` |
| S2 | case (II), ring part: the place `τ : R →+* E` | `Place.lean` |
| S3–S4 | `ValDer`; converse; main theorem; dichotomy; equivalence form | `ValDer.lean` |
| S5 | uniqueness in case (II) | `ValDerUnique.lean` |
| S6 | the Key Claim for `Λ` algebraic over its prime field with `2 ≠ 0` in `Λ` | `KeyClaimAlgebraic.lean` |
| S6′ | the Key Claim fails for `K = Λ = ℚ(X₀, X₁)` | `KeyClaimCounterexample.lean` |
| S7 | derivations, valuations, Step B as `ValDer`; Prop. 6.9 re-proved | `ValDerExamples.lean` |

## Notation and conventions

`K` a field, `Λ` a field of coefficients, `V` a `Λ`-vector space. Homomorphisms out of `Kˣ` are
bundled as `Additive Kˣ →+ V` (so `Ψ (.ofMul (x * y)) = Ψ (.ofMul x) + Ψ (.ofMul y)`); internally
they are extended to total functions `K → V` with value `0` at `0` (`toFun`). Valuations are
`ValuationSubring K`; `R.unitGroup` and `R.principalUnitGroup` (`1 + 𝔪`) are Mathlib's subgroups
of `Kˣ`. In the paper's notation `I_v = (R.unitGroup)^⊥`, `D_v = (R.principalUnitGroup)^⊥`.
Everything lives in `namespace MilnorAlgDep.AlternatingPairs`, except the nine declarations of
`TamePairs.lean` in `namespace MilnorAlgDep.TamePair` (`mHom`, `uHom`, `mHom_apply`, `uHom_apply`,
`exists_valuationSubring_of_rel`, `rigidPair_N`, `saturated_N`, `preadditive_N`,
`valuationSubring_eq_preadditive`).

Definitions (`Basic.lean`):

```lean
def IsAlternatingPair (f g : Additive Kˣ →+ Λ) : Prop :=
  ∀ x y : Kˣ, (x : K) + y = 1 → f (.ofMul x) * g (.ofMul y) = f (.ofMul y) * g (.ofMul x)

def IsAlternating (Λ : Type*) [Field Λ] [Module Λ V] (Ψ : Additive Kˣ →+ V) : Prop :=
  ∀ x y : Kˣ, (x : K) + y = 1 → ¬ LinearIndependent Λ ![Ψ (.ofMul x), Ψ (.ofMul y)]

def IsNonrigid (Ψ : Additive Kˣ →+ V) (x : Kˣ) : Prop :=
  Ψ (.ofMul x) ≠ 0 ∧ ∀ y : Kˣ, (y : K) = 1 + x → Ψ (.ofMul y) ≠ 0 ∧ Ψ (.ofMul y) ≠ Ψ (.ofMul x)

class IsPrimeField (Λ : Type*) [Field Λ] : Prop where     -- instances: ℚ, ZMod p
  exists_eq_intCast_div : ∀ a : Λ, ∃ p q : ℤ, (q : Λ) ≠ 0 ∧ a = p / q

/-- The conclusion of the Key Claim (1208.0583, Claim 11.2), for `Λ²`-valued maps. -/
def KeyClaim (K Λ : Type*) [Field K] [Field Λ] : Prop :=
  ∀ ψ : Additive Kˣ →+ Λ × Λ, IsAlternating Λ ψ → ψ (.ofMul (-1)) = 0 →
    ∀ x y : Kˣ, IsNonrigid ψ x → IsNonrigid ψ y →
      ¬ LinearIndependent Λ ![ψ (.ofMul x), ψ (.ofMul y)]
```

## Main results (proved)

**Layer (A), coefficient-free** (`RigidElements.lean`). Subgroups of `Kˣ` are subsets of `K`
(`IsMulSubgroup S`: `0 ∉ S`, `1 ∈ S`, closed under `*` and `⁻¹`).

```lean
structure RigidPair (T H : Set K) : Prop where
  isMulSubgroup_T : IsMulSubgroup T
  isMulSubgroup_H : IsMulSubgroup H
  subset : T ⊆ H
  neg_one_mem : (-1 : K) ∈ T
  rigid : ∀ x, x ≠ 0 → x ∉ H → 1 + x ∈ T ∨ 1 + x⁻¹ ∈ T

theorem RigidPair.preadditive_of_saturated (rp : RigidPair T H)
    (hsat : ∀ x : K, x * x ∈ H → x ∈ H) : Preadditive T H
def Preadditive.valuationSubring (rp : RigidPair T H) (hp : Preadditive T H) :
    ValuationSubring K                                   -- carrier 𝒪⁻ ∪ 𝒪⁺ (AEJ Thm 2.10)
theorem RigidPair.exists_valuationSubring (rp : RigidPair T H)
    (hsat : ∀ x : K, x * x ∈ H → x ∈ H) :
    ∃ R : ValuationSubring K, (∀ u ∈ R.unitGroup, (u : K) ∈ H) ∧
      ∀ u ∈ R.principalUnitGroup, (u : K) ∈ T
```

General case (`RigidElementsGeneral.lean`, Lean 3 `rigid_pair.exists_preadditive`, AEJ
Prop. 2.12, Lemma 2.13; `adjoinSq H t = H ∪ t H`):

```lean
theorem RigidPair.exists_preadditive_adjoin (rp : RigidPair T H) :
    ∃ t : K, t ≠ 0 ∧ t * t ∈ H ∧ Preadditive T (adjoinSq H t)
theorem RigidPair.exists_valuationSubring_of_sq (rp : RigidPair T H) :
    ∃ t : K, t ≠ 0 ∧ t * t ∈ H ∧ ∃ R : ValuationSubring K,
      (∀ u ∈ R.unitGroup, (u : K) ∈ H ∨ (u : K) * t⁻¹ ∈ H) ∧
      ∀ u ∈ R.principalUnitGroup, (u : K) ∈ T
```

**Layers (B), (C)** (`Collinear.lean`, `KeyClaim.lean`).

```lean
theorem Normalized.Q_of_ne_zero (n : Normalized d) {a b : ℤ} (hb : b ≠ 0) (ha : (a : Λ) ≠ 0) :
    n.Q a b 0                                   -- additive coordinates, any field Λ
theorem keyClaim_of_forall_normalized (H : ∀ d : CollinearData K Λ, Normalized d → False) :
    KeyClaim K Λ
theorem keyClaim_of_isPrimeField [IsPrimeField Λ] : KeyClaim K Λ
theorem keyClaim_of_charP (p : ℕ) [Fact p.Prime] [CharP K p] (hpΛ : (p : Λ) ≠ 0)
    (h2 : (2 : Λ) ≠ 0) : KeyClaim K Λ
```

**Map form** (`Main.lean`): the analogue of Claim 11.1 of 1208.0583 for field coefficients; it
implies Theorem 3.1 of 2211.14665 (`Subspace.lean`).

```lean
theorem exists_valuationSubring_of_isAlternating (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {Ψ : Additive Kˣ →+ V} (hΨ : IsAlternating Λ Ψ) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w
theorem isAlternating_of_valuationSubring {Ψ : Additive Kˣ →+ V} (hneg : Ψ (.ofMul (-1)) = 0)
    (R : ValuationSubring K) (h1 : ∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) (w : V)
    (hU : ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w) : IsAlternating Λ Ψ
theorem isAlternating_iff (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ) (Ψ : Additive Kˣ →+ V) :
    IsAlternating Λ Ψ ↔ ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
        ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w
theorem IsAlternatingPair.exists_valuationSubring (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {f g : Additive Kˣ →+ Λ} (h : IsAlternatingPair f g) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0 ∧ g (.ofMul x) = 0) ∧
      ∃ a b : Λ, (a ≠ 0 ∨ b ≠ 0) ∧ ∀ x ∈ R.unitGroup, a * f (.ofMul x) + b * g (.ofMul x) = 0
theorem isAlternatingPair_iff (h2) (hkey) (f g) : IsAlternatingPair f g ↔ ∃ R, ...  -- same RHS
```

plus `exists_valuationSubring_of_isAlternating_rat` and
`IsAlternatingPair.exists_valuationSubring_rat`.

**Every prime field, including `𝔽₂`** (`CharTwo.lean`; Lean 3 `main_theorem_mul`,
`main_theorem_mul_char_two`): for an alternating homomorphism `Ψ` with coefficients in `𝔽₂`
and `Ψ(-1) = 0`, the pair `(ker Ψ, ker Ψ)` is rigid. The general AEJ theorem applies directly.

```lean
theorem exists_valuationSubring_of_isAlternating_of_isPrimeField [IsPrimeField Λ]
    {Ψ : Additive Kˣ →+ V} (hΨ : IsAlternating Λ Ψ) (hneg : Ψ (.ofMul (-1)) = 0) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w
theorem IsAlternatingPair.exists_valuationSubring_of_isPrimeField [IsPrimeField Λ]
    {f g : Additive Kˣ →+ Λ} (h : IsAlternatingPair f g) (hf : f (.ofMul (-1)) = 0)
    (hg : g (.ofMul (-1)) = 0) : ∃ R, ... -- as in the pair form
```

**Subspace form, Theorem 3.1** (`Subspace.lean`), for an arbitrary subspace `D`:

```lean
theorem theorem_3_1 (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    (D : Submodule Λ (Additive Kˣ →+ Λ)) :
    (∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g) ↔
      ∃ (R : ValuationSubring K) (I : Submodule Λ (Additive Kˣ →+ Λ)), I ≤ D ∧
        (∃ h : Additive Kˣ →+ Λ, D ≤ I ⊔ Λ ∙ h) ∧
        (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
        ∀ f ∈ I, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0
theorem theorem_3_1_closed (h2) (hkey) {D} (hDc : IsClosed[weakTopology K Λ] (D : Set _))
    (hD : ∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g) :
    ∃ R I, IsClosed[weakTopology K Λ] (I : Set _) ∧ I ≤ D ∧ ... -- as above
```

plus `theorem_3_1_rat`, `exists_valuationSubring_of_forall_isAlternatingPair` (gives `I` as
`D ∩ {f | f x₀ = 0}` for a unit `x₀`), `isAlternatingPair_of_valuationSubring` (the converse).

**Centre form, Proposition 3.7** (`Centre.lean`):

```lean
def centre (D : Submodule Λ (Additive Kˣ →+ Λ)) : Submodule Λ (Additive Kˣ →+ Λ)
  -- carrier {f | f ∈ D ∧ ∀ g ∈ D, IsAlternatingPair f g}
theorem proposition_3_7 (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ) (hD : centre D ≠ D) :
    ∃ R : ValuationSubring K, (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
      ∀ f ∈ centre D, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0
theorem exists_mul_of_not_le {R₁ R₂ : ValuationSubring K} (h₁₂ : ¬ R₁ ≤ R₂) (h₂₁ : ¬ R₂ ≤ R₁)
    {x : Kˣ} (hx₁ : x ∈ R₁.unitGroup) (hx₂ : x ∈ R₂.unitGroup) :
    ∃ a ∈ R₁.principalUnitGroup, ∃ b ∈ R₂.principalUnitGroup, x = a * b
```

(The paper also says `v = v_I`, the minimal valuation of Lemma 3.3; any `v` with `Z(D) ⊆ I_v`
refines `v_I`, so `D ⊆ D_v ⊆ D_{v_I}`: the statement above implies the paper's once Lemma 3.3 is
available.)

**Stage 4** (`TamePairs.lean`), no subfield of constants:

```lean
theorem exists_valuationSubring_of_tame (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    (m : Additive Kˣ →+ Λ) (u : Additive Kˣ →+ A)          -- [Module Λ A]
    (h : ∀ x y : Kˣ, (x : K) + y = 1 → m (.ofMul x) • u (.ofMul y) = m (.ofMul y) • u (.ofMul x)) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, m (.ofMul x) = 0 ∧ u (.ofMul x) = 0) ∧
      ((∀ x ∈ R.unitGroup, m (.ofMul x) = 0) ∨
        ∃ c : A, ∀ x ∈ R.unitGroup, u (.ofMul x) = m (.ofMul x) • c)
theorem MilnorAlgDep.TamePair.exists_valuationSubring_of_rel (P : TamePair K k A) : ...
theorem MilnorAlgDep.TamePair.rigidPair_N [CharZero K] (P : TamePair K k A) : RigidPair P.N P.N
theorem MilnorAlgDep.TamePair.valuationSubring_eq_preadditive [CharZero K] (P : TamePair K k A) :
    Preadditive.valuationSubring P.rigidPair_N P.preadditive_N = P.valuationSubring
```

plus `exists_valuationSubring_of_tame_rat`. `TamePair` is Blueprint Definition 9.8 and
`TamePair.valuationSubring` is Blueprint Theorem 9.12 (a) (`Kronecker/TameValues.lean`,
`Kronecker/Places.lean`, Blueprint Section 9); the comparison is in the module docstring of
`TamePairs.lean`.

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
(`mem_of_mem_principal_units`). The Lean 4 names follow these closely.

**Simplification used here.** Lean 3 proves preadditivity after adjoining a square root
(`rigid_pair.exists_preadditive` in `main.lean`, using AEJ Prop. 2.12 and Lemma 2.13 from
`preadditive_conditions.lean`): there is `t` with `t² ∈ H` such that `(T, H⟨t⟩)` is preadditive.
When `H` is *2-saturated* (`x² ∈ H → x ∈ H`), the first half of that proof already gives a
contradiction: if `a, b ∈ 𝒪⁻` and `1 - ab ∉ T`, rigidity gives `(-a)⁻¹(1 - ab) ∈ T`,
`a b⁻¹ ∈ T` and `ab ∈ T`, hence `a² ∈ T ⊆ H`, hence `a ∈ H`, contradicting `a ∈ 𝒪⁻`. So `(T, H)`
itself is preadditive. This is all that is needed when `2 ≠ 0` in `Λ` (then `H = Ψ⁻¹(line)` is
2-saturated).

`Kronecker/Places.lean` (`TamePair.valuationSubring`) is the special case `T = H = ker m`
(`TamePair.valuationSubring_eq_preadditive`); its proofs use the `ℚ`-values of `m` and do not
apply to general `(T, H)`, so the general version is a new file. Existing files were not touched;
a later refactor could derive `Places.lean`'s ring from `RigidElements.lean`.

### Layer (B): collinearity and additive coordinates (any `Λ`)

Lean 3: `src/bridge.lean` (`bridge.setup`, `ψ_dep`, `φ_dependent_pos`, `transform`),
`src/main_induction_step.lean` (`setup`, nine `configuration`s, `map_to_frac`,
`map_to_frac_horizontal`, `main_theorem`, `main_theorem_char`),
`src/for_mathlib/projective_space/*.lean` (`eq_of_config`: two distinct lines meet in one
point). Here the projective geometry is replaced by explicit `3 × 3` determinants (`det3`), and
the nine configurations by one *step lemma* (`Normalized.Q_step`).

Given `ψ : Kˣ → Λ²` alternating with `ψ(-1) = 0`, put `Φ t = (1, ψ t) ∈ Λ³` (`Φ 0 = (1,0,0)`).
Alternation says `det (Φ x, Φ y, Φ (x + y)) = 0` for all `x, y ∈ K` (`det3_Φ_add`). Normalized
data (`Normalized`): `ψ u = (1,0)`, `ψ v = (0,1)`, `ψ (1+u) = (A,0)`, `ψ (1+v) = (0,B)`,
`A, B ∉ {0,1}`. For `(a,b,c) ∈ ℤ³` put `t(a,b,c) = a + b u + c v ∈ K` and

`N(a,b,c) = (a(1-A)(1-B) + bA(1-B) + cB(1-A), bA(1-B), cB(1-A)) ∈ Λ³`,

and `Q(a,b,c) :⟺ Φ (t(a,b,c)) ∈ Λ · N(a,b,c)` (the paper's `Ψ′(i + jx + ky) = (j - i + k : j : k)`).

* *Step lemma* `Q_step`: if `Q(X), Q(Y), Q(Z), Q(X + Y - Z)` and `det(X,Y,Z) ≠ 0` in `Λ`, then
  `Q(X + Y)` (`rep_add`: `Φ(t(X+Y))` lies on the lines `Φ(tX)Φ(tY)` and `Φ(tZ)Φ(tW)`; Cramer).
* `Q` at `(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1)`; `Q(-X) ↔ Q(X)`.
* `Q_111`, `Q_011`; `Q_b_one`: `Q(a,1,0)`, `Q(a,1,1)` for all `a ∈ ℤ`; `Q_b_pos`: `Q(a,b,1)` for all
  `a` and `Q(a,b,0)` for `(a : Λ) ≠ 0`, `b ≥ 1`; `Q_of_ne_zero`. Determinants are `±1`, `±a`,
  `±(a-1)`.

### Layer (C): the Key Claim

`N(a,b,0) = (1-B)(a(1-A) + bA, bA, 0)`, while `Φ` never has first coordinate `0`.

* `false_of_isPrimeField`: write `A = p/q`; `(a,b) = (p, p-q)` gives `a(1-A) + bA = 0`, `bA ≠ 0`.
* `false_of_intCast_eq_zero`, `false_of_charP`: `t(m-1, m, 0) = -1` in `K` if `m = 0` in `K`, so
  `Φ = (1,0,0)`, but the second coordinate of `N` is `mA(1-B) ≠ 0` (`m = p` or `2p`).
* `keyClaim_of_forall_normalized`: change of coordinates on `Λ²` (Lean 3 `bridge.setup.make`).

### Map form (`Main.lean`)

Lean 3: `src/cl.lean` (`acl`, `dependent_of_acl`), `src/bridge.lean` (`nonrig`,
`bridge_codim`), `src/recover.lean` (`main_theorem_mul_setup.mk_rigid_pair`,
`main_theorem_mul_char_ne_two`), `src/main_theorem.lean` (dualization), `src/main_converse.lean`.
Here: `KeyClaim.not_linearIndependent` lifts the Key Claim from `Λ²` to `V` by a linear projection;
`w` spans the images of all non-rigid elements; `T = ker Ψ`, `H = Ψ⁻¹(Λ ∙ w)`; `(T, H)` is a rigid
pair by definition of non-rigid, `H` is 2-saturated because `2 ≠ 0`; layer (A) gives `R`. No
duality, no topology. The converse: `principalUnitGroup_or_of_add_eq_one` (case analysis on the
valuation of `x` when `x + y = 1`).

### Subspace form and centre (`Subspace.lean`, `Centre.lean`)

* Theorem 3.1: the map form for `evalHom D : Kˣ → (D → Λ)`, `x ↦ (f ↦ f x)`
  (`isAlternating_evalHom_iff`). No closedness is needed for `⟹`; `I = D ∩ ker(ev_{x₀})`.
* Proposition 3.7 (new route, avoiding Lemmas 3.3 and 3.6 of 2211.14665): `(T, H) = (D^⊥, Z(D)^⊥)`
  is a rigid pair (`false_of_mem_centre`). If `f ∈ Z(D)`, `f u ≠ 0` and `u` were non-rigid, take
  `g, h ∈ D` not alternating and apply Theorem 3.1 to `Z(D) + Λ g`, `Z(D) + Λ h` (valuations
  `R₁, R₂`; `u` is a unit of both; on `Rᵢˣ` everything is a multiple of `f`). Incomparable:
  `exists_mul_of_not_le` (from `e ∈ 𝔪₁` with `1 - e ∈ 𝔪₂`, `e = t⁻¹/(t⁻¹ + s⁻¹)` for
  `s ∈ R₁ ∖ R₂`, `t ∈ R₂ ∖ R₁`) gives `u ∈ (1 + 𝔪₁)(1 + 𝔪₂)`, so `f u = 0`. Comparable:
  `isAlternatingPair_of_le` makes `g, h` alternating. Then layer (A).

### Stage 4

`tameSpan m u = Λ m + {λ ∘ u}`: `m ∈ Z(D)` (`mem_centre_tameSpan`). If `Z(D) ≠ D`, Proposition 3.7
gives `m(R^×) = 0`; otherwise Theorem 3.1 gives rank `≤ 1` on units.

## The valuation-or-derivation theorem

Written proof: `notes/valuation-derivation.md` (§1 the statement, §2 the definition, §3–§6 the
proof of case (II) with the labels (L0)–(L4), (P3), (∗), (M1), (M1′), (B), (A), (R1)–(R7), §7 case
(I), §8 the converse, §9 uniqueness, §10 the Key Claim, §11 the Lean route, §12 an index of
declarations). Here `E` is the coefficient field (`Λ` above), `Ω` the vector space (`V` above).

### Statements (proved)

```lean
/-- A logarithmic derivation of a valuation (`notes/valuation-derivation.md` §2, form (Log)). -/
structure ValDer (K E Ω : Type*) [Field K] [Field E] [AddCommGroup Ω] [Module E Ω] where
  R : ValuationSubring K
  τ : R →+* E
  ker_τ : ∀ x : R, τ x = 0 ↔ (x : K) ∈ R.nonunits
  dlog : Additive Kˣ →+ Ω
  δ : R →+ Ω
  δ_eq : ∀ x : R, δ x = τ x • toFun dlog (x : K)
def ValDer.ResidualRankTwo (D : ValDer K E Ω) : Prop := ∃ x ∈ D.R.unitGroup, ∃ y ∈ D.R.unitGroup,
  LinearIndependent E ![D.dlog (.ofMul x), D.dlog (.ofMul y)]
def TransverseNonrigid (E) (Δ : Additive Kˣ →+ Ω) : Prop := ∃ x y : Kˣ, IsNonrigid Δ x ∧
  IsNonrigid Δ y ∧ LinearIndependent E ![Δ (.ofMul x), Δ (.ofMul y)]

-- case (I) (S0, `Main.lean`; also used by the map form)
theorem exists_valuationSubring_of_forall_isNonrigid_mem_span (h2 : (2 : Λ) ≠ 0)
    (Ψ : Additive Kˣ →+ V) (w : V) (hw : ∀ x : Kˣ, IsNonrigid Ψ x → Ψ (.ofMul x) ∈ Λ ∙ w) :
    ∃ R : ValuationSubring K, (∀ u ∈ R.principalUnitGroup, Ψ (.ofMul u) = 0) ∧
      ∀ u ∈ R.unitGroup, Ψ (.ofMul u) ∈ Λ ∙ w
theorem IsNonrigid.mem_unitGroup {x : Kˣ} (hx : IsNonrigid Ψ x) (R : ValuationSubring K)
    (h1 : ∀ u ∈ R.principalUnitGroup, Ψ (.ofMul u) = 0) : x ∈ R.unitGroup         -- (L4)
-- case (II), ring part (S2, `Place.lean`)
theorem exists_ringHom_of_isAlternating (h2 : (2 : E) ≠ 0) {Δ : Additive Kˣ →+ Ω}
    (hΔ : IsAlternating E Δ) (hII : TransverseNonrigid E Δ) :
    ∃ (R : ValuationSubring K) (τ : R →+* E),
      (∀ x : R, τ x = 0 ↔ (x : K) ∈ R.nonunits) ∧
      (∀ u ∈ R.principalUnitGroup, Δ (.ofMul u) = 0) ∧
      (∀ x : R, (τ x - 1) • toFun Δ (1 - x : K) = τ x • toFun Δ (x : K)) ∧
      ∃ x y : Kˣ, x ∈ R.unitGroup ∧ y ∈ R.unitGroup ∧
        LinearIndependent E ![Δ (.ofMul x), Δ (.ofMul y)]
-- S3–S4 (`ValDer.lean`)
theorem ValDer.dlog_neg_one (D : ValDer K E Ω) : D.dlog (.ofMul (-1)) = 0
theorem ValDer.isAlternating (D : ValDer K E Ω) : IsAlternating E D.dlog
theorem exists_valDer_of_isAlternating (h2 : (2 : E) ≠ 0) {Δ} (hΔ : IsAlternating E Δ)
    (hII : TransverseNonrigid E Δ) : ∃ D : ValDer K E Ω, D.dlog = Δ ∧ D.ResidualRankTwo
theorem forall_isNonrigid_mem_span_or_transverseNonrigid (Δ : Additive Kˣ →+ Ω) :
    (∃ w : Ω, ∀ x : Kˣ, IsNonrigid Δ x → Δ (.ofMul x) ∈ E ∙ w) ∨ TransverseNonrigid E Δ
theorem valuation_or_derivation (h2 : (2 : E) ≠ 0) {Δ} (hΔ : IsAlternating E Δ) :
    (∃ R : ValuationSubring K, (∀ u ∈ R.principalUnitGroup, Δ (.ofMul u) = 0) ∧
        ∃ w : Ω, ∀ u ∈ R.unitGroup, Δ (.ofMul u) ∈ E ∙ w) ∨
      ∃ D : ValDer K E Ω, D.dlog = Δ ∧ D.ResidualRankTwo
theorem not_valuation_and_derivation {Δ : Additive Kˣ →+ Ω} : ¬ (… ∧ …)   -- same two clauses
theorem isAlternating_iff_valuation_or_valDer (h2 : (2 : E) ≠ 0) (Δ) : IsAlternating E Δ ↔
    (∃ R, … ∃ w, …) ∨ ∃ D : ValDer K E Ω, D.dlog = Δ
-- S5 (`ValDerUnique.lean`)
theorem ValDer.le_of_forall_principalUnitGroup (D) (hD : D.ResidualRankTwo)
    (R' : ValuationSubring K) (h' : ∀ u ∈ R'.principalUnitGroup, D.dlog (.ofMul u) = 0) :
    D.R ≤ R'
theorem ValDer.ext_of_dlog_eq {D D'} (h : D.dlog = D'.dlog) (hD : D.ResidualRankTwo)
    (hD' : D'.ResidualRankTwo) : D = D'
theorem existsUnique_valDer_of_isAlternating (h2) (hΔ) (hII) :
    ∃! D : ValDer K E Ω, D.dlog = Δ ∧ D.ResidualRankTwo
-- S6 (`KeyClaimAlgebraic.lean`)
theorem keyClaim_iff_forall_not_residualRankTwo (h2 : (2 : Λ) ≠ 0) :
    KeyClaim K Λ ↔ ∀ D : ValDer K Λ (Λ × Λ), ¬ D.ResidualRankTwo
theorem keyClaim_of_isAlgebraic (h2 : (2 : Λ) ≠ 0)
    (hΛ : ∀ a : Λ, IsAlgebraic (⊥ : Subfield Λ) a) : KeyClaim K Λ
theorem exists_valuationSubring_of_isAlternating_of_isAlgebraic (h2) (hΛ) (hΨ) : …  -- map form
-- S6′ (`KeyClaimCounterexample.lean`)
theorem not_keyClaim_of_algebraicIndependent {K : Type*} [Field K] [Algebra ℚ K] {s t : K}
    (hst : AlgebraicIndependent ℚ ![s, t]) : ¬ KeyClaim K K
theorem not_keyClaim_fractionRing_mvPolynomial :
    ¬ KeyClaim (FractionRing (MvPolynomial (Fin 2) ℚ)) (FractionRing (MvPolynomial (Fin 2) ℚ))
-- S7 (`ValDerExamples.lean`)
noncomputable def ValDer.ofDerivation (τ : K →+* E) (δ : K →+ Ω)
    (hδ : ∀ x y, δ (x * y) = τ x • δ y + τ y • δ x) : ValDer K E Ω           -- R = ⊤
noncomputable def ValDer.ofValuation (R) (τ : R →+* E) (hτ) (χ : Additive Kˣ →+ Ω)
    (hχ : ∀ u ∈ R.unitGroup, χ (.ofMul u) = 0) : ValDer K E Ω   -- δ = 0; needs a place τ
noncomputable def ValDer.ofStepBData (D : StepBData K E Ω) : ValDer K E Ω
theorem ValDer.eq_top_of_forall (D) (hD : D.ResidualRankTwo) (h1 : (H1) for D.dlog) : D.R = ⊤
theorem exists_ringHom_of_stepB (h2 : (2 : F) ≠ 0) (f) (h1 : (H1)) (h2' : (H2)) (h3 : (H3)) :
    ∃ τ : K →+* F, ∀ x hx, f x ≠ 0 → (τ x - 1) • f (1 - x) = τ x • f x   -- Prop. 6.9
```

A valuation is a `ValDer` only together with a place `τ : R →+* E` (an embedding of its residue
field in `E`, `ValDer.ofValuation`); purely valuative data in general (for instance `𝔽_p(t)` with
the `t`-adic valuation and `E = ℚ`) are the first alternative of `valuation_or_derivation`, which
is stated without `ValDer`.

`keyClaim_of_isAlgebraic` contains `keyClaim_of_isPrimeField` for `2 ≠ 0` (second proof, without
layers (B) and (C)) and is new for `ℚ̄`, `𝔽̄_ℓ` with `ℓ` odd, and number fields. Thus `theorem_3_1`,
`proposition_3_7`, `exists_valuationSubring_of_tame` hold for these `Λ` with the same proofs.

### File dependencies

```
Main ─ Multiplier ─ Place ─ ValDer ─┬─ ValDerUnique ─ ValDerExamples ─┬─ KeyClaimCounterexample
                                    └─ KeyClaimAlgebraic ─────────────┘
```

`KeyClaimAlgebraic.lean` and `ValDerExamples.lean` also import `Kronecker/NoGo.lean`
(`perfectField_bot`; `StepBData.δ`). Layers (B) and (C) (`Collinear.lean`, `KeyClaim.lean`) are not
used by the new proof; layer (A) is used only through S0.

### The proof of case (II) (`Place.lean`)

`PlaceData`: an `AltData` (`Δ : K → Ω` multiplicative, `Δ 0 = 0`, `Δ (-1) = 0`, `Δ (1 - x)` on the
line of `Δ x`) with `2 ≠ 0` and two transverse `z₁, z₂ ∈ N = {x | Δ x ≠ 0, μ x ∉ {0, 1}}` (for a
non-rigid `x`, `-x ∈ N`: (L0)). The written proof uses a map `τ : Kˣ → ℙ¹(E)`; here a point of `ℙ¹`
is a pair `(P x, Q x) ≠ 0` and every equality of points is cross-multiplied, so each step is a
polynomial identity proved by `linear_combination` (plus the transitivity `cross_trans`): `P = μ`,
`Q = μ - 1` where `Δ ≠ 0`, and `[P c : Q c] = t (c z₁) / t z₁` where `Δ c = 0`. Then: (P3)
`exists_N_notMem_span` (pigeonhole on `z₁, z₂, z₁ z₂, z₁ / z₂`), (∗) `μ_cross`, (L3′) `P_eq_Q`, (M1)
`cross_mul`, (M1′) `cross_inv`, `τ (-1) = -1` `P_neg_one`, (B) `cross_add`, (A) `cross_one_sub`,
(R1)–(R6), and `R = {x | Q x ≠ 0}`, `τ = P / Q`. The derivation (R7) is not taken from `StepBData`
on the residue field: additivity of `δ = τ • Δ` on `R` follows directly from the multiplier relation
(`map_add_of_leibniz` in `ValDer.lean`), so no residue field is constructed. See
`notes/valuation-derivation.md` §11.

## Coefficient generality

* Layer (A): no coefficients. `RigidElements.lean` needs `H` 2-saturated;
  `RigidElementsGeneral.lean` is the general case (`Rˣ ⊆ H ∪ t H`).
* Layer (B): any field `Λ`; needs `Ψ(-1) = 0` (automatic when `2 ≠ 0` in `Λ`).
* Layer (C): `Λ` a prime field (`ℚ`, `𝔽_ℓ`), or `char K = p > 0` with `p ≠ 0` and `2 ≠ 0` in `Λ`.
  The main theorems take `KeyClaim K Λ` as a hypothesis. By the valuation-or-derivation theorem it
  holds whenever `2 ≠ 0` and `Λ` is algebraic over its prime field (`keyClaim_of_isAlgebraic`), and
  for `2 ≠ 0` it fails exactly when some `ValDer K Λ (Λ × Λ)` has residual rank `≥ 2`
  (`keyClaim_iff_forall_not_residualRankTwo`).
* For `2 ≠ 0`, the hypothesis `KeyClaim K Λ` is *equivalent* to the map form for `Λ²`-valued maps.
  For the reverse implication, choose `R` supplied by the map form. Every non-rigid element is
  a unit of `R`, and the `Λ`-span of `Ψ(Rˣ)` has dimension at most one, so any two non-rigid
  elements have dependent images. The forward implication is
  `exists_valuationSubring_of_isAlternating`.
  Once `2 ≠ 0` in `Λ` is assumed, the Key Claim is the remaining coefficient-field hypothesis.
* `2 ≠ 0` in `Λ`: used for `Ψ(-1) = 0` and for 2-saturation of `H` (main theorem, Theorem 3.1
  for subspaces, Prop. 3.7, Stage 4). For `Λ = 𝔽_2` the map form and the pair form are proved in
  `CharTwo.lean` (with the hypothesis `Ψ(-1) = 0`, which is not automatic there), via the general
  AEJ theorem with the pair `(T, T)`. The map and pair theorems for non-prime coefficient fields
  of characteristic 2 remain open here. Theorem 3.1 for subspaces and Proposition 3.7 over
  `𝔽_2` are not done (Prop. 3.7 uses
  2-saturation of `Z(D)^⊥`).
* For an odd prime `ℓ`, `ℤ/ℓ` is covered as a prime field (`ZMod ℓ`).
  The rings `ℤ/ℓⁿ` for `n > 1` and `ℤ_ℓ` are outside these coefficient-field results.
* Torsion-free abelian groups `A`: a homomorphism `Kˣ → A` with `ℤ`-dependent values at
  `x, 1 - x` is the case `V = ℚ ⊗ A`, `Λ = ℚ` of the map form (not stated separately).
* With unrestricted coefficient field `Λ`, the Key Claim can fail, and so can the rank-one
  conclusion of the map form without that hypothesis. The following example gives a formalized
  failure of the Key Claim (`not_keyClaim_fractionRing_mvPolynomial`,
  `not_keyClaim_of_algebraicIndependent`):
  `K = Λ = ℚ(s, t)`, `ψ x = (∂ₛ x / x, ∂ₜ x / x)`. Then
  `ψ(-1) = 0`; `ψ` is alternating (`x + y = 1` gives `∂y = -∂x`, so `ψ y = -(x / y) ψ x`); `s`
  and `t` are non-rigid, with `ψ s = (1/s, 0)` and `ψ t = (0, 1/t)` independent; and the
  conclusion of the map form fails for this `ψ`: `R = K` is excluded because `ψ(Kˣ)` is not on a
  line, and a valuation ring `R ≠ K` with `ψ(1 + 𝔪_R) = 0` would force `𝔪_R ⊆ ℚ` (the common
  constants of `∂ₛ, ∂ₜ`), which is impossible since `𝔪_R ≠ 0` is an ideal of `R` and `s` or
  `s⁻¹` lies in `R`. The prime-field proof of the Key Claim uses that `A = ψ(1+u)/ψ(u)`
  is a ratio of integers. For arbitrary coefficient fields with `2 ≠ 0` the correct statement is the
  valuation-or-derivation theorem (`valuation_or_derivation`): this `ψ` is in case (II), the `dlog`
  of the derivation `(∂ₛ, ∂ₜ)` of the trivial valuation.

## Remaining `sorry`s

None.

## Next steps (for a later work package)

1. Theorem 3.1 for subspaces and Proposition 3.7 over `𝔽_2` (the map form over `𝔽_2` is done).
2. The equality `H = O^× T` of 1208.0583 Theorem 4(3) (only `O^× ⊆ H` is proved here).
3. Lemma 3.2 of 2211.14665 in full (reduction to the residue field), Lemma 3.3 (`v_I`),
   Lemma 3.6, if later applications need them.
4. An integral version of `exists_valuationSubring_of_tame` (`m` with values in `ℤ`, `u` in an
   arbitrary abelian group, with a torsion statement).
5. ~~The valuation-or-derivation dichotomy~~ (done, `notes/valuation-derivation.md`).
   Continuations, not proved here:
   * the residue-field form: `δ` induces a derivation of `IsLocalRing.ResidueField R` along the
     embedding induced by `τ` (here everything is stated on `R`); a description of the failure of
     `KeyClaim K Λ` in terms of residue fields embedding into `Λ` and their Kähler differentials
     (this needs the extension of homomorphisms from `Rˣ / (1 + 𝔪)` to `Kˣ`);
   * `KeyClaim K Λ` for every `Λ` when `char K = 0` and `trdeg_ℚ K ≤ 1` (expected from the previous
     item and Abhyankar's inequality);
   * determine whether case (I) has a coarsest compatible valuation ring `R` for which the
     span of `Δ(Rˣ)` has dimension at most one, using `exists_mul_of_not_le`;
   * coefficients of characteristic `2` (case (II) is expected to go through with `Δ(-1) = 0`;
     case (I) would use `RigidElementsGeneral.lean`);
   * `theorem_3_1`, `proposition_3_7`, `exists_valuationSubring_of_tame` restated for `Λ`
     algebraic over its prime field with `2 ≠ 0` in `Λ` (via `keyClaim_of_isAlgebraic`).
6. Refactor `Kronecker/Places.lean` to take its valuation ring from `RigidElements.lean`.
