# Rational Milnor reconstruction

Here `𝒦_*(F) = MilnorKQ ⊥ = ℚ ⊗ K^M_*(F)` is the absolute rational Milnor ring.

## Characteristic-zero fields of positive transcendence degree over ℚ

Let `K` and `L` be characteristic-zero fields of transcendence degree one over `ℚ`. Every
graded `ℚ`-algebra isomorphism of their absolute rational Milnor rings is `r^deg ∘ τ_*` for
a unique pair consisting of a field isomorphism `τ : K ≃ L` and a nonzero rational `r`.
The same result holds for any characteristic-zero fields not algebraic over `ℚ` (Kronecker
dimension at least two). Neither theorem requires finite generation over the full constant fields.
See Blueprint Theorems 12.1 and 12.6. They depend only on `propext`, `Classical.choice`, and
`Quot.sound`. The second theorem combines the first with
Blueprint Theorem D and the exclusion of graded isomorphisms between transcendence degree one
and higher transcendence degree. [Proof notes][general-notes]

The declarations are in `MilnorAlgDep.MilnorKQ`.

```lean
variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

theorem existsUnique_eq_degScale_comp_map_trdegOne
    (hK : Algebra.trdeg ℚ K = 1) (hL : Algebra.trdeg ℚ L = 1)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le)

theorem existsUnique_eq_degScale_comp_map_charZero
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le)
```

The existence forms are `MilnorKQ.exists_eq_degScale_comp_map_trdegOne` and
`MilnorKQ.exists_eq_degScale_comp_map_charZero`. For characteristic-zero fields not algebraic
over `ℚ`, `MilnorKQ.nonempty_algEquiv_iff_charZero` states that the absolute rational Milnor
rings are isomorphic as graded `ℚ`-algebras exactly when the fields are isomorphic.

### Modules for the general proof

| File | Role |
|---|---|
| `General/Interfaces.lean` | Horizontal points, local quotients, fibre rules and samples. |
| `General/Geometry.lean` | Rational value coordinates, algebraic residues, exceptional values. |
| `General/Residue.lean` | Residue exactness, the contracted tame symbol and fibre identities. |
| `General/Correspondence.lean` | Prime constants, pullback of points and the correspondence. |
| `General/Evaluation.lean` | Ultrapower evaluation using eventual regularity of each input. |
| `General/Specialization.lean` | Transport of regularity and sampling over injective values. |
| `General/Phase.lean` | Fibre tests supplying a polynomial for transported constant pairs. |
| `General/Theorem.lean` | Gluing and reconstruction in transcendence degree one. |
| `General/LocalAction.lean` | Pullback of rings, common sign and action on values and residues. |
| `General/Dimension.lean` | Uniqueness, the dimension split and the application of Theorem D. |
| `General/CharZero.lean` | The positive-transcendence-degree theorem and its corollaries. |
| `Fiber.lean` | Adapters from function-field places to valuation rings and samples. |
| `PhaseRelation.lean`, `PencilLift.lean` | Shared fibre tests, pencil recovery and translation. |

### Proof map

The numbered steps below refer to the proof notes for Blueprint Section 12. Unqualified Lean
names belong to `MilnorAlgDep.Kronecker.RationalGeneral`. [Numbered steps][general-notes]

- §1 constructs positive value coordinates (`coordinate_nonempty`), identifies the constant
  classes (`constants_iff`) and handles algebraic residue fields (`residue_algebraic`).
  The local tame symbol (`tame_symbol`) gives transport of the prime field (`prime_constants`).
  The resulting correspondence (`point_under`, `horizontal_of_graded`) transports rational
  residues above a prescribed constant value (`fibre_rule`).
- §2 takes fibre-rule witnesses at every base value to obtain a common polynomial for
  transported pairs of constants (`phase_of_tests`, `phase_of_horizontal`).
- §§3–5 prove independence in the ultrapower, apply Theorem A there and descend to the
  constants (`Kronecker.RationalCurve.independent_scales`,
  `Kronecker.RationalCurve.phaseTheoremA`, `Kronecker.RationalCurve.phaseConstants`).
- §6 proves that each nonzero source element is a unit at every point over all but finitely
  many values of a transcendental parameter (`finite_bad_fibres`). Transporting this bound
  gives faithful specialization along the chosen sample (`transported_units`,
  `specialize_of_eventually_mem`, `sample_exists`).
- §§7–9 recover a parameter from two powers (`Kronecker.RationalCurve.mem_adjoin_power_pair`)
  and use a sample at powers of two to construct and translate lifts
  (`recover_in_adjoin`, `pairLift_of_sample`, `translate_of_sample`).
- §10 glues the lifts into a field isomorphism (`positive_lift`, `Kronecker.RationalCurve.glue`).
- §11 assembles the graded map and proves uniqueness
  (`MilnorKQ.existsUnique_eq_degScale_comp_map_trdegOne`,
  `MilnorKQ.eq_of_degScale_comp_map_eq_charZero`). The local statements identify the common
  sign and the scaled actions on rational values and residues
  (`signed_value`, `common_sign`, `value_action`, `residue_action`).
- §12 splits the dimensions, excludes the mixed case and applies Theorem D when both fields
  have an independent pair (`MilnorKQ.one_or_independent`,
  `MilnorKQ.no_gradedEquiv_one_high`, `MilnorKQ.exists_eq_degScale_comp_map_high`).
  The cases combine in `MilnorKQ.existsUnique_eq_degScale_comp_map_charZero`.

## Function fields of curves

Let `K/k` and `L/l` be function fields of one variable over characteristic-zero fields
algebraic over `ℚ`. For curves of every genus, each graded `ℚ`-algebra isomorphism
`𝒦_*(K) ≃ 𝒦_*(L)` is `r^deg ∘ τ_*` for a unique field isomorphism `τ : K ≃ L` and
nonzero rational number `r`. The bases may be smaller than the full constant fields, and
the curves need no rational points. The proof is in blueprint §10.
After passing to full constants, the proof applies Theorem A from the ultrapower of `k` to
the ultrapower of `D = ℚ̄`, with target constants the relative algebraic closure of `D(M)`,
where `M` is the group of germs of sequences of roots of unity.
[Written proof][curves-notes]

Since a one-variable function field has transcendence degree one over its base and that base
is algebraic over `ℚ`, both function fields have transcendence degree one over `ℚ`. The
statement is therefore a special case of the general one, as witnessed by
`MilnorKQ.existsUnique_eq_degScale_comp_map_functionField_of_trdegOne`.

In the namespace `MilnorAlgDep.MilnorKQ`, with `open TauCeti`:

```lean
theorem existsUnique_eq_degScale_comp_map_functionField'
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp
        (map (p.1 : K →+* L) bot_le)
```

The existence form is `MilnorKQ.exists_eq_degScale_comp_map_functionField'`.
The corollary `MilnorKQ.nonempty_algEquiv_functionField_iff'` says the rational Milnor rings
are isomorphic as graded `ℚ`-algebras exactly when the fields are isomorphic.
`MilnorKQ.existsUnique_eq_degScale_comp_map_functionField_of_numberField` specializes the
theorem to function fields of curves over number fields.

### Modules for the curve proof

In `Fiber.lean`, `RationalCurve.horizontal_of_graded` keeps its proof via curve data and
`exists_ratLocalCorrespondence`, with algebraicity over `ℚ` required only of the source base.
Specialization, phase and pencil arguments share the corresponding general tools.

| File | Role |
|---|---|
| `PhaseDefs.lean` | Rational classes, phase germs, the phase field, and the constant-pair relation. |
| `CurveInterfaces.lean` | Residue evaluation, the place and constant correspondence, and the two classes of a lift. |
| `Fiber.lean` | Place correspondence with residue identities, and evaluation along distinct places. |
| `PhaseRelation.lean` | One polynomial relation up to torsion for transported pairs of nonzero constants summing to one. |
| `PhaseScales.lean` | Independence of the two scales over the field generated by phase germs and algebraic closure. |
| `PhaseConstants.lean` | Theorem A in the ultrapower and descent to the two constant fields. |
| `PowerPair.lean` | Recover a transcendental parameter and the torsion factors from two scaled powers. |
| `PencilLift.lean` | Construct lifts of nonconstant functions and prove compatibility with translations. |
| `CurveGlue.lean` | Turn the lifts and their translation identities into a field isomorphism. |
| `CurveTheorem.lean` | Assemble the reconstruction, prove uniqueness, and derive the corollaries. |

### Proof map

Unqualified Lean declarations are in `MilnorAlgDep.Kronecker.RationalCurve`.
The lemma numbers refer to the [written proof][curves-notes].

| Lemma | Step | Lean declarations |
|---|---|---|
| 1 | Points, constants, residue evaluation, and the order formula | `horizontal_of_graded`, `horizontal_of_graded_symm`, `Kronecker.RatLocalCorrespondence.ordQ_map` |
| 2 | A common equation for transported pairs of nonzero constants summing to one | `phaseRelation_of_horizontal` |
| 3 | Independence over the phase field | `independent_scales` |
| 4 | Apply the multiplicative Theorem A | `phaseTheoremA` |
| 5 | Descend the constant field isomorphism and scale | `phaseConstants` |
| 6 | Embed by evaluating along distinct places | `specialize_injective_places` |
| 7 | Recover the generators from a power pair | `mem_adjoin_power_pair` |
| 8 | Lift a nonconstant function and its complement | `recover_powers` supplies the transcendental witness. `exists_pairLift` exports the two class equations in `PairLift`. |
| 9 | Translate a lift by constants and prove uniqueness | `translate_pairLift` |
| 10 | Glue the lifts into a field isomorphism | `glue` |
| 11 | Assemble the graded map and prove uniqueness | `MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'`, `MilnorKQ.eq_of_degScale_comp_map_eq_functionField` |

## Rational function fields

The general curve theorem covers rational function fields when both bases are algebraic over
`ℚ`. The separate theorem `MilnorKQ.exists_eq_degScale_comp_map_ratFunc` requires algebraicity
over `ℚ` only for the source base and permits any characteristic-zero target base. Its proof follows
Theorem `thm:genus0` of `notes/kronecker.tex` on the branch `kronecker`.

> Let `k`, `l` be fields of characteristic `0`, `k` algebraic over `ℚ`. Every isomorphism of
> graded `ℚ`-algebras `φ : 𝒦_*(k(t)) ≃ 𝒦_*(l(t))` (`𝒦_* = MilnorKQ ⊥ = ℚ ⊗ K^M_*`) is
> `r^deg ∘ τ_*` for a field isomorphism `τ : k(t) ≃ l(t)` and some `r ∈ ℚ`, `r ≠ 0`.

```lean
theorem MilnorKQ.exists_eq_degScale_comp_map_ratFunc {k l : Type*} [Field k] [Field l]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k]
    (φ : MilnorKQ (⊥ : Subgroup (RatFunc k)ˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup (RatFunc l)ˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : RatFunc k ≃+* RatFunc l) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom =
        (degScale (⊥ : Subgroup (RatFunc l)ˣ) r).comp
          (map (τ : RatFunc k →+* RatFunc l) bot_le)
```

Uniqueness of `τ` and `r` (`Theorem.lean`): `MilnorKQ.eq_of_degScale_comp_map_eq`,
`MilnorKQ.existsUnique_eq_degScale_comp_map_ratFunc`. The corollaries are
`MilnorKQ.nonempty_algEquiv_ratFunc_iff` (`𝒦_*(k(t)) ≅ 𝒦_*(l(t))` as graded algebras iff
`k(t) ≅ l(t)`) and `MilnorKQ.isGraded_iff_ratFunc_rat` (the graded automorphisms of
`𝒦_*(ℚ(t))` are exactly the `r^deg ∘ τ_*`, `r ≠ 0`).

Only `k` needs to be algebraic over `ℚ`; the hypothesis `A(C_K) = C_L` of the notes is not needed,
because Blueprint Proposition 9.14 holds with rational coefficients (`Constants.lean`).

With rational coefficients the degree-one part of `φ` is a `ℚ`-linear isomorphism
`ψ : K^×_ℚ ≃ L^×_ℚ` (`VOf ⊥ = Kˣ ⊗ ℚ`), not a map `Kˣ → Lˣ`; everything is phrased for such `ψ`.
Notation: `m_P = CurveData.ordQ D P : L^×_ℚ → ℚ` (rational order), `u_P = CurveData.unitQ D P :
L^×_ℚ → VOf (1 + 𝔪_P)` (rational unit part; `VOf (1 + 𝔪_P) = ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))` contains
`κ(P)ˣ ⊗ ℚ` and the order, and needs no residue field), `C_L = constSubmodule l` (image of
`lˣ ⊗ ℚ`), `ratCls x` the class of `x` (with `ratCls 0 = 0`).

### Shared modules and the proof for rational function fields

#### Generic modules over `Kronecker.CurveData`

| File | Content | Integral counterpart |
|---|---|---|
| `Defs.lean` | `constSubmodule`, `ratCls`, `CurveData.ordQ`, `CurveData.unitQ`, `CurveData.mem_constSubmodule_of_forall_ordQ_eq_zero` (rational (C1)), `CurveData.eq_zero_of_unitQ_eq_zero` (`u_P` injective on `C_L`), `CurveData.finsum_deg_mul_ordQ` (rational product formula), `IsRatTameCompatible`, `CurveData.AllPlaces` | Definitions 9.1, 9.2 |
| `TamePair.lean` | `ratTamePair` (`(m_P ∘ ψ, u_P ∘ ψ)` is a `TamePair`), `ordQ_map_eq_zero_of_isAlgebraic` | Lemma 9.9 |
| `Constants.lean` | `InConstQ`, `InConstQ.one_sub`, `InConstQ.of_isAlgebraic`, `constSubfieldQ`, `map_mem_constSubmodule_iff` (Prop. 9.14 (d)); for `ℚ`-linear isomorphisms `map_mem_constSubmodule_iff_of_bijective`, `map_mem_constSubmodule_iff_mem_of_bijective` (`ψ (C_K) = C_L`) | Lemma 9.13, Proposition 9.14 |
| `Local.lean` | `exists_ordQ_map_eq_mul` (point under a point, `r ∈ ℚ ∖ 0`, `u_P ∘ ψ` kills `1 + 𝔪_Q`), `RatLocalCorrespondence`, `exists_ratLocalCorrespondence` (bijection of points), `RatLocalCorrespondence.finsum_deg_mul_r_mul_ord` (weight identity `∑ deg P · r_P · ord_{π P} x = 0`) | Lemma 9.17, Proposition 9.19 |
| `Points.lean` | evaluation `CurveData.unitQ_ratCls_eq_of_v_sub_lt_one`, `RatLocalCorrespondence.unitQ_map_ratCls_eq`; `RatLocalCorrespondence.symm` (correspondence of `ψ⁻¹`); `CurveData.HasConstResidues`, `HasConstPowResidues`, `RatLocalCorrespondence.hasConstPowResidues_π` (step 4 of the notes, generic half) | |
| `FunctionField.lean` | `functionFieldCurveData_allPlaces` (`AllPlaces` for function fields of one variable) | Strengthens (C2) |
| `Coordinate.lean` | `CurveData.exists_zero_sub_of_simple_pole` (a function with one simple pole at a point of degree one takes every constant value exactly once, simply, at a point of degree one) | |
| `Milnor.lean` | `CurveData.ratTameForm`, `CurveData.tameSymbolQ` (rational tame symbol `𝒦_*(L) → VOf (1 + 𝔪_P)`), `MilnorKQ.isRatTameCompatible_degOne` | Lemma 9.6 (b) |

#### Modules for rational function fields

| File | Content | Notes, step |
|---|---|---|
| `RatFunc.lean` | `ratFuncCurveData_allPlaces`; `RatFuncCurve.hasConstResidues_of_degree_eq_one`, `RatFuncCurve.degree_eq_one_of_hasConstPowResidues` (Kaplansky at a place); `RatFuncCurve.exists_coordinate` (a Möbius coordinate with divisor `P₀ - P₁`); `RatLocalCorrespondence.deg_mul_r_eq` (weights `deg P · r_P = c · deg π P`); `RatLocalCorrespondence.degree_π_eq_one_iff` (rational points correspond) | 3, 4 |
| `Sigma.lean` | `RatFuncCurve.valueAt`; `RatLocalCorrespondence.pt`, `σ₀`, `γ`, `map_C_sub` (evaluation at `P_b`), `γ_eq`, `exists_ringEquiv_σ` (rigidity), `exists_coordinates` | 5 |
| `RootsOfUnity.lean` | `finite_rootsOfUnity_adjoin`, `exists_eq_C_mul_of_forall_rat` | 6 (arithmetic input) |
| `Higher.lean` | `map_mem_constSubmodule_iff_of_map_C`; `RatLocalCorrespondence.pt_eq`, `pointInfty_eq`, `weight_eq_one`, `map_ratCls_irreducible`; `eq_of_forall_ratCls_eval_eq` (the arithmetic); `eq_self_of_forall_map_C_eq` | 6 |
| `Theorem.lean` | `MilnorKQ.degOneEquiv`, `MilnorKQ.mapAlgEquiv`; `MilnorKQ.exists_eq_degScale_comp_map_ratFunc`, `MilnorKQ.eq_of_degScale_comp_map_eq`, `MilnorKQ.existsUnique_eq_degScale_comp_map_ratFunc`, `MilnorKQ.nonempty_algEquiv_ratFunc_iff`, `MilnorKQ.isGraded_iff_ratFunc_rat` | 7 |

### Details of the proof for rational function fields

* **`CurveData.AllPlaces`** (every valuation ring `O ≠ K` containing the constants is the ring of
  a point) replaces (C2) of Blueprint Definition 9.1 in the local theory. With rational
  coefficients the order `m_P ∘ ψ` takes values in `ℚ`, so the valuation ring produced by the
  places theorem is of rank one with value group in `ℚ`, but nothing in the abstract curve data
  forces it to be discrete. For `k(t)` it is Ostrowski's theorem (`ratFuncCurveData_allPlaces`);
  for function fields of one variable of any genus it is `functionFieldCurveData_allPlaces`
  (`FunctionField.lean`: the proof of (C2) for `functionFieldCurveData` never uses the
  cyclicity of the value group).
* **Constants**: `ψ (C_K) = C_L` is derived (rational Proposition 9.14) from `k` algebraic over
  `ℚ`; the hypothesis `A(C_K) = C_L` of the notes is not used.
* **Rigidity** is applied to `σ⁻¹ : l → k` rather than `σ`, so that only `k` has to embed into
  `ℂ`; therefore `l` need not be assumed algebraic over `ℚ`.
* **Step 5**: instead of normalizing `φ` by a Möbius transformation of `l(s)`, a Möbius coordinate
  `y` of `l(s)` with divisor `P_0 - P_∞` is chosen (`RatFuncCurve.exists_coordinate`, three
  cases), `σ₀ a` is the value of `y` at `P_a`, and the normalization `σ = σ₀ / σ₀ 1` absorbs the
  constant `γ = -c [σ₀ 1]`. The field isomorphism is `τ = (t ↦ y / σ₀ 1) ∘ (coefficients by σ)`.
* **Step 6**: the comparison of absolute values with a Zariski density argument is replaced by an
  algebraic one: for `a ∈ ℚ`, `h(a)^{Me} / (γ^e g(a)^{Md})` is a root of unity in the number field
  generated by the coefficients, which contains finitely many roots of unity, so one value is
  taken infinitely often. The polynomial equality `h^{Me} = ζ γ^e g^{Md}`
  (`exists_eq_C_mul_of_forall_rat`) gives `h ∣ g` and `g = h`.
* The degree bookkeeping of step 4 (`deg P = 1 ⟹ deg π P = 1`) goes through the residue field of
  Tau Ceti's places: `Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one` and Kaplansky's
  theorem (`surjective_algebraMap_of_pow_mem`) for `k → κ(Q)`.

[curves-notes]: ../../../notes/rational-curves.md
[general-notes]: ../../../notes/rational-general.md
