# The rational theorem for rational function fields

This directory formalizes the rational analogue of the integral Kronecker theorem for rational
function fields (the working notes `notes/kronecker.tex` on the branch `kronecker`, section
"Rational function fields", Theorem `thm:genus0`).

**Status: complete, no `sorry`.** The main theorems depend only on `propext`,
`Classical.choice`, `Quot.sound`.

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
`MilnorKQ.existsUnique_eq_degScale_comp_map_ratFunc`. Corollaries: `MilnorKQ.nonempty_algEquiv_ratFunc_iff` (`𝒦_*(k(t)) ≅ 𝒦_*(l(t))` as
graded algebras iff `k(t) ≅ l(t)`), `MilnorKQ.isGraded_iff_ratFunc_rat` (the graded automorphisms of
`𝒦_*(ℚ(t))` are exactly the `r^deg ∘ τ_*`, `r ≠ 0`).

Only `k` needs to be algebraic over `ℚ`; the hypothesis `A(C_K) = C_L` of the notes is not needed,
because Blueprint Proposition 9.14 holds with rational coefficients (`Constants.lean`).

With rational coefficients the degree-one part of `φ` is a `ℚ`-linear isomorphism
`ψ : K^×_ℚ ≃ L^×_ℚ` (`VOf ⊥ = Kˣ ⊗ ℚ`), not a map `Kˣ → Lˣ`; everything is phrased for such `ψ`.
Notation: `m_P = CurveData.ordQ D P : L^×_ℚ → ℚ` (rational order), `u_P = CurveData.unitQ D P :
L^×_ℚ → VOf (1 + 𝔪_P)` (rational unit part; `VOf (1 + 𝔪_P) = ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))` contains
`κ(P)ˣ ⊗ ℚ` and the order, and needs no residue field), `C_L = constSubmodule l` (image of
`lˣ ⊗ ℚ`), `ratCls x` the class of `x` (with `ratCls 0 = 0`).

## Files

### Generic (over `Kronecker.CurveData`; reusable for curves of positive genus)

| File | Content | Integral counterpart |
|---|---|---|
| `Defs.lean` | `constSubmodule`, `ratCls`, `CurveData.ordQ`, `CurveData.unitQ`, `CurveData.mem_constSubmodule_of_forall_ordQ_eq_zero` (rational (C1)), `CurveData.eq_zero_of_unitQ_eq_zero` (`u_P` injective on `C_L`), `CurveData.finsum_deg_mul_ordQ` (rational product formula), `IsRatTameCompatible`, `CurveData.AllPlaces` | Definitions 9.1, 9.2 |
| `TamePair.lean` | `ratTamePair` (`(m_P ∘ ψ, u_P ∘ ψ)` is a `TamePair`), `ordQ_map_eq_zero_of_isAlgebraic` | Lemma 9.9 |
| `Constants.lean` | `InConstQ`, `InConstQ.one_sub`, `InConstQ.of_isAlgebraic`, `constSubfieldQ`, `map_mem_constSubmodule_iff` (Prop. 9.14 (d)); for `ℚ`-linear isomorphisms `map_mem_constSubmodule_iff_of_bijective`, `map_mem_constSubmodule_iff_mem_of_bijective` (`ψ (C_K) = C_L`) | Lemma 9.13, Proposition 9.14 |
| `Local.lean` | `exists_ordQ_map_eq_mul` (point under a point, `r ∈ ℚ ∖ 0`, `u_P ∘ ψ` kills `1 + 𝔪_Q`), `RatLocalCorrespondence`, `exists_ratLocalCorrespondence` (bijection of points), `RatLocalCorrespondence.finsum_deg_mul_r_mul_ord` (weight identity `∑ deg P · r_P · ord_{π P} x = 0`) | Lemma 9.17, Proposition 9.19 |
| `Points.lean` | evaluation `CurveData.unitQ_ratCls_eq_of_v_sub_lt_one`, `RatLocalCorrespondence.unitQ_map_ratCls_eq`; `RatLocalCorrespondence.symm` (correspondence of `ψ⁻¹`); `CurveData.HasConstResidues`, `HasConstPowResidues`, `RatLocalCorrespondence.hasConstPowResidues_π` (step 4 of the notes, generic half) | |
| `FunctionField.lean` | `functionFieldCurveData_allPlaces` (`AllPlaces` for function fields of one variable) | (C2) |
| `Coordinate.lean` | `CurveData.exists_zero_sub_of_simple_pole` (a function with one simple pole at a point of degree one takes every constant value exactly once, simply, at a point of degree one) | |
| `Milnor.lean` | `CurveData.ratTameForm`, `CurveData.tameSymbolQ` (rational tame symbol `𝒦_*(L) → VOf (1 + 𝔪_P)`), `MilnorKQ.isRatTameCompatible_degOne` | Lemma 9.6 (b) |

### Rational function fields

| File | Content | Notes, step |
|---|---|---|
| `RatFunc.lean` | `ratFuncCurveData_allPlaces`; `RatFuncCurve.hasConstResidues_of_degree_eq_one`, `RatFuncCurve.degree_eq_one_of_hasConstPowResidues` (Kaplansky at a place); `RatFuncCurve.exists_coordinate` (a Möbius coordinate with divisor `P₀ - P₁`); `RatLocalCorrespondence.deg_mul_r_eq` (weights `deg P · r_P = c · deg π P`); `RatLocalCorrespondence.degree_π_eq_one_iff` (rational points correspond) | 3, 4 |
| `Sigma.lean` | `RatFuncCurve.valueAt`; `RatLocalCorrespondence.pt`, `σ₀`, `γ`, `map_C_sub` (evaluation at `P_b`), `γ_eq`, `exists_ringEquiv_σ` (rigidity), `exists_coordinates` | 5 |
| `RootsOfUnity.lean` | `finite_rootsOfUnity_adjoin`, `exists_eq_C_mul_of_forall_rat` | 6 (arithmetic input) |
| `Higher.lean` | `map_mem_constSubmodule_iff_of_map_C`; `RatLocalCorrespondence.pt_eq`, `pointInfty_eq`, `weight_eq_one`, `map_ratCls_irreducible`; `eq_of_forall_ratCls_eval_eq` (the arithmetic); `eq_self_of_forall_map_C_eq` | 6 |
| `Theorem.lean` | `MilnorKQ.degOneEquiv`, `MilnorKQ.mapAlgEquiv`; `MilnorKQ.exists_eq_degScale_comp_map_ratFunc`, `MilnorKQ.eq_of_degScale_comp_map_eq`, `MilnorKQ.existsUnique_eq_degScale_comp_map_ratFunc`, `MilnorKQ.nonempty_algEquiv_ratFunc_iff`, `MilnorKQ.isGraded_iff_ratFunc_rat` | 7 |

## Deviations from the written proof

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
  generated by the coefficients, which contains only finitely many roots of unity, so one value is
  taken infinitely often and `h^{Me} = ζ γ^e g^{Md}` as polynomials (`exists_eq_C_mul_of_forall_rat`);
  hence `h ∣ g` and `g = h`.
* The degree bookkeeping of step 4 (`deg P = 1 ⟹ deg π P = 1`) goes through the residue field of
  Tau Ceti's places: `Place.degree_eq_one_iff_forall_exists_valuation_sub_lt_one` and Kaplansky's
  theorem (`surjective_algebraMap_of_pow_mem`) for `k → κ(Q)`.

## Possible follow-ups

* Curves of positive genus: the generic part (`Defs`, `TamePair`, `Constants`, `Local`, `Points`,
  `Milnor`) applies to `functionFieldCurveData` (`functionFieldCurveData_allPlaces`), so the
  rational local correspondence of points holds for function fields of one variable of any genus
  over fields algebraic over `ℚ`. Only the steps after the local correspondence remain open
  (steps 3–6, which use the coordinate of the projective line; see the section "What is open" (B)
  of the notes).
