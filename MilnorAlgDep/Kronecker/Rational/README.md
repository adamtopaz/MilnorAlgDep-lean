# The rational theorem for rational function fields (work in progress)

Goal (rational analogue of Blueprint Section 9 for `k(t)`):

> Let `k`, `l` be fields of characteristic `0`, `k` algebraic over `ℚ`. Every isomorphism of
> graded `ℚ`-algebras `φ : 𝒦_*(k(t)) ≃ 𝒦_*(l(t))` (`𝒦_* = MilnorKQ ⊥ = ℚ ⊗ K^M_*`) is
> `r^deg ∘ τ_*` for a field isomorphism `τ : k(t) ≃ l(t)` and some `r ∈ ℚ`, `r ≠ 0`.

The written proof is in the working notes (`notes/kronecker.tex` on the branch `kronecker`, section
"Rational function fields", Theorem `thm:genus0`), with one simplification: the hypothesis
`A(C_K) = C_L` there is not needed, because Blueprint Proposition 9.14 holds with rational
coefficients (`Constants.lean` here). Only `k` needs to be algebraic over `ℚ`.

With rational coefficients the degree-one part of `φ` is a `ℚ`-linear isomorphism
`ψ : K^×_ℚ ≃ L^×_ℚ` (`VOf ⊥ = Kˣ ⊗ ℚ`), not a map `Kˣ → Lˣ`; everything below is phrased for such
`ψ`. Notation: `m_P = CurveData.ordQ D P : L^×_ℚ → ℚ` (rational order), `u_P = CurveData.unitQ D P :
L^×_ℚ → VOf (1 + 𝔪_P)` (rational unit part; `VOf (1 + 𝔪_P) = ℚ ⊗ (Lˣ ⧸ (1 + 𝔪_P))` contains
`κ(P)ˣ ⊗ ℚ` and the order, and needs no residue field), `C_L = constSubmodule l` (image of
`lˣ ⊗ ℚ`).

## Status

### Stage A (generic, over `Kronecker.CurveData`; reusable for curves of positive genus): done

| File | Content | Integral counterpart |
|---|---|---|
| `Defs.lean` | `constSubmodule`, `CurveData.ordQ`, `CurveData.unitQ`, `CurveData.mem_constSubmodule_of_forall_ordQ_eq_zero` (rational (C1)), `CurveData.eq_zero_of_unitQ_eq_zero` (`u_P` injective on `C_L`), `CurveData.finsum_deg_mul_ordQ` (rational product formula), `IsRatTameCompatible`, `CurveData.AllPlaces` | Definitions 9.1, 9.2 |
| `TamePair.lean` | `ratTamePair` (`(m_P ∘ ψ, u_P ∘ ψ)` is a `TamePair`), `ordQ_map_eq_zero_of_isAlgebraic` | Lemma 9.9 |
| `Constants.lean` | `InConstQ`, `InConstQ.one_sub`, `InConstQ.of_isAlgebraic`, `constSubfieldQ`, `map_mem_constSubmodule_iff` (Prop. 9.14 (d)), for `ℚ`-linear isomorphisms `map_mem_constSubmodule_iff_of_bijective`, `map_mem_constSubmodule_iff_mem_of_bijective` (`ψ (C_K) = C_L`) | Lemma 9.13, Proposition 9.14 |
| `Local.lean` | `exists_ordQ_map_eq_mul` (point under a point, `r ∈ ℚ ∖ 0`, `u_P ∘ ψ` kills `1 + 𝔪_Q`), `RatLocalCorrespondence`, `exists_ratLocalCorrespondence` (bijection of points), `RatLocalCorrespondence.finsum_deg_mul_r_mul_ord` (weight identity `∑ deg P · r_P · ord_{π P} x = 0`) | Lemmas 9.17, Proposition 9.19 |

### Stage B (Milnor rings): done

| File | Content |
|---|---|
| `Milnor.lean` | `CurveData.ratTameForm`, `CurveData.tameSymbolQ` (rational tame symbol `𝒦_*(L) → VOf (1 + 𝔪_P)`), `MilnorKQ.isRatTameCompatible_degOne` (rational Lemma 9.6 (b)) |

### Stage C (rational function fields): in progress

See the section "Plan for Stage C" below.

## Deviations from the written proof

* `CurveData.AllPlaces` (every valuation ring `O ≠ K` containing the constants is the ring of a
  point) replaces (C2) of Blueprint Definition 9.1 in the local theory. With rational coefficients
  the order `m_P ∘ ψ` takes values in `ℚ`, so the valuation ring produced by the places theorem is
  of rank one with value group in `ℚ`, but nothing in the abstract curve data forces it to be
  discrete. For `k(t)` it holds by Ostrowski's theorem (Tau Ceti's `exists_integers_eq`, already
  used for `ratFuncCurveData`); for function fields of positive genus it is the classical fact that
  places of a function field of one variable are discrete.
* The constants: as in the integral case (Blueprint Proposition 9.14 (d)), `ψ (C_K) = C_L` is
  derived from `k` algebraic over `ℚ` (and `ψ` a tame-compatible `ℚ`-linear isomorphism); the
  hypothesis `A(C_K) = C_L` of the notes is not used.

## Plan for Stage C

1. `RatFunc` facts (new file): `ratFuncCurveData_allPlaces` (from Tau Ceti's
   `RatFuncCurve.exists_integers_eq`); points of degree one have constant residues
   (`exists_valuation_infty_sub_lt_one`, `adicOfIrreducibleResidueFieldEquiv`); for a point of degree
   `≥ 2` there is a polynomial no power of which is congruent to a constant (Kaplansky,
   `Kronecker/Kaplansky.lean`, applied to `AdjoinRoot q`).
2. Weights (notes, step 3): from `finsum_deg_mul_r_mul_ord` with `x` an irreducible polynomial
   (`ord = 1` at its point, `-deg` at `∞`): `r_P · deg P = c · deg π(P)`.
3. Rational points (step 4): if `P` has constant residues then every unit at `π P` has a power
   congruent to a constant (generic; uses `unitQ_map_eq_zero_iff` and `ψ (C_K) = C_L`), so
   `deg π P = 1` by Kaplansky; and symmetrically.
4. Coordinates (step 5): with `Σ = π⁻¹` on rational points, choose `y ∈ l(s)` with divisor
   `Σ(0) - Σ(∞)` (three cases, a Möbius function of `s`, Tau Ceti's `RatFunc.mobiusOf`), define
   `σ a` = residue of `y` at `Σ(a)`, show `ψ [t - a] = c [y - σ a] + γ_a`, evaluate at `Σ(b)`
   (`RatLocalCorrespondence.unitQ_map_eq_iff`, `CurveData.eq_of_unitQ_eq`), get `γ = -c [σ 1]`,
   `ψ [a] = c [σ a / σ 1]`, and apply the rigidity lemma (`exists_ringEquiv_of_rootsOfUnity`) to
   `a ↦ σ a / σ 1` (or to its inverse, so that only `k` needs to embed into `ℂ`).
5. Points of higher degree (step 6): `τ = (s ↦ y / σ 1) ∘ (coefficients by σ)`
   (`RatFunc.algEquivOfAdjoinEqTop`, `RatFunc.mapRingEquiv`); `B = (c^deg ∘ τ_*)⁻¹ ∘ φ` fixes
   constants and the `[t - a]`; for an irreducible `h` of degree `d ≥ 2`, `B [h] = γ_h + (d/e) [g]`,
   evaluation at `t = a` gives `[h(a)] = γ_h + (d/e) [g(a)]`; for `a ∈ ℚ` the quotient
   `h(a)^{Me} / (γ^e g(a)^{Md})` is a root of unity in the number field generated by the
   coefficients, which has finitely many roots of unity, so `h^{Me} = ζ γ^e g^{Md}` and `g = h`
   (this replaces the Zariski density argument of the notes).
6. Conclude `φ = degScale c ∘ map τ` with `MilnorKQ.eq_degScale_comp_map`.
