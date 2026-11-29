# The valuation-or-derivation theorem

Notes for the files `MilnorAlgDep/AlternatingPairs/{Main, Multiplier, Place, ValDer,
ValDerUnique, KeyClaimAlgebraic, KeyClaimCounterexample, ValDerExamples}.lean`.

**What the theorem is.** Let `E` be a field with `2 ≠ 0`, `Ω` an `E`-vector space, and
`Δ : K^× → Ω` a homomorphism such that `Δ(x)` and `Δ(1 − x)` are linearly dependent for every
`x ≠ 0, 1`. Then `Δ` either kills the principal units of a valuation ring and has rank at most
one on its units (the *valuation* case), or is a logarithmic derivative of residual rank at
least two, arising from a residue-field derivation along an embedding into `E` (the
*derivation* case), and the non-rigid elements determine which of these mutually exclusive
alternatives holds (§1).

**What it generalizes.** The dichotomy generalizes Topaz's rational-coefficient Theorem 3.1
to coefficient fields `E` with `2 ≠ 0`. Topaz states the theorem for weakly closed subspaces
of `Hom(K^×, ℚ)`. In the generalized map form, the Key Claim for `(K,E)` excludes the
residual-rank-two alternative (§10). The dichotomy also generalizes abstract Step B of
Theorem A (Blueprint Proposition 6.9) by removing (H1) and (H3)
(§2, `exists_ringHom_of_stepB`). [Topaz, arXiv:2211.14665](https://arxiv.org/abs/2211.14665)

**What is new.** The valuation-or-derivation dichotomy is the new result of these notes, now
Theorem 11.2 of the blueprint. Theorem 11.4 and Proposition 11.5 give versions of Topaz's
Theorem 3.1 and Proposition 3.7.

**Status.** The declarations for the theorem and its components are collected in §12. The
theorem depends on `propext`, `Classical.choice` and `Quot.sound`. Section 11 describes the
construction of the valuation ring, the direct proof of additivity of `δ` on that ring,
and the proof of `τ(−1) = −1` from two pairs. The equivalent forms (G) and (T) of §2 are
written formulations with no Lean declarations.

## 0. Notation and conventions

`K` is a field, `E` a field, `Ω` an `E`-vector space, `Δ : K^× → Ω` a homomorphism, extended to
`K` by `Δ(0) = 0` (Lean: `toFun`, `AltData.Δ`). `Δ` is *alternating* if `Δ(x)` and `Δ(1 − x)` are
linearly dependent for all `x ≠ 0, 1` (Lean: `IsAlternating E Δ`). `T = ker Δ ⊆ K^×`.

If `2 ≠ 0` in `E`, then `Δ(−1) = 0`, because `2Δ(−1) = Δ(1) = 0` (`map_neg_one_eq_zero`); hence
`Δ(−x) = Δ(x)`. The lemmas of §3 only use `Δ(−1) = 0` (Lean: the structure `AltData`).

`x, y ∈ K^×` are *transverse* if `Δ(x), Δ(y)` are linearly independent (`AltData.Transverse`).

**The multiplier.** For `x ∉ T` the vector `Δ(1 − x)` lies on the line `EΔ(x)`; write
`Δ(1 − x) = μ(x)Δ(x)`, and put `μ(x) = 0` for `x ∈ T` (`AltData.μ`). The multiplier is recorded by
the point `t(x) = [μ(x) : μ(x) − 1]` of the projective line `ℙ¹(E) = E ∪ {∞}`.
For a unit `x ∉ T`:

* `t(x) = 0` iff `μ(x) = 0` iff `1 − x ∈ T`.
* `t(x) = ∞` iff `μ(x) = 1` iff `Δ(1 − x) = Δ(x)`.

For every `x`, `t(x) ≠ 1`. If `μ(x) ≠ 1`, then `t(x) = μ(x)/(μ(x) − 1) ∈ E`
(`AltData.t`).

`N = {x ∉ T : t(x) ∈ E^×} = {x : Δ(x) ≠ 0, Δ(1 − x) ≠ 0, Δ(1 − x) ≠ Δ(x)}` (`AltData.N`,
`AltData.N_iff`).

**Non-rigid elements.** `x` is *non-rigid* if `x ∉ T` and `1 + x ∉ T ∪ xT` (`IsNonrigid Δ x`).

**Valuation rings.** For a valuation ring `O` of `K`: maximal ideal `𝔪`, units `O^×`, principal
units `1 + 𝔪`, residue field `κ`. `O` is *compatible* with `Δ` if `Δ(1 + 𝔪) = 0`.

**Projective line.** `1/0 = ∞`, `1/∞ = 0`, `1 − ∞ = ∞`, `a·∞ = ∞` for `a ≠ 0`, `a + ∞ = ∞` for
`a ≠ ∞`; `0·∞` and `∞ + ∞` are undefined. In homogeneous coordinates
`[a : b]·[c : d] = [ac : bd]` and `[a : b] + [c : d] = [ad + bc : bd]`; these formulas give the
operation when it is defined and the pair `(0, 0)` exactly when it is not. An equality of points
`[a : b] = [c : d]` means `ad = bc`.

## 1. The theorem

**Theorem (valuation or derivation).** Let `E` be a field with `2 ≠ 0`, `Ω` an `E`-vector space and
`Δ : K^× → Ω` an alternating homomorphism. Exactly one of the following holds.

* **(I)** The images `Δ(x)` of the non-rigid elements `x` lie in the span of `w`, allowing
  `w = 0`. Then there is a valuation ring `O` of `K` with `Δ(1 + 𝔪) = 0` and `Δ(O^×) ⊆ Ew`.
* **(II)** There are two non-rigid elements with linearly independent images. Then `Δ` is the
  logarithmic derivative of a logarithmic derivation of a valuation `(O, τ, δ)` (§2) of residual
  rank `≥ 2`: `O` is a valuation ring with `Δ(1 + 𝔪) = 0`, `τ : O → E` is a ring homomorphism with
  kernel `𝔪`, the map `δ(x) = τ(x)Δ(x)` (`δ(0) = 0`) is additive and satisfies
  `δ(xy) = τ(x)δ(y) + τ(y)δ(x)`, and `Δ(O^×)` contains two linearly independent vectors. This datum
  is unique, and `O` is the least valuation ring with `Δ(1 + 𝔪) = 0` (§9).

The two conclusions exclude each other, for every coefficient field `E` (§7).

*Lean:* `forall_isNonrigid_mem_span_or_transverseNonrigid` (the case distinction),
`exists_valuationSubring_of_forall_isNonrigid_mem_span` (case (I), `Main.lean`),
`exists_valDer_of_isAlternating` (case (II)), `valuation_or_derivation` (the dichotomy),
`not_valuation_and_derivation` (exclusivity), `existsUnique_valDer_of_isAlternating` (uniqueness);
the ring part of case (II) alone is `exists_ringHom_of_isAlternating` (`Place.lean`).

**Equivalence form.** For `2 ≠ 0` in `E`, a homomorphism `Δ : K^× → Ω` is alternating iff some
compatible valuation ring `O` has unit images spanning a subspace of dimension at most one,
or `Δ` is the `dlog` of a logarithmic derivation of a valuation. (`⟹` is the theorem; `⟸` is §8.)
*Lean:*
`isAlternating_iff_valuation_or_valDer`.

**Special cases.** The generalized map form (`exists_valuationSubring_of_isAlternating`,
`Main.lean`) assumes the *Key Claim*, which excludes case (II). Section 10 gives conditions
for the Key Claim. The abstract Step B of the blueprint (Proposition 6.9,
`StepBData.exists_ringHom`) assumes (H1) `Δ(x) = 0 ⟺ Δ(1 − x) = 0` and (H3) richness; under (H1)
every `x ∉ T` is non-rigid, (H3) gives case (II), and (H1) forces `O = K`
(`ValDer.eq_top_of_forall`); so for `2 ≠ 0` Proposition 6.9 follows (`exists_ringHom_of_stepB`).

## 2. Logarithmic derivations of a valuation

**Definition (form (Log)).** A *logarithmic derivation of a valuation* of `K` with values in `Ω`
is a quadruple `(O, τ, dlog, δ)`: a valuation ring `O` of `K`, a ring homomorphism `τ : O → E` with
kernel `𝔪` (a place of `K` with values in `E`; equivalently an embedding `τ̄ : κ → E`), a
homomorphism `dlog : K^× → Ω` (`dlog(0) = 0`), and an additive map `δ : O → Ω` with
`δ(x) = τ(x) dlog(x)` for `x ∈ O`. Its *residual rank* is at least two if two units of `O` have
linearly independent `dlog`s. (Lean: `ValDer K E Ω`, `ValDer.ResidualRankTwo`.)

**Basic properties** (Lean, `ValDer.lean`).

* `δ(xy) = τ(x)δ(y) + τ(y)δ(x)`: `dlog` is a homomorphism (`ValDer.δ_mul`).
* `δ(𝔪) = 0`, since `τ(𝔪) = 0` (`ValDer.δ_eq_zero_of_mem_nonunits`).
* `dlog(1 + 𝔪) = 0`: for `m ∈ 𝔪`, `τ(1 + m) = 1` and `δ(1 + m) = δ(1) + δ(m) = 0`
  (`ValDer.dlog_eq_zero_of_mem_principalUnitGroup`). So `O` is compatible with `dlog`, and `δ`
  induces a `τ̄`-derivation of `κ`.
* `dlog(−1) = 0` with no hypothesis on `E`: `δ(−1) = −δ(1) = 0` and
  `δ(−1) = τ(−1) dlog(−1) = −dlog(−1)` (`ValDer.dlog_neg_one`).

**Equivalent forms** (not formalized). Let `gr = ⊕_γ 𝔪^{≥γ}/𝔪^{>γ}` be the graded ring of `O`;
its non-zero homogeneous elements form the group `RV = K^×/(1 + 𝔪)`, `gr_0 = κ`, and
`lt : K → gr` is the leading term. Regard `Ω` as a `κ`-vector space through `τ̄`. The following data
are equivalent:

* (G) a degree-0 derivation `D : gr → gr ⊗_κ Ω`;
* (L) a homomorphism `Δ : K^× → Ω` with `Δ(1 + 𝔪) = 0` such that `δ̄(a) = τ̄(a)Δ(a)` (`a ∈ κ^×`),
  `δ̄(0) = 0`, is a `τ̄`-derivation of `κ`;
* (T) a homomorphism `Δ : K^× → Ω` such that `x ↦ lt(x) ⊗ (1 + εΔ(x))` (with values in the graded
  dual numbers `gr ⊗_κ (E ⊕ εΩ)`) is additive on leading terms: `λ(x + y) = λ(x)` if
  `v(x) < v(y)`, and `λ(x + y) = λ(x) + λ(y)` if `v(x) = v(y) = v(x + y)`;
* (Log) as above.

(L) ⟺ (Log): given (Log), `δ` vanishes on `𝔪`, hence factors through `κ`, and
`Δ(1 + x) = δ(1 + x) = 0` for `x ∈ 𝔪`; conversely `δ = δ̄ ∘ res`. (G) ⟹ (L): `Δ = a^{-1}D(a)` is a
homomorphism on homogeneous units by the Leibniz rule and `D|_{gr_0}` is a `τ̄`-derivation.
(L) ⟹ (G): put `D(a) = a ⊗ Δ(a)` on homogeneous `a ≠ 0`; Leibniz is clear, and for
`a, b ∈ gr_γ` with `a + b ≠ 0`, `c = b/a ∈ κ`:
`(a + b)Δ(a + b) = (a + b)Δ(a) + a δ̄(1 + c) = (a + b)Δ(a) + ac(Δ(b) − Δ(a)) = aΔ(a) + bΔ(b)`.
(L) ⟺ (T): the first condition of (T) says `Δ(1 + y/x) = 0` for `y/x ∈ 𝔪`; given it, the second says
`(1 + c)Δ̄(1 + c) = cΔ̄(c)` for `c ∈ κ ∖ {0, −1}`, i.e. `δ̄(1 + c) = δ̄(c)`, which together with the
Leibniz rule is additivity of `δ̄`.

**Examples** (Lean, `ValDerExamples.lean`).

* *Derivations* (`ValDer.ofDerivation`): `O = K`, `τ : K → E` a field embedding, `δ : K → Ω` a
  `τ`-derivation, `dlog = δ/τ`.
* *Valuations with a place* (`ValDer.ofValuation`): a valuation ring `O` with a ring homomorphism
  `τ : O → E` with kernel `𝔪` (an embedding of `κ` into `E`) and a homomorphism `χ : K^× → Ω`
  trivial on `O^×` (a character of the value group); `δ = 0`, `dlog = χ`. Without such a place
  there is no logarithmic derivation (for instance `𝔽_p(t)` with the `t`-adic valuation and
  `E = ℚ`: `κ = 𝔽_p` does not embed in `ℚ`); purely valuative data in general are the first
  alternative of the theorem, which is stated without places.
* *Step B of the blueprint* (`ValDer.ofStepBData`): the ring homomorphism of Proposition 6.9 and
  the derivation `StepBData.δ` (`Kronecker/NoGo.lean`) form a logarithmic derivation with `O = K`.

## 3. Lemmas valid for every alternating map

In this section `Δ` is alternating with `Δ(−1) = 0`; `E` is arbitrary.

**(L0)** `x ∉ T` is non-rigid iff `−x ∈ N`, i.e. iff `t(−x) ∈ E^×`.
*Proof.* `Δ(1 + x) = Δ(1 − (−x)) = μ(−x)Δ(−x) = μ(−x)Δ(x)`. So `1 + x ∈ T` iff `μ(−x) = 0`, and
`1 + x ∈ xT` iff `μ(−x) = 1`. (If `1 + x = 0`, then `x = −1 ∈ T`.) ∎
*Lean:* `AltData.isNonrigid_iff`.

**(L1)** For `x ∉ T`: `μ(1/x) = 1 − μ(x)`, so `t(1/x) = 1/t(x)`. If moreover `μ(x) ≠ 0`, then
`μ(1 − x) = 1/μ(x)`, so `t(1 − x) = 1 − t(x)`.
*Proof.* `1 − 1/x = −(1 − x)/x`, so `Δ(1 − 1/x) = Δ(1 − x) − Δ(x) = (μ(x) − 1)Δ(x) =
(1 − μ(x))Δ(1/x)`. If `μ(x) ≠ 0` then `1 − x ∉ T` and
`Δ(x) = Δ(1 − (1 − x)) = μ(1 − x)Δ(1 − x) = μ(1 − x)μ(x)Δ(x)`. For `t`:
`[1 − μ : −μ] = [μ − 1 : μ]` and `[1/μ : 1/μ − 1] = [1 : 1 − μ] = [μ − 1 − μ : μ − 1]`. ∎
*Lean:* `AltData.μ_inv`, `AltData.μ_one_sub`.

**(L2)** For transverse `x, y`: `xy ∉ T` and `μ(xy)(μ(x) + μ(y) − 1) = μ(x)μ(y)`. Equivalently
`μ(xy)(μ(x) − 1)(μ(y) − 1) = (μ(xy) − 1)μ(x)μ(y)`, i.e. `t(xy) = t(x)t(y)` whenever the product is
defined (that is, unless `{t(x), t(y)} = {0, ∞}`).
*Proof.* `Δ(xy) = Δ(x) + Δ(y) ≠ 0`. Put `u = x(1 − y)/(x − 1)`; then `1 − xy = (1 − x)(1 − u)` and
`Δ(u) = (1 − μ(x))Δ(x) + μ(y)Δ(y)`. If `Δ(u) = 0` then `μ(x) = 1`, `μ(y) = 0`, and both sides of
the identity vanish. Otherwise `u ∉ T` and
`μ(xy)(Δx + Δy) = Δ(1 − xy) = μ(x)Δx + μ(u)((1 − μ(x))Δx + μ(y)Δy)`. Comparing coefficients,
`μ(xy) = μ(x) + μ(u)(1 − μ(x))` and `μ(xy) = μ(u)μ(y)`; multiply the first by `μ(y)` and substitute
the second. The second form follows from `(μ(x) − 1)(μ(y) − 1) = μ(x)μ(y) − (μ(x) + μ(y) − 1)`. ∎
*Lean:* `AltData.Transverse.μ_mul`, `AltData.Transverse.μ_mul_cross`.

**(L3)** Let `c ∈ T` with `1 − c ∉ T`, and `z` with `Δ(z) ∉ EΔ(1 − c)`. Then `μ(cz) = μ(z)`.
*Proof.* `q = z(1 − c)/(1 − z)` satisfies `1 − cz = (1 − z)(1 + q)` and
`Δ(q) = (1 − μ(z))Δ(z) + Δ(1 − c) ≠ 0`; `1 + q ≠ 0` because `cz ∉ T`. With `Δ(1 + q) = aΔ(q)`
(`a = μ(−q)`): `μ(cz)Δ(z) = Δ(1 − cz) = μ(z)Δ(z) + a(1 − μ(z))Δ(z) + aΔ(1 − c)`; by independence
`a = 0` and `μ(cz) = μ(z)`. ∎
*Lean:* `AltData.μ_mul_of_Δ_eq_zero`.

**(L4)** If `O` is a valuation ring with `Δ(1 + 𝔪) = 0`, every non-rigid element is a unit of `O`.
*Proof.* If `x ∈ 𝔪`, then `1 + x ∈ T`; if `x^{-1} ∈ 𝔪`, then `1 + x = x(1 + x^{-1}) ∈ xT`. ∎
*Lean:* `IsNonrigid.mem_unitGroup` (`Main.lean`; it does not even need `Δ(−1) = 0`).

## 4. Case (II): the place

From now on until §6, `2 ≠ 0` in `E` and (II) holds. By (L0) there are transverse `z₁, z₂ ∈ N`
(the negatives of two non-rigid elements with independent images). Write `ξ = Δ(z₁)`,
`η = Δ(z₂)`. (Lean: the structure `PlaceData`, built in `exists_ringHom_of_isAlternating`.)

**(P3)** For any three vectors `v₁, v₂, v₃` there is `z ∈ N` with `Δ(z) ∉ Ev_i` for `i = 1, 2, 3`.
In particular any two elements outside `T` are transverse to a common element of `N`.
*Proof.* `z₁z₂ ∈ N` by (L2): `μ(z₁z₂)(μ₁ + μ₂ − 1) = μ₁μ₂ ≠ 0`, and `μ(z₁z₂) = 1` would give
`(μ₁ − 1)(μ₂ − 1) = 0`. `1/z₂ ∈ N` by (L1), and `z₁, 1/z₂` are transverse, so `z₁/z₂ ∈ N`. The four
values `ξ, η, ξ + η, ξ − η` are pairwise independent (for `ξ ± η` because `2 ≠ 0`), so each line
`Ev_i` contains at most one of them; by pigeonhole one of the four lies on none of the three
lines. ∎
*Lean:* `PlaceData.exists_N_notMem_span`, `PlaceData.exists_N_transverse`.

**Definition of `τ : K^× → ℙ¹(E)`.** `τ(x) = t(x)` for `x ∉ T`. For `c ∈ T`,
`τ(c) = t(cz)/t(z)` for `z ∈ N` (a point of `ℙ¹(E)` since `t(z) ∈ E^×`; note `cz ∉ T`). This does
not depend on `z`: for transverse `z, z′ ∈ N`, (L2) applied to `(cz, z′)` and to `(cz′, z)` (one
factor has `t ∈ E^×`, and `Δ(cz) = Δ(z)`) gives `t(cz)t(z′) = t(czz′) = t(cz′)t(z)`; two arbitrary
elements of `N` are joined through a common transverse element (P3). Clearly `τ(1) = 1`.
*Lean:* `PlaceData.P`, `PlaceData.Q` (§11); independence: `PlaceData.cross_of_Δ_eq_zero_aux`,
`PlaceData.μ_cross_of_Δ_eq_zero`.

**(∗)** `t(xz) = τ(x)t(z)` (and `xz ∉ T`) for `x ∈ K^×` and `z ∈ N` with `Δ(z) ∉ EΔ(x)`.
*Proof.* For `x ∉ T`, `x` and `z` are transverse: (L2). For `x ∈ T`: the definition. ∎
*Lean:* `PlaceData.μ_cross`, `PlaceData.μ_cross'`.

**(L3′)** `τ(c) = 1` for `c ∈ T` with `1 − c ∉ T`.
*Proof.* Take `z ∈ N` with `Δ(z) ∉ EΔ(1 − c)` (P3); by (L3) and the definition,
`τ(c) = t(cz)/t(z) = 1`. ∎
*Lean:* `PlaceData.P_eq_Q`.

**(M1)** `τ(xy) = τ(x)τ(y)` whenever `τ(y) ∈ E^×`.
*Proof.* If `Δ(y) ∉ EΔ(x)`, then `y ∉ T`, so `y ∈ N`, and this is (∗) with `z = y`. Otherwise
choose `z ∈ N` with `Δ(z) ∉ EΔ(x) ∪ EΔ(xy) ∪ EΔ(y)` (P3). By (∗), `t(yz) = τ(y)t(z) ∈ E^×` and
`yz ∉ T`, so `yz ∈ N`; and `Δ(yz) = Δ(y) + Δ(z) ∉ EΔ(x)`. By (∗) twice,
`τ(xy)t(z) = t(xyz) = τ(x)t(yz) = τ(x)τ(y)t(z)`; cancel `t(z) ∈ E^×`. ∎
*Lean:* `PlaceData.cross_mul`.

**(M1′)** `τ(1/y) = 1/τ(y)` for all `y`.
*Proof.* For `y ∉ T` this is (L1). Let `y ∈ T`. If `τ(y) ∈ E^×` (or `τ(1/y) ∈ E^×`), (M1) gives
`1 = τ(1) = τ(1/y)τ(y)`. Otherwise `τ(y), τ(1/y) ∈ {0, ∞}`, and the only pairs not of the form
`(e, 1/e)` are `τ(y) = τ(1/y) = e ∈ {0, ∞}`. Then for the transverse `z₁, z₂ ∈ N`:
`t(yz₁) = e = t(z₂/y)` by (∗), the elements `yz₁` and `z₂/y` are transverse (their images are `ξ`
and `η`), and (L2) gives `t(z₁z₂) = e·e = e`, contradicting `t(z₁z₂) = t(z₁)t(z₂) ∈ E^×`. ∎
*Lean:* `PlaceData.cross_inv`.

**Consequences.** `G = τ^{-1}(E^×)` is a subgroup of `K^×` and `τ|_G : G → E^×` is a
homomorphism; `N = G ∖ T`; with `Z = τ^{-1}(0)`: `τ^{-1}(∞) = Z^{-1}`, `K^× = G ⊔ Z ⊔ Z^{-1}`,
`GZ = Z`; and `τ(−1)² = τ(1) = 1`, so `−1 ∈ G`.
*Lean:* `PlaceData.G`, `AltData.N.G`, `PlaceData.G.mul`, `PlaceData.G.inv`, `PlaceData.neg_one_G`,
`PlaceData.G.P_mul_eq_zero_iff`, `PlaceData.G.Q_mul_eq_zero_iff`, `PlaceData.P_inv_eq_zero_iff`.

## 5. Case (II): additivity

**(B)** Let `a, b` be transverse, not both with `t = ∞`. Then `a + b ∉ T` and
`t(a + b) = t(a) + t(b)`. Moreover `τ(−1) = −1`.
*Proof.* `a + b = b(1 − r)` with `r = −a/b`, `Δ(r) = Δ(a) − Δ(b) ≠ 0`, so
`Δ(a + b) = μ(r)Δ(a) + (1 − μ(r))Δ(b) ≠ 0`. Write `ε = τ(−1) ∈ E^×`.

(iv) *`t(a) ≠ 0` and `b ∈ N`: then `t(a + b) = t(b) − εt(a)`.* By (L1), `t(1/b) = 1/t(b) ∈ E^×`;
`a` and `1/b` are transverse, so by (L2) `t(a/b) = t(a)/t(b) ≠ 0`, and by (M1)
`t(r) = τ(r) = εt(a)/t(b) ≠ 0`. So `μ(r) ≠ 0`, `1 − r ∉ T`, `t(1 − r) = 1 − t(r)` (L1), and
`Δ(1 − r) = μ(r)(Δa − Δb)` is independent of `Δ(b)`. By (L2) (`t(b) ∈ E^×`),
`t(a + b) = t(b)(1 − εt(a)/t(b)) = t(b) − εt(a)`. (This holds also when `t(a) = ∞`.)

*`ε = −1`.* Apply (iv) to transverse `x, y ∈ N` in both orders: `t(y) − εt(x) = t(x) − εt(y)`,
i.e. `(1 + ε)(t(x) − t(y)) = 0`. If `ε ≠ −1`, then `t(z₁) = t(z₂)` and, applied to the transverse
pair `z₁, z₁z₂` of elements of `N`, `t(z₁) = t(z₁z₂) = t(z₁)t(z₂) = t(z₁)²`; so `t(z₁) ∈ {0, 1}`,
impossible for `z₁ ∈ N`. Hence (iv) reads `t(a + b) = t(a) + t(b)`.

(i) *`t(a) = t(b) = 0`.* Then `1 − a, 1 − b ∈ T` with `τ = 1` (L3′), and `τ((1 − a)(1 − b)) = 1`
(M1). By (L2) `t(ab) = 0`, so `q = ab/((1 − a)(1 − b))` has `q ∉ T` and `τ(q) = 0` (M1, M1′);
hence `μ(q) = 0`, i.e. `Δ(1 − q) = 0`. As `1 − (a + b) = (1 − q)(1 − a)(1 − b)`,
`Δ(1 − (a + b)) = 0`: `t(a + b) = 0`.

(ii) *`t(b) = 0 ≠ t(a)`.* By (L1), (L2), `t(b/a) = 0·t(a)^{-1} = 0`; by (M1) `τ(−b/a) = 0`; so
`c = 1 + b/a ∈ T`, while `1 − c = −b/a ∉ T`, so `τ(c) = 1` (L3′) and
`t(a + b) = τ(ac) = τ(a)τ(c) = t(a)` (M1).

(iii) *`t(a) = 0 ≠ t(b)`*: exchange `a` and `b`. If `t(a), t(b) ≠ 0` and not both are `∞`, then up
to exchange `b ∈ N`: this is (iv). ∎
*Lean:* `AltData.Transverse.Δ_add_ne_zero`, `PlaceData.cross_add_aux` (iv),
`PlaceData.neg_one_add_mul_sub_eq_zero`, `PlaceData.P_neg_one` (`τ(−1) = −1`),
`PlaceData.μ_add_eq_zero` (i), `PlaceData.μ_add_cross_of_μ_eq_zero` (ii), `PlaceData.cross_add`,
`PlaceData.t_add` (finite values).

**(A)** `τ(1 − x) = 1 − τ(x)` in `ℙ¹(E)` for all `x ≠ 0, 1`.
*Proof.* If `x, 1 − x ∉ T`: (L1). If `x ∈ T`, `1 − x ∉ T`: `τ(x) = 1` (L3′) and `μ(1 − x) = 0`, so
`τ(1 − x) = 0`; symmetrically if `x ∉ T`, `1 − x ∈ T`. Let `x, 1 − x ∈ T`, `σ = τ(x)`,
`σ′ = τ(1 − x)`, `z = z₁`, `z′ = z₂`, `α = t(z)`, `β = t(z′)`. By (B), `t(z + z′) = α + β ∈ E`. By
(∗), `t((1 − x)z) = σ′α`. Suppose `σ′ ≠ ∞`. Then `w = (1 − x)z + z′` has `t(w) = σ′α + β ≠ ∞` by
(B); `τ(−(1 − x)z/z′) = −σ′α/β ≠ ∞` by (M1), (∗), so `μ(−(1 − x)z/z′) ≠ 1` and
`Δ(w) = μΔ(z) + (1 − μ)Δ(z′)` is independent of `Δ(xz) = Δ(z)`. By (B) and (∗),
`α + β = t(z + z′) = t(xz + w) = t(xz) + t(w) = σα + σ′α + β`. The left side is finite, so
`σ ≠ ∞`, and `σ + σ′ = 1`. By symmetry `σ ≠ ∞ ⟹ σ′ ≠ ∞`; so either both are finite with sum `1`, or
both are `∞`. ∎
*Lean:* `PlaceData.one_sub_aux` (the case `x, 1 − x ∈ T` with `σ′ ≠ ∞`), `PlaceData.cross_one_sub`.

## 6. Case (II): the valuation ring and the derivation

Put `𝔪 = Z ∪ {0}`, `O = G ∪ 𝔪`, `τ(0) = 0`.

**(R1)** For `x ∈ Z`: `1 − x ∈ G` and `τ(1 − x) = 1` (by (A); `x ≠ 1` as `τ(1) = 1`). Also
`−Z = Z` (M1, `τ(−1) = −1`). *Lean:* `PlaceData.one_sub_of_P_eq_zero`,
`PlaceData.P_neg_eq_zero_iff`.

**(R2)** `𝔪` is closed under addition. Let `x, y ∈ Z`, `x + y ≠ 0`. Then `y′ = y/(1 − x) ∈ GZ = Z`
and `1 − (x + y) = (1 − x)(1 − y′) ∈ G` with `τ = 1` (R1, M1); by (A), `τ(x + y) = 0`.
*Lean:* `PlaceData.P_add_eq_zero`.

**(R3)** `O` is closed under addition and `τ : O → E` is additive. For `g ∈ G`, `m ∈ Z`:
`g + m = g(1 + m/g)` with `−m/g ∈ Z`, so `1 + m/g ∈ G` with `τ = 1` (R1) and `τ(g + m) = τ(g)`.
For `g, g′ ∈ G` with `g + g′ ≠ 0`: `r = −g′/g ∈ G ∖ {1}` and `τ(1 − r) = 1 + τ(g′)/τ(g) ∈ E` by (A),
so `1 − r ∈ O` and `τ(g + g′) = τ(g)τ(1 − r) = τ(g) + τ(g′)` (M1). With (R2), `O` is an additive
group. *Lean:* `PlaceData.G.add_of_P_eq_zero`, `PlaceData.G.add_G`, `PlaceData.Q_add_ne_zero`.

**(R4)** `Z·Z ⊆ Z`. Let `x, y ∈ Z`. By (R1), `(1 + x)(1 + y) ∈ G`, so
`xy = (1 + x)(1 + y) − 1 − x − y ∈ O` by (R3). If `xy ∈ G`, then `x = xy·y^{-1} ∈ GZ^{-1} = Z^{-1}`,
which is false. So `xy ∈ Z`. *Lean:* `PlaceData.P_mul_eq_zero`.

**(R5)** `O` is a valuation ring of `K` with `O^× = G` and maximal ideal `𝔪`, and `τ : O → E` is a
ring homomorphism with kernel `𝔪`. (Subring: (R3), (R4), `GG ⊆ G`, `GZ ⊆ Z`; `x ∈ O` or
`x^{-1} ∈ O` since `K^× = G ⊔ Z ⊔ Z^{-1}`; multiplicativity of `τ` on `G × G` is (M1), on the rest
both sides vanish.) *Lean:* `PlaceData.valuationSubring`, `PlaceData.τ`, `PlaceData.Q_mul_ne_zero`,
`PlaceData.Q_inv_ne_zero_of_Q_eq_zero`, `PlaceData.mem_nonunits_iff`, `PlaceData.mem_unitGroup_iff`,
`PlaceData.τ_eq_zero_iff`.

**(R6)** `Δ(1 + 𝔪) = 0`. For `x ∈ Z`: if `x ∉ T`, then `t(x) = 0`, i.e. `Δ(1 − x) = 0`; if `x ∈ T`
and `Δ(1 − x) ≠ 0`, then `τ(x) = 1` by (L3′), not `0`. (And `−Z = Z`.)
*Lean:* `PlaceData.Δ_eq_zero_of_mem_principalUnitGroup`.

**(R7)** *The derivation.* First the *multiplier relation* `(τ(x) − 1)Δ(1 − x) = τ(x)Δ(x)` for all
`x ∈ O`: if `x ∉ T`, then `τ(x) = t(x) = μ(x)/(μ(x) − 1)` is finite; if `x ∈ T`, either
`1 − x ∈ T` and both sides vanish, or `τ(x) = 1` (L3′). Put `δ(x) = τ(x)Δ(x)` on `O`. Then
`δ(xy) = τ(x)δ(y) + τ(y)δ(x)` (`Δ` is a homomorphism), `δ(1 − x) = −δ(x)` (the multiplier relation
and `τ(1 − x) = 1 − τ(x)`), and `δ(−x) = −δ(x)` (`τ(−1) = −1`, `Δ(−1) = 0`). These three properties
make `δ` additive: for `x, y ∈ O`, `y ≠ 0`, either `q = x/y ∈ O` or `y/x ∈ O`; in the first case
`x + y = y(1 − (−q))` and
`δ(x + y) = τ(y)δ(1 + q) + τ(1 + q)δ(y) = τ(y)δ(q) + δ(y) + τ(q)δ(y) = δ(qy) + δ(y)`.
So `(O, τ, Δ, δ)` is a logarithmic derivation of a valuation (§2), and its residual rank is `≥ 2`
because `z₁, z₂ ∈ G = O^×`. By (R6) `δ` vanishes on `𝔪` and induces a derivation of `κ` along the
embedding `τ̄ : κ → E`. (Alternatively, the induced map `Δ̄ : κ^× → Ω` satisfies the hypotheses
(H1)–(H3) of the blueprint's Step B with ring homomorphism `τ̄`, and the derivation property of
`τ̄Δ̄` is `StepBData.δ_add`, `StepBData.δ_mul` of `Kronecker/NoGo.lean`.)
*Lean:* `PlaceData.τ_sub_one_smul` (multiplier relation), `map_add_of_leibniz` (additivity),
`exists_ringHom_of_isAlternating` (`O`, `τ`, (R6), the multiplier relation, two independent units),
`exists_valDer_of_isAlternating` (the logarithmic derivation).

## 7. Case (I); exclusivity

**Case (I).** Let `Ew` contain `Δ(x)` for all non-rigid `x`, and `H = Δ^{-1}(Ew) ⊇ T`. Then `(T, H)`
is a *rigid pair*: `−1 ∈ T`; if `x ∉ H` then `x ∉ T` and `x` is rigid, so `1 + x ∈ T` or
`1 + x ∈ xT`, i.e. `1 + x ∈ T` or `1 + x^{-1} ∈ T`. `H` is 2-saturated: `2Δ(x) ∈ Ew ⟹ Δ(x) ∈ Ew`
since `2 ≠ 0`. The theorem of Arason–Elman–Jacob on rigid elements (Theorem 2.10 in the 2-saturated
case; Lean `RigidPair.exists_valuationSubring`, `RigidElements.lean`) gives a valuation ring `O`
with `O^× ⊆ H` and `1 + 𝔪 ⊆ T`. This is the second half of the proof of the generalized
map form, where the Key Claim supplies the span of `w`, allowing `w = 0`.
*Lean:* `exists_valuationSubring_of_forall_isNonrigid_mem_span` (`Main.lean`).

**Units with `dlog ≠ 0` are non-rigid.** Let `(O, τ, dlog, δ)` be a logarithmic derivation of a
valuation and `u ∈ O^×` with `dlog(u) ≠ 0`. If `τ(1 + u) = 0`, then `−u ∈ 1 + 𝔪`, so
`dlog(u) = dlog(−u) = 0` (§2), a contradiction. So `1 + u` is a unit and
`τ(1 + u) dlog(1 + u) = δ(1 + u) = δ(u) = τ(u) dlog(u)`: `dlog(1 + u) = c·dlog(u)` with
`c = τ(u)/(1 + τ(u)) ∉ {0, 1}`. Hence `1 + u ∉ T ∪ uT`. *Lean:*
`ValDer.isNonrigid_of_mem_unitGroup`.

**Exclusivity.** The hypotheses of (I) and (II) are complementary by definition
(`not_forall_isNonrigid_mem_span_and_transverseNonrigid`). The conclusions exclude each other, for
any `E`: if `Δ = dlog` for a logarithmic derivation of residual rank `≥ 2`, its two units with
independent images are non-rigid, hence units of every compatible `O` by (L4), so no compatible
`O` has unit images spanning a subspace of dimension at most one.
*Lean:* `ValDer.not_residualRankTwo_of_forall_mem_span`,
`not_valuation_and_derivation`.

## 8. The converse

**Proposition.** The `dlog` of every logarithmic derivation of a valuation is alternating (any
field `E`). *Proof.* Let `x + y = 1`. If `x ∈ 𝔪` then `y ∈ 1 + 𝔪` and `dlog(y) = 0`; if `y ∈ 𝔪`,
`dlog(x) = 0`; if `x^{-1} ∈ 𝔪`, then `(−x)^{-1}y = 1 − x^{-1} ∈ 1 + 𝔪` and `dlog(y) = dlog(x)`
(`dlog(−1) = 0`); otherwise `x, y ∈ O^×` and `τ(x) dlog(x) + τ(y) dlog(y) = δ(x + y) = δ(1) = 0`
with `τ(x) ≠ 0`. ∎ *Lean:* `ValDer.isAlternating` (with `principalUnitGroup_or_of_add_eq_one`,
`Main.lean`). The converse for the first alternative (a compatible `O` whose unit images span
a subspace of dimension at most one and `Δ(−1) = 0`) is the converse in the generalized map form,
`isAlternating_of_valuationSubring` (`Main.lean`).

## 9. Uniqueness in case (II)

Let `D = (O, τ, dlog, δ)` be a logarithmic derivation of residual rank `≥ 2`.

**(i)** *Every valuation ring `O′` with `dlog(1 + 𝔪′) = 0` contains `O`.* It suffices to show
`𝔪′ ⊆ 𝔪`. Let `x ∈ 𝔪′`, `x ≠ 0`. Suppose first `dlog(x) ≠ 0`. Then `1 − x ∈ 1 + 𝔪′`, so
`dlog(1 − x) = 0`. If `x^{-1} ∈ 𝔪`, then `1 − x = −x(1 − x^{-1})` gives `dlog(1 − x) = dlog(x) ≠ 0`,
a contradiction; if `x ∈ O^×`, then `δ(1 − x) = −δ(x)` gives
`0 = τ(1 − x) dlog(1 − x) = −τ(x) dlog(x) ≠ 0`, a contradiction. So `x ∈ 𝔪`. If `dlog(x) = 0`, take
a unit `y` of `O` with `dlog(y) ≠ 0`; `y` is non-rigid (§7), hence a unit of `O′` (L4), so `xy ∈ 𝔪′`
with `dlog(xy) ≠ 0`; by the first case `xy ∈ 𝔪`, so `x ∈ 𝔪`. ∎ So `O` is the least compatible
valuation ring, and the compatible valuation rings are the overrings of `O`. *Lean:*
`ValDer.mem_nonunits_of_mem_nonunits`, `ValDer.le_of_forall_principalUnitGroup`.

**(ii)** *`D` is determined by `dlog`.* Let `D′` have residual rank `≥ 2` and the same `dlog`. By
(i) twice, `O = O′`. For `x ∈ O` with `dlog(x) ≠ 0`, `δ(1 − x) = −δ(x)` gives
`(1 − τ(x)) dlog(1 − x) = −τ(x) dlog(x)`; so `τ(x) ≠ 1` and
`dlog(1 − x) = (τ(x)/(τ(x) − 1)) dlog(x)`, and the same with `τ′`; as `s ↦ s/(s − 1)` is injective
on `E ∖ {1}`, `τ(x) = τ′(x)`. For `x ≠ 0` with `dlog(x) = 0`, apply this to `xy` and `y`, `y` a unit
with `dlog(y) ≠ 0`. Then `δ = δ′`. ∎
*Lean:* `ValDer.τ_div_τ_sub_one_smul`, `ValDer.τ_eq_of_dlog_eq`, `ValDer.ext_of_dlog_eq`,
`existsUnique_valDer_of_isAlternating`.

## 10. When does the Key Claim hold?

The *Key Claim* `KeyClaim K Λ` (A. Topaz, arXiv:1208.0583, Claim 11.2; Lean `KeyClaim`,
`Basic.lean`) says: for every alternating `ψ : K^× → Λ²` with `ψ(−1) = 0`, two non-rigid elements
have linearly dependent images. The generalized map form takes it as a hypothesis.

**Criterion.** If `2 ≠ 0` in `Λ`, `KeyClaim K Λ` holds iff no logarithmic derivation of a valuation
of `K` with values in `Λ²` has residual rank `≥ 2`.
*Proof.* `⟸`: an alternating `ψ` with two non-rigid elements with independent images is in case
(II), which produces such a derivation. `⟹`: the `dlog` of such a derivation is alternating (§8)
with `dlog(−1) = 0` (§2), and its two units with independent images are non-rigid (§7). ∎
*Lean:* `keyClaim_iff_forall_not_residualRankTwo`.

**Coefficients algebraic over the prime field.** If `2 ≠ 0` in `Λ` and `Λ` is algebraic over its
prime field, then `KeyClaim K Λ` holds and the generalized map form and Blueprint Theorem 11.4
apply with coefficients `Λ`. Examples include number fields, `ℚ̄`, and `𝔽_ℓ` and `𝔽̄_ℓ` for odd
primes `ℓ`.
*Proof.* Let `(O, τ, dlog, δ)` be a logarithmic derivation with values in a `Λ`-vector space and
`x ∈ O`. If `τ(x)` is a simple root of `f ∈ ℤ[X]`, then `f(x) ∈ 𝔪` (as `τ(f(x)) = f(τ(x)) = 0`),
so `0 = δ(f(x)) = f′(τ(x))δ(x)` (Leibniz rule and additivity), and `δ(x) = 0`. Every `a ∈ Λ`
algebraic over the prime field is a simple root of an integer polynomial: the prime field is
perfect, so the minimal polynomial `p` of `a` is separable, and a non-zero integer multiple of `p`
has integer coefficients. So `δ = 0`, hence `dlog(u) = 0` for every unit `u` (`τ(u) ≠ 0`), and the
residual rank is `0`. ∎
*Lean:* `exists_intPoly_aeval_eq_zero`, `ValDer.δ_eq_zero_of_aeval`,
`ValDer.δ_eq_zero_of_isAlgebraic`, `ValDer.not_residualRankTwo_of_isAlgebraic`,
`keyClaim_of_isAlgebraic`, `exists_valuationSubring_of_isAlternating_of_isAlgebraic`.

**Counterexample.** If `K` has characteristic `0` and contains `s, t` algebraically independent
over `ℚ`, then `KeyClaim K K` fails. *Proof.* Let `d : K → Ω_{K/ℚ}` be the universal derivation.
`ds, dt` are `K`-linearly independent, so there is a `K`-linear `g : Ω_{K/ℚ} → K²` with
`g(ds) = (1, 0)`, `g(dt) = (0, 1)`. Then `δ = g ∘ d` is a derivation of `K`, `(K, id, δ/id, δ)` is
a logarithmic derivation (§2, derivations), and `dlog(s) = (1/s, 0)`, `dlog(t) = (0, 1/t)` are
independent. ∎ For `K = ℚ(s, t)` this is the map `x ↦ (∂_s x/x, ∂_t x/x)`, in case (II) with
`O = K` and `τ = id`. It violates the rank-one conclusion of the map form. *Lean:*
`not_keyClaim_of_algebraicIndependent`, `not_keyClaim_fractionRing_mvPolynomial` (for
`K = ℚ(X₀, X₁)`).

## 11. The Lean proof

The Lean proof follows §3–§10 step by step, with these differences in route.

* **No projective line.** `τ(x)` is represented by a pair `(P(x), Q(x)) ≠ (0, 0)` (`PlaceData.P`,
  `PlaceData.Q`, `PlaceData.P_ne_zero_or_Q_ne_zero`): `P(x) = μ(x)`, `Q(x) = μ(x) − 1` if `x ∉ T`,
  and, if `x ∈ T`, `P(x) = μ(xz₁)(μ(z₁) − 1)`, `Q(x) = (μ(xz₁) − 1)μ(z₁)`, i.e.
  `[P(x) : Q(x)] = t(xz₁)/t(z₁)` with the fixed `z₁`. Every equality of points is cross-multiplied
  (`[a : b] = [c : d]` is `ad = bc`), so each step of §3–§6 is a polynomial identity, proved with
  `linear_combination`; the transitivity of equality of points through a pair `(c, d) ≠ 0` is
  `cross_trans`. `τ(x) = 0` is `P(x) = 0`, `τ(x) = ∞` is `Q(x) = 0`, `G = {P ≠ 0, Q ≠ 0}`
  (`PlaceData.G`), the valuation ring is `O = {Q ≠ 0}` and the place is `τ = P/Q`
  (`PlaceData.valuationSubring`, `PlaceData.τ`, `PlaceData.τFun`). Independence of the choice of
  `z₁` is (∗) for `x ∈ T` (`PlaceData.μ_cross_of_Δ_eq_zero`).
* **(P3)** is used for three lines in (M1) (the proof needs only two).
* **`τ(−1) = −1` from two pairs.** Case (iv) of (B) is proved first, with `τ(−1)` as a parameter
  (`PlaceData.cross_add_aux`); comparing it for `(x, y)` and `(y, x)` gives
  `(P(−1) + Q(−1))(μ(x) − μ(y)) = 0` for transverse `x, y ∈ N`
  (`PlaceData.neg_one_add_mul_sub_eq_zero`), which is applied only to the pairs `(z₁, z₂)` and
  `(z₁, z₁z₂)` (`PlaceData.P_neg_one`).
* **(A).** The case `x, 1 − x ∈ T` is split off as the statement "if `τ(1 − x) ≠ ∞` then
  `τ(x) ≠ ∞` and `τ(x) + τ(1 − x) = 1`" (`PlaceData.one_sub_aux`). The transversality of `xz` and
  `w` uses `μ(r) ≠ 1` for `r = −u/z′`, `u = (1 − x)z`, obtained from (L2) for `(u, 1/z′)` and
  `t(−y) = ∞ ⟺ t(y) = ∞` (`PlaceData.μ_mul_neg_one_eq_one_iff`).
* **Additivity of `δ` directly on `O`.** (R7) is proved as written in §6 (multiplier relation, then
  `map_add_of_leibniz`); no residue field is constructed, and the multiplier relation is stated for
  all `x ∈ O`.
* **Data.** `AltData` (`Multiplier.lean`) is `Δ : K → Ω` with `Δ(0) = 0`, multiplicative on
  `K^×`, `Δ(−1) = 0`, alternating; `AltData.ofIsAlternating` builds it from
  `Additive Kˣ →+ Ω`. `PlaceData` (`Place.lean`) adds `2 ≠ 0` and `z₁, z₂`.

## 12. Index of declarations

All in `MilnorAlgDep/AlternatingPairs/`, namespace `MilnorAlgDep.AlternatingPairs`.

| Step | File | Declarations |
|---|---|---|
| §0 `μ`, `t`, `N` | `Multiplier.lean` | `AltData`, `AltData.μ`, `AltData.t`, `AltData.N`, `AltData.N_iff`, `AltData.ofIsAlternating` |
| (L0) | `Multiplier.lean` | `AltData.isNonrigid_iff` |
| (L1) | `Multiplier.lean` | `AltData.μ_inv`, `AltData.μ_one_sub` |
| (L2) | `Multiplier.lean` | `AltData.Transverse.μ_mul`, `AltData.Transverse.μ_mul_cross` |
| (L3) | `Multiplier.lean` | `AltData.μ_mul_of_Δ_eq_zero` |
| (L4) | `Main.lean` | `IsNonrigid.mem_unitGroup` |
| (P3) | `Place.lean` | `PlaceData.exists_N_notMem_span`, `PlaceData.exists_N_transverse` |
| `τ` | `Place.lean` | `PlaceData.P`, `PlaceData.Q`, `PlaceData.cross_of_Δ_eq_zero_aux` |
| (∗) | `Place.lean` | `PlaceData.μ_cross_of_Δ_eq_zero`, `PlaceData.μ_cross`, `PlaceData.μ_cross'` |
| (L3′) | `Place.lean` | `PlaceData.P_eq_Q` |
| (M1) | `Place.lean` | `PlaceData.cross_mul` |
| (M1′) | `Place.lean` | `PlaceData.cross_inv` |
| `G`, `Z` | `Place.lean` | `PlaceData.G`, `PlaceData.G.mul`, `PlaceData.G.inv`, `PlaceData.neg_one_G` |
| (B) | `Place.lean`, `Multiplier.lean` | `AltData.Transverse.Δ_add_ne_zero`, `PlaceData.cross_add_aux`, `PlaceData.P_neg_one`, `PlaceData.μ_add_eq_zero`, `PlaceData.μ_add_cross_of_μ_eq_zero`, `PlaceData.cross_add`, `PlaceData.t_add` |
| (A) | `Place.lean` | `PlaceData.one_sub_aux`, `PlaceData.cross_one_sub` |
| (R1) | `Place.lean` | `PlaceData.one_sub_of_P_eq_zero` |
| (R2) | `Place.lean` | `PlaceData.P_add_eq_zero` |
| (R3) | `Place.lean` | `PlaceData.G.add_of_P_eq_zero`, `PlaceData.G.add_G`, `PlaceData.Q_add_ne_zero` |
| (R4) | `Place.lean` | `PlaceData.P_mul_eq_zero` |
| (R5) | `Place.lean` | `PlaceData.valuationSubring`, `PlaceData.τ`, `PlaceData.mem_nonunits_iff`, `PlaceData.mem_unitGroup_iff`, `PlaceData.τ_eq_zero_iff` |
| (R6) | `Place.lean` | `PlaceData.Δ_eq_zero_of_mem_principalUnitGroup` |
| (R7) | `Place.lean`, `ValDer.lean` | `PlaceData.τ_sub_one_smul`, `map_add_of_leibniz`, `exists_ringHom_of_isAlternating`, `exists_valDer_of_isAlternating` |
| §1 | `ValDer.lean`, `ValDerUnique.lean` | `forall_isNonrigid_mem_span_or_transverseNonrigid`, `valuation_or_derivation`, `not_valuation_and_derivation`, `isAlternating_iff_valuation_or_valDer`, `existsUnique_valDer_of_isAlternating` |
| §2 | `ValDer.lean`, `ValDerExamples.lean` | `ValDer`, `ValDer.δ_mul`, `ValDer.δ_eq_zero_of_mem_nonunits`, `ValDer.dlog_eq_zero_of_mem_principalUnitGroup`, `ValDer.dlog_neg_one`, `ValDer.ofDerivation`, `ValDer.ofValuation`, `ValDer.ofStepBData`, `ValDer.eq_top_of_forall`, `exists_ringHom_of_stepB` |
| §7 | `Main.lean`, `ValDer.lean` | `exists_valuationSubring_of_forall_isNonrigid_mem_span`, `ValDer.isNonrigid_of_mem_unitGroup`, `ValDer.not_residualRankTwo_of_forall_mem_span`, `not_forall_isNonrigid_mem_span_and_transverseNonrigid` |
| §8 | `ValDer.lean` | `ValDer.isAlternating` |
| §9 | `ValDerUnique.lean` | `ValDer.mem_nonunits_of_mem_nonunits`, `ValDer.le_of_forall_principalUnitGroup`, `ValDer.τ_div_τ_sub_one_smul`, `ValDer.τ_eq_of_dlog_eq`, `ValDer.ext_of_dlog_eq` |
| §10 | `KeyClaimAlgebraic.lean`, `KeyClaimCounterexample.lean` | `keyClaim_iff_forall_not_residualRankTwo`, `exists_intPoly_aeval_eq_zero`, `ValDer.δ_eq_zero_of_aeval`, `ValDer.δ_eq_zero_of_isAlgebraic`, `keyClaim_of_isAlgebraic`, `exists_valuationSubring_of_isAlternating_of_isAlgebraic`, `not_keyClaim_of_algebraicIndependent`, `not_keyClaim_fractionRing_mvPolynomial` |
| §11 | `Place.lean` | `cross_trans`, `div_sub_one_eq_of_cross`, `ne_zero_or_sub_one_ne_zero`, `PlaceData.neg_one_add_mul_sub_eq_zero`, `PlaceData.μ_mul_neg_one_eq_one_iff` |
