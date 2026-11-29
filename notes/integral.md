# Theorem D for the integral Milnor ring

Notes for the files `MilnorAlgDep/Milnor/Integral/*.lean`. Notation: for a field `F`,
`K^M_*(F)` is the integral Milnor ring (`MilnorK F`), `𝒦_*(F) = ℚ ⊗ K^M_*(F)` the rational one
(`MilnorKQ ⊥`), `μ(F)` the group of roots of unity (the torsion subgroup of `F^×`),
`F^×_ℚ = F^× ⊗ ℚ`, and `[x]` the class of `x ∈ F^×` in `F^×_ℚ`; `[x] = 0` iff `x ∈ μ(F)`.

Throughout, `K` and `L` are fields each containing two elements algebraically independent over
the prime field, and `φ : K^M_*(K) → K^M_*(L)` is a *graded* ring isomorphism: `φ` maps
`K^M_n(K)` into `K^M_n(L)` for every `n`. We do not assume that `φ⁻¹` is graded; this follows
(in degree one, which is all we need) from step 0.2 below.

Status: Theorems Z1 and Z2 are formalized. For Question Z3, the counterexample (3.3) is
formalized for an abstract field with a suitable valuation (`MilnorK.exists_twisted_ringEquiv`);
the existence of such a field (for instance `ℚ_p`, `p` odd) and the positive part (3.1, 3.2) are
proved by hand below and **not formalized**. Section 4 (integral Milnor rings relative to a
subgroup of constants, and Theorems T1, T2 without twist) is formalized, except a version of T1 in
characteristic `p`.

## 0. Degree one

**0.1.** `ι : F^× → K^M_1(F)` is an isomorphism of groups. It is onto by definition of the
grading (`K^M_1 = image of ι`). For injectivity, let `D = ℤ ⊕ F^×` be the trivial square-zero
extension (`(m, a)(m', a') = (mm', m a' + m' a)`, written additively in the second factor). The
map `a ↦ (0, a)` satisfies `(0, a)(0, b) = 0`, in particular on Steinberg pairs, so it extends to
a ring homomorphism `Π : K^M_*(F) → D`. The second component `π₁` of `Π` satisfies
`π₁(ι a) = a`. (Lean: `MilnorK.π₁`, `MilnorK.ι_injective`, `MilnorK.grade_one`.)

**0.2.** Let `ψ = π₁ ∘ φ ∘ ι : K^× → L^×`. Since `φ(ι a) ∈ K^M_1(L) = ι(L^×)`,
`φ(ι a) = ι(ψ a)`. `ψ` is injective because `φ` and `ι` are. It is onto: the two ring
homomorphisms `Π_L ∘ φ` and `(id ⊕ ψ) ∘ Π_K` from `K^M_*(K)` to `ℤ ⊕ L^×` agree on the
generators `ι a`, hence are equal; for `b ∈ L^×` and `x = φ⁻¹(ι b)` this gives
`b = π₁(φ x) = ψ(π₁ x)`. So `ψ : K^× → L^×` is a group isomorphism, without using a direct sum
decomposition of `K^M_*`. In particular `ψ(μ(K)) = μ(L)` and `K^×/μ(K) ≅ L^×/μ(L)`.
(Lean: `MilnorK.degOne`, `MilnorK.IsGraded.degOne_bijective`.)

## 1. Theorem Z1 (the direct corollary)

**Theorem Z1.** Let `K^i`, `L^i` be perfect closures. There are a field isomorphism
`τ : K^i → L^i` and `r ∈ ℚ^×` such that the two ring homomorphisms
`K^M_*(K) → 𝒦_*(L^i)`

    K^M_*(K) --φ--> K^M_*(L) --> K^M_*(L^i) --> 𝒦_*(L^i)
    K^M_*(K) --> K^M_*(K^i) --> 𝒦_*(K^i) --τ_*--> 𝒦_*(L^i) --r^deg--> 𝒦_*(L^i)

agree. In degree one: `[ψ(x)] = r · [τ(x)]` in `(L^i)^×_ℚ` for all `x ∈ K^×`.

*Proof.* `Φ = ratEquiv_L ∘ (id_ℚ ⊗ φ) ∘ ratEquiv_K⁻¹ : 𝒦_*(K) → 𝒦_*(L)` is an isomorphism of
`ℚ`-algebras, graded because `ratEquiv` identifies `𝒦_n` with the `ℚ`-span of `1 ⊗ K^M_n`
(`MilnorK.grade_bot_eq_span`). Theorem D applies to `Φ`, and `Φ ∘ toMilnorKQ_K =
toMilnorKQ_L ∘ φ` by construction; finally `MilnorKQ.map f ∘ toMilnorKQ = toMilnorKQ ∘
MilnorK.map f` for every field homomorphism `f`. ∎

(Lean: `MilnorK.integralTheoremD`, `MilnorK.integralTheoremD_degOne`.)

## 2. Theorem Z2 (the sharp form)

Let `p` be the exponential characteristic. Condition

> **(ND)** for every prime `ℓ ≠ p`, the group `L^×/μ(L)` is not `ℓ`-divisible, i.e. there is
> `y ∈ L^×` with `y ∉ μ(L) · (L^×)^ℓ`.

Since `ψ` induces `K^×/μ(K) ≅ L^×/μ(L)`, (ND) for `L` is equivalent to (ND) for `K`. It holds as
soon as `L` has a discrete valuation `v` (surjective onto `ℤ`): if `L^× = μ(L) (L^×)^ℓ` then
`v(L^×) ⊆ ℓℤ`. For instance every field finitely generated over its prime field and of positive
transcendence degree satisfies (ND), and so do `k((t))` and `ℚ_p`. It fails for algebraically
closed fields.

**Theorem Z2.** Under (ND) there are a field isomorphism `τ₀ : K → L`, a sign `ε = ±1` and a
homomorphism `ζ : K^× → μ(L)` such that `ψ(x) = ζ(x) · τ₀(x)^ε` for all `x ∈ K^×`, i.e.
`φ{x} = {ζ(x) τ₀(x)^ε}`. Consequently `φ ⊗ ℚ = ε^deg ∘ (τ₀)_*` on `𝒦_*(K) → 𝒦_*(L)`.

So an isomorphism of integral Milnor rings determines `K` itself (not only `K^i`), and the scalar
of Theorem D is `±1`.

*Proof.* Let `W = (L^i)^×_ℚ` and let `A ⊆ W` be the image of `(L^i)^×`, a subgroup isomorphic to
`(L^i)^×/μ(L^i)`. Take `τ`, `r` from Z1: `[ψ x] = r[τ x]` for `x ∈ K^×`.

*Step 1: `rA ⊆ A` and `r⁻¹A ⊆ A`.* Let `y ∈ (L^i)^×` and write `y = τ(x')`, `x' ∈ (K^i)^×`;
some `x'^{p^k} = x ∈ K^×`. Then `r[y] = p^{-k} r [τ x] = p^{-k}[ψ x] = [(ψ x)^{p^{-k}}] ∈ A`
(the `p^k`-th root exists in the perfect field `L^i`). Similarly, for `y ∈ (L^i)^×` some
`y^{p^k} = ψ(x)` with `x ∈ K^×`, and `r⁻¹[y] = p^{-k}[τ x] ∈ A`.

*Step 2: if `qA ⊆ A` for `q = n/d` in lowest terms, then `d⁻¹A ⊆ A`.* Write `1 = un + vd`; for
`α ∈ A`, `d⁻¹α = u(qα) + vα ∈ A`. Applied to `r` and `r⁻¹`: `A` is divisible by the
denominator and by the absolute value of the numerator of `r`.

*Step 3: if `ℓ⁻¹A ⊆ A` for a prime `ℓ ≠ p`, then `L^×/μ(L)` is `ℓ`-divisible.* Let `y ∈ L^×`.
Then `[y] = ℓ[w]` with `w ∈ (L^i)^×`, and `w₀ = w^{p^k} ∈ L^×` for some `k`. So
`[y^{p^k} w₀^{-ℓ}] = 0`, i.e. `η = y^{p^k} w₀^{-ℓ} ∈ μ(L)`. With `1 = s p^k + tℓ`,
`y = (y^{p^k})^s (y^t)^ℓ = η^s (w₀^s y^t)^ℓ ∈ μ(L) (L^×)^ℓ`.

*Step 4: `r = ±p^m`.* By (ND) and Steps 2, 3, every prime factor of the numerator and of the
denominator of `r` is `p`; so `r = ε p^m`, `ε = ±1`, `m ∈ ℤ` (`m = 0` if `p = 1`). Replace `τ` by
`Frob^m ∘ τ`; since `[Frob^m z] = p^m [z]`, now `[ψ x] = ε[τ x]` for all `x ∈ K^×`.

(This is the supervisor's sketch: writing `r = ε p^m a/b`, Steps 1-2 say `aA = bA = A`, i.e.
`N = aN = bN` for `N = A = Λ_L[1/p]`, and Step 3 is "`N` is `ℓ`-divisible implies `Λ_L` is
`ℓ`-divisible".)

*Step 5: torsion of `L^i`.* `μ(L^i) = μ(L)`: if `ζ ∈ L^i` with `ζ^n = 1`, write `n = p^e n'`
with `p ∤ n'`; then `(ζ^{n'})^{p^e} = 1`, so `ζ^{n'} = 1` (Frobenius is injective). Some
`ζ^{p^k}` lies in `L`, and with `1 = s p^k + t n'`, `ζ = (ζ^{p^k})^s ∈ L`. Likewise
`μ(K^i) = μ(K)`.

*Step 6: `τ` restricts to `τ₀ : K ≅ L`.* For `x ∈ K^×`, `[ψ(x)] = ε[τ x]` means
`ζ_x := ψ(x) τ(x)^{-ε} ∈ μ(L^i) = μ(L)`, so `τ(x)^ε = ψ(x) ζ_x^{-1} ∈ L`, hence `τ(K) ⊆ L`.
Conversely, for `y ∈ L^×` take `x = ψ^{-1}(y)`: `y = ζ_x τ(x)^ε`, and `ζ_x = τ(η)` with
`η ∈ μ(K^i) = μ(K)` (as `τ` is an isomorphism), so `y = τ(η x^ε) ∈ τ(K)`. So `τ` restricts to a
bijection `τ₀ : K → L`.

*Step 7.* `ζ(x) = ψ(x) τ₀(x)^{-ε}` is a homomorphism `K^× → L^×` with values in `μ(L)`
(Step 6), and `ψ(x) = ζ(x) τ₀(x)^ε`. Rationally `[ζ(x)] = 0`, which gives
`φ ⊗ ℚ = ε^deg ∘ (τ₀)_*`. ∎

**Without (ND)** the same proof shows: writing `r = ε p^m a/b` (`a, b ≥ 1` coprime and prime
to `p`), the group `L^×/μ(L)` is `ℓ`-divisible for every prime `ℓ` dividing `ab`.

The sketch in the brief is correct as stated. The only additions: the surjectivity of `ψ`
(step 0.2), which needs an argument since `φ⁻¹` is not assumed graded, and the observation that
(ND) for `K` and for `L` are equivalent.

(Lean: `MilnorK.integralTheoremD_sharp`, `MilnorK.integralTheoremD_sharp_rat`.)

## 3. Question Z3 (the twist): answer

Assume Z2's conclusion. Composing `φ` with `(τ₀^{-1})_*` and, if `ε = -1`, with the graded
automorphism `(-1)^deg` of `K^M_*(K)` (the Steinberg relations are homogeneous of degree 2), we
may assume `L = K`, `τ₀ = id`, `ε = 1`. Then `ψ(x) = χ(x) x` with `χ : K^× → μ(K)` a
homomorphism, and applying `φ` to `{x, 1 - x} = 0` gives, for all `x ≠ 0, 1`,

    (R)   {χ(x), 1-x} + {x, χ(1-x)} + {χ(x), χ(1-x)} = 0   in K^M_2(K).

Bijectivity of `ψ` forces `x ↦ χ(x) x` to be a bijection of `μ(K)` (for instance `χ(-1) = 1`
when `μ(K) = {±1}`).

**Answer: `χ = 1` is not forced in general (counterexample 3.3), but it is forced when `K` has
enough discrete valuations (3.1, 3.2), for instance when `K` is finitely generated over its prime
field.** The positive part is not formalized: it needs the *integral* tame symbol
`K^M_2(K) → k(v)^×` (the project's `Milnor/Tame.lean` only has the rational one, which kills
roots of unity, so it cannot see `χ`). The counterexample is formalized in the following form
(`MilnorK.exists_twisted_ringEquiv`, file `Milnor/Integral/Twist.lean`): if `2 ≠ 0` in `K`, `K`
has an element transcendental over the prime field, `A` is a valuation ring of `K` such that
`1 - x` is a square whenever `v(x) > 0`, and `χ : K^× → {±1}` is a nontrivial character trivial
on `A^×`, then `x ↦ χ(x) x` extends to a graded ring automorphism of `K^M_*(K)` whose degree one
part is not `x ↦ τ(x)^ε` for any `τ ∈ Aut(K)`, `ε = ±1`. Not formalized: that such fields exist
together with the hypotheses of Theorem D (for instance `ℚ_p`, `p` odd, or `ℚ(s)((t))`; this
needs Hensel's lemma and, for `ℚ_p`, a cardinality argument).

This is slightly more general than 3.3 below: `χ` may be any character of the value group
`K^×/A^×` with values `±1`; discreteness of the valuation is not needed, only that `χ` is trivial
on `A^×` (then `χ(1-x) = 1` if `v(x) > 0`, and `χ(1-x) = χ(x)` if `v(x) < 0`, because
`(1-x)/x = -(1 - 1/x)` is a unit). And the non-existence of `τ` is proved without
transcendence when `ε = 1` (`τ(x₀) = -x₀` and `τ(1 + x₀) = ±(1 + x₀)` contradict `2 ≠ 0`); for
`ε = -1` a transcendental `t` would be a root of `X² + (1 + s - s')X + s` with `s, s' = ±1`.

### 3.1. Local vanishing

**Proposition.** Let `χ : K^× → μ(K)` satisfy (R), and let `v` be a discrete valuation of `K`
(value group `ℤ`) whose residue map is injective on `μ(K)`. Then `χ = 1` on `U¹_v = 1 + 𝔪_v`.

*Proof.* Let `∂_v : K^M_2(K) → k(v)^×` be the tame symbol,
`∂_v{a, b} = (-1)^{v(a)v(b)} \overline{a^{v(b)} b^{-v(a)}}` (Milnor, *Algebraic K-theory and
quadratic forms*, Lemma 2.1). Let `v(x) = 1`; then `1 - x` is a unit with residue `1`, and the
roots of unity `χ(x)`, `χ(1-x)` are units. So `∂_v{χ(x), 1-x} = 1`, `∂_v{χ(x), χ(1-x)} = 1`, and
`∂_v{x, χ(1-x)} = \overline{χ(1-x)}^{-1}`. Applying `∂_v` to (R): `\overline{χ(1-x)} = 1`, hence
`χ(1-x) = 1`. Finally `U¹_v` is generated by the elements `1 - x` with `v(x) = 1`: if
`u = 1 + y` with `v(y) = 1`, then `u = 1 - (-y)`; if `v(y) ≥ 2` and `π` is a uniformizer, then
`u = (1 + π) · (1 + (y - π)/(1 + π))` and `v((y - π)/(1 + π)) = 1`. ∎

### 3.2. Global vanishing

**Corollary.** If `K^×` is generated by the groups `U¹_v`, `v` ranging over the discrete
valuations of `K` whose residue map is injective on `μ(K)`, then every `χ` satisfying (R) is
trivial. This holds when `K` is finitely generated, of positive transcendence degree, over some
subfield `k`; in particular for every field finitely generated over its prime field with
transcendence degree `≥ 1`.

*Proof of the second sentence.* Enlarging `k` we may assume `tr.deg(K/k) = 1`; let `k'` be the
algebraic closure of `k` in `K`; it contains `μ(K)`. Let `y ∈ K \ k'`. Then `y` is transcendental
over `k` and `K / k(y)` is finite. The `(y - 1)`-adic valuation of `k(y)` extends to a valuation
`v` of `K` (Chevalley), which is discrete (its value group contains `ℤ` with finite index) and
trivial on `k`, hence on `k'`; so the residue map is injective on `k' ⊇ μ(K)`, and
`v(y - 1) > 0`, i.e. `y ∈ U¹_v`. If `y ∈ k'^×`, pick `z ∈ K \ k'`: `y = (y z^{-1}) z` with both
factors outside `k'`. ∎

**Consequence (integral Theorem D for finitely generated fields).** If `K` and `L` are finitely
generated over their prime fields, of transcendence degree `≥ 2`, every graded ring isomorphism
`K^M_*(K) → K^M_*(L)` is `ε^deg ∘ (τ₀)_*` for a field isomorphism `τ₀ : K → L` and `ε = ±1`
(both unique, by the uniqueness in Theorem A). Such fields satisfy (ND) (they have discrete
valuations), so Z2 applies, and 3.2 kills the twist.

### 3.3. Counterexample

Let `K` be a field with a discrete valuation `v` such that `1 + 𝔪_v ⊆ (K^×)^n`, and
`ζ ∈ μ_n(K)`, `ζ ≠ 1`. For example `K = ℚ_p` with `p` odd, `n = 2`, `ζ = -1` (Hensel), or
`K = k((t))` with `char k ∤ n` and `μ_n ⊆ k`. Put `χ(x) = ζ^{v(x)}` and `ψ(x) = χ(x) x`.

* `ψ` is an automorphism of `K^×`, with inverse `x ↦ ζ^{-v(x)} x` (note `v(ψ x) = v(x)`).
* (R) holds. If `v(x) > 0`: `χ(1-x) = 1` and (R) reads `v(x)·{ζ, 1-x} = 0`, true because
  `1 - x ∈ 1 + 𝔪 ⊆ (K^×)^n` and `{ζ, z^n} = {ζ^n, z} = 0`. If `v(x) < 0`: `v(1-x) = v(x) = -k`
  and, using `{a, a} = {a, -1}`, (R) reads `{ζ^{-k}, -(1-x)/x} = {ζ^{-k}, 1 - 1/x} = 0`, again
  because `1 - 1/x ∈ 1 + 𝔪`. If `v(1-x) > 0`: (R) is antisymmetric under `x ↔ 1-x`. If
  `v(x) = v(1-x) = 0`, all terms vanish.
* Hence `ψ` and `ψ^{-1}` respect the Steinberg relations and extend to mutually inverse graded
  ring automorphisms of `K^M_*(K)`; rationally this automorphism is the identity.
* It is not of the form `ε^deg ∘ τ_*`, `τ ∈ Aut(K)`. Suppose `ψ(x) = τ(x)^ε` for all `x`, and let
  `x` be transcendental over the prime field `F` with `v(x)` not divisible by the order of `ζ`
  (for `k((t))`: `x = t`; for `ℚ_p`: `x = p u` with `u ∈ ℤ_p^×` transcendental). If `ε = 1`,
  then `ζ_y = τ(y)/y ∈ μ(K)` for all `y`, and `τ(1 + x) = 1 + τ(x)` gives
  `(ζ_x - ζ_{1+x}) x = ζ_{1+x} - 1`; as `x` is transcendental over `F(μ(K))`,
  `ζ_x = ζ_{1+x} = 1`, i.e. `τ(x) = x`, contradicting `ψ(x) = ζ^{v(x)} x ≠ x`. If `ε = -1`, then
  `η_y = τ(y) y ∈ μ(K)` and the same computation gives `x² + (1 + η_x - η_{1+x}) x + η_x = 0`,
  so `x` would be algebraic over `F(μ(K))`.
* Such `K` satisfies the hypotheses of Z2: it contains two algebraically independent elements
  (for `ℚ_p` by cardinality; for `k((t))` with `k = ℚ(s)` take `s, t`) and (ND) holds by the
  discrete valuation.

So for Henselian discretely valued fields whose residue characteristic does not divide `n` (then
Hensel's lemma gives `1 + 𝔪_v ⊆ (K^×)^n`; for instance `n = 2`, `ζ = -1` and residue
characteristic `≠ 2`) the integral Milnor ring has strictly more graded automorphisms than
`Aut(K) × {±1}`, which is invisible in `𝒦_*`. The restriction on the residue characteristic is
needed: for `ℚ_2` the twist by `(-1)^v` is not Steinberg-compatible, since it sends
`{2, -1} = {2, 1 - 2} = 0` to `{-2, -1}`, whose Hilbert symbol `(-2, -1)_2` is `-1`. The
hypothesis of 3.1 that the valuations be discrete *and numerous* is essential: in 3.3, `χ` is
trivial on `U¹_v` (as 3.1 says) but `K^×` is not generated by such groups.

## 4. Relative integral Milnor rings

Files `MilnorAlgDep/Milnor/Integral/Relative/*.lean`, all formalized, no `sorry`. Not in the
blueprint.

**4.0. The ring.** For a subgroup `H ≤ L^×` let `K^M_*(L/H)` (`MilnorKRel H`) be the tensor
algebra over `ℤ` of `L^×/H` modulo the two-sided ideal generated by `[a] ⊗ [b]`, `a + b = 1`. It
is the Milnor ring of the quotient hyperfield `L/H`. Lean (`Relative/Defs.lean`,
`Relative/Comparison.lean`):

* `K^M_*(L) → K^M_*(L/H)` is onto, with kernel the ideal generated by the symbols `{h}`, `h ∈ H`
  (`MilnorKRel.ker_toRel`); `K^M_*(L/⊥) ≅ K^M_*(L)` (`MilnorKRel.botEquiv`).
* `ℚ ⊗ K^M_*(L/H) ≅ MilnorKQ H` (`MilnorKRel.ratEquiv`); so a ring homomorphism
  `φ : K^M_*(K/H₀) → K^M_*(L/H)` has a rationalization `MilnorKQ H₀ → MilnorKQ H`
  (`MilnorKRel.ratHom`, `ratAlgEquiv`), graded with degree one part `ℚ ⊗ φ₁` if `φ` is graded.
* If `H ≤ H'` and `H'/H` is torsion, `MilnorKQ H ≅ MilnorKQ H'` (`MilnorKQ.projEquiv`); in
  particular `𝒦_*(L) ≅ MilnorKQ μ(L)` (`MilnorKQ.torsionEquiv`).
* Degree one exactly as in 0.1, 0.2, with `ℤ ⊕ L^×/H`: `ι : L^×/H → K^M_1(L/H)` is an
  isomorphism and the degree one part of a graded ring isomorphism is a group isomorphism
  `K^×/H₀ ≅ L^×/H` (`MilnorKRel.degOneEquiv`). `τ_*`, `(-1)^deg` as for `K^M_*`.

**4.1. Lattice lemma.** Let `A ⊆ V = (L^×/H) ⊗ ℚ` be the image of `L^×`.

(a) If `L^×/H` is torsion-free, a graded homomorphism `K^M_*(K/H₀) → K^M_*(L/H)` is determined by
its rationalization: the degree one parts agree in `V`, and `L^×/H ↪ V`
(`MilnorKRel.eq_of_ratHom_eq`).

(b) Let `ψ : K^×/H₀ → L^×/H` be surjective (no homomorphism property needed), `τ : K → L` a
surjective field homomorphism and `r ∈ ℚ` with `[ψ x] = r [τ x]` in `V` for all `x`. If `A` is not
`ℓ`-divisible for any prime `ℓ`, then `r = ±1` (`MilnorKRel.eq_one_or_eq_neg_one_of_ofQuot_eq_smul`).
*Proof.* `r ≠ 0`, since otherwise `A = 0`. `rA ⊆ A` (as `τ` is onto) and `r⁻¹A ⊆ A` (as `ψ` is
onto); by Step 2 of Z2, `A` is divisible by the denominator and by the numerator of `r`, so both
are `1` (`AddSubgroup.eq_one_or_eq_neg_one_of_smul_mem`). ∎

(c) The non-divisibility holds as soon as a surjective homomorphism `v : L^× → ℤ` kills `H`: with
`v(y) = 1`, `[y] = ℓ[z]` gives `y^n z^{-ℓ n} ∈ H`, so `n(1 - ℓ v(z)) = 0`
(`MilnorKRel.exists_forall_cls_ne_nsmul_of_surjective`).

**4.2. Uniqueness.** If `H ⊆ F` for a subfield `F ⊆ L` (here `F = l`, resp. `F` the algebraic
closure of the prime field, which contains `μ(L)`) and `τ(t)`, `τ'(t')` are transcendental over
`F`, then `τ_* = τ'_*` on `K^M_*(K/H₀)` forces `τ = τ'`, and `τ_* ≠ (-1)^deg ∘ τ'_*`
(`MilnorKRel.eq_of_eq_mapEquiv_or`). *Proof.* `τ x = c_x τ' x` with `c_x ∈ F`; comparing with
`τ(x + 1) = c_{x+1} τ'(x + 1)` gives `(c_x - c_{x+1}) τ' x = c_{x+1} - 1`, so `c_x = c_{x+1} = 1`
when `τ' x ∉ F`, and `x = (x + t) - t` handles `τ' x ∈ F` (`RingHom.eq_of_forall_div_mem`). In the
mixed case `τ x τ' x = c_x ∈ F`, and the same comparison gives
`u² + (1 + c_t - c_{t+1}) u + c_t = 0` for `u = τ' t`, contradicting transcendence
(`RingHom.false_of_forall_mul_mem`). ∎

**4.3. Theorem T1 (integral Theorem B relative to the constants).** Let `K`, `L` have
characteristic `0`, `k ⊆ K`, `l ⊆ L` relatively algebraically closed, `L` with two elements
algebraically independent over `l`, and `L^×/l^×` not `ℓ`-divisible for any prime `ℓ`. Then every
graded ring isomorphism `φ : K^M_*(K/k^×) → K^M_*(L/l^×)` is `τ₀_*` or `(-1)^deg ∘ τ₀_*` for a
unique field isomorphism `τ₀ : K → L` with `τ₀(k) = l` (`MilnorKRel.integralTheoremB`,
`integralTheoremB_unique`).

*Proof.* Let `Φ` be the rationalization, a graded isomorphism `𝒦_*(K|k) → 𝒦_*(L|l)`. (A3) for
`Φ`: `Φ₁` is onto, so `Φ₁[xᵢ] = Nᵢ[yᵢ]` for `y₀, y₁` independent over `l` and suitable `xᵢ`,
`Nᵢ ≥ 1`; (A4) is empty in characteristic `0`. Theorem B: `Φ = r^deg ∘ τ_*` with `τ⁻¹(l) = k`.
Then `r[τ xᵢ] = Nᵢ[yᵢ]`, so `τ x₀, τ x₁` are independent over `l`, hence `x₀, x₁` over `k`
(`τ(k) ⊆ l`): this is (A3) for `Φ⁻¹`, and Theorem B gives `Φ⁻¹ = s^deg ∘ σ_*`. Now
`(sr)^deg ∘ (στ)_* = id`, so `στ = id` by the uniqueness in Theorem B, and likewise `τσ = id`;
`τ = τ₀` is an isomorphism. The lattice lemma (b) gives `r = ±1`; `L^×/l^×` is torsion-free, so
`φ₁[x] = [τ₀ x]^{±1}`. ∎

The second pair of independent elements (in `K`) is not a hypothesis: it is transported from `L`
by `τ`. Characteristic `0` is used because Theorem B needs `L` perfect. **Open:** a version in
characteristic `p` (through perfect closures, as for Z2; the subfields `k`, `l` would have to be
replaced by their perfect closures inside `K^i`, `L^i`). The general theorem G3 of
`notes/general-constants.md` gives it when `k` and `l` are perfect, and contains T1 and T2 below
as special cases.

**4.4. Theorem T2 (integral Theorem D modulo roots of unity).** Under the hypotheses of Z2 (`K`,
`L` with two elements algebraically independent over the prime field, (ND)), every graded ring
isomorphism `φ : K^M_*(K/μ(K)) → K^M_*(L/μ(L))` is `τ₀_*` or `(-1)^deg ∘ τ₀_*` for a unique field
isomorphism `τ₀ : K → L`, in every characteristic (`MilnorKRel.integralTheoremD`,
`integralTheoremD_unique`).

*Proof.* The rationalization of `φ`, composed with `𝒦_*(-) ≅ MilnorKQ μ(-)`, is a graded
isomorphism `Φ : 𝒦_*(K) → 𝒦_*(L)` with `Φ₁[x] = [ψ x]`, `ψ x ∈ L^×` a representative of
`φ₁[x] ∈ L^×/μ(L)`. Theorem D gives `τ : K^i ≅ L^i`, `r` with `[ψ x] = r[τ x]` in `(L^i)^× ⊗ ℚ`.
Steps 1-6 of Z2 never use that `ψ` is a homomorphism, and use its surjectivity only modulo
roots of unity: in Step 1 (`r⁻¹A ⊆ A`) a preimage of `[y]` suffices, and in Step 6 a preimage `x`
of `y` modulo `μ(L)` gives `y = τ(η x^ε)` with `η ∈ μ(K)` as before (the root of unity
`ψ(x)/y` is absorbed in `η`). So `r = ±p^m`, and after a Frobenius twist `τ` restricts to
`τ₀ : K ≅ L` with `ψ x / τ₀(x)^ε ∈ μ(L)`, i.e. `φ₁[x] = [τ₀ x]^ε`. ∎

(Lean: the general forms `IntegralSharp.*_of_relFun` in `Sharp.lean`; the old statements there
are unchanged and now corollaries.) Compared with Z2, dividing by `μ` removes the twist `ζ`, which
on `K^M_*(K)` itself cannot be removed (3.3).

**4.5. Function fields with constants preserved** (`Kronecker/Integral/FunctionField/
MapConstants.lean`). For function fields of one variable `F / k`, `F' / k'` over arbitrary fields
of characteristic `0`, a graded ring isomorphism `K^M_*(F) → K^M_*(F')` whose degree one part maps
the elements algebraic over `k` onto those algebraic over `k'` is `τ_*` or `(-1)^deg ∘ τ_*` for a
unique `τ` (`MilnorK.exists_eq_mapEquiv_functionField_of_isAlgebraic_iff`,
`existsUnique_…`): Theorem 9.4 with (T1) for the curve data of the algebraic closures of `k`, `k'`
in `F`, `F'`.
