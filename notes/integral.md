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
the existence of such a field (for instance `ℚ_p`, `p` odd) is proved by hand below and **not
formalized**. The positive part is formalized in the sharper form of Section 5 (two discrete
valuations suffice), with its consequences for function fields of one variable over arbitrary
constant fields and for fields finitely generated over `ℚ`; the generation statement of 3.2 (by
all discrete valuations) is not formalized as such. Section 4 (integral Milnor rings relative to a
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
field.** The positive part needs the *integral* tame symbol `K^M_2(K) → k(v)^×` (the
project's `Milnor/Tame.lean` only has the rational one, which kills roots of unity, so it cannot
see `χ`); it is formalized in the sharper form of Section 5, with the integral tame symbol
`MilnorK.tameSymbol` of `Kronecker/Integral/Milnor.lean`. The counterexample is formalized in
the following form (`MilnorK.exists_twisted_ringEquiv`, file `Milnor/Integral/Twist.lean`): if
`2 ≠ 0` in `K`, `K` has an element transcendental over the prime field, `A` is a valuation ring
of `K` such that `1 - x` is a square whenever `v(x) > 0`, and `χ : K^× → {±1}` is a nontrivial
character trivial on `A^×`, then `x ↦ χ(x) x` extends to a graded ring automorphism of
`K^M_*(K)` whose degree one part is not `x ↦ τ(x)^ε` for any `τ ∈ Aut(K)`, `ε = ±1`. Not
formalized: that such fields exist together with the hypotheses of Theorem D (for instance
`ℚ_p`, `p` odd, or `ℚ(s)((t))`; this needs Hensel's lemma and, for `ℚ_p`, a cardinality
argument).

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

In characteristic `0` the proof transports the independent pair from `L` to `K` via `τ`.
Characteristic `0` is used because Theorem B needs `L` perfect. In characteristic `p`,
`MilnorKRel.integralTheoremB_of_perfect` assumes perfect relatively algebraically closed
subfields `k ⊆ K` and `l ⊆ L`, two elements of `K` algebraically independent over `k`, two of
`L` algebraically independent over `l`, and that `Lˣ/lˣ` is not `ℓ`-divisible for any prime
`ℓ ≠ p`. It gives a field isomorphism `τ₀ : K ≅ L` with `τ₀(k) = l` such that
`φ = τ₀_*` or `φ = (-1)^deg ∘ τ₀_*`. The case of imperfect constants in characteristic `p`
remains open. The general theorem G3 of `notes/general-constants.md` also contains T1 and T2 as
special cases.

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

## 5. Vanishing of twists

Files `MilnorAlgDep/Milnor/Integral/NoTwist.lean` (V1–V3),
`MilnorAlgDep/Kronecker/Integral/FunctionField/General.lean` (F, P) and
`MilnorAlgDep/Kronecker/Integral/FinitelyGenerated.lean` (G), all formalized, no `sorry`. Not in
the blueprint: they extend Blueprint Theorem 9.3 and answer the twist question of Blueprint
Remark 9.30 for the function fields of one variable among the fields of Remark 9.29 (3), (4):
constants not algebraic over the prime field (Theorems P, F).

A homomorphism `ψ : K^× → L^×` is *Steinberg-compatible* if `{ψ x, ψ y} = 0` in `K^M_2(L)` whenever
`x + y = 1` (`MilnorK.IsSteinberg`); these are exactly the degree one parts of graded ring
homomorphisms `K^M_*(K) → K^M_*(L)` (`MilnorK.lift`, `MilnorK.isSteinberg_degOne`). A *twist* of
`K` is a Steinberg-compatible `ψ : K^× → K^×` with `ψ(x)/x` of finite order for every `x`, i.e.
`ψ(x) = ζ(x) x` with `ζ : K^× → μ(K)` satisfying (R) of Section 3. For a valuation `v` let
`U¹_v = 1 + 𝔪_v` (`MilnorK.principalUnits`). A *discrete valuation* is a surjective valuation
`v : K → ℤᵐ⁰`; a uniformizer is an element with `v(π) = exp(-1)`.

**5.0. Roots of unity and principal units.** (a) An element of finite order has valuation `1`
(the value group is torsion-free). (b) Let `η ≠ 1` have order `n` and `v(η - 1) < 1`. Then
`0 = Σ_{i<n} η^i` (`η` is a primitive `n`-th root of unity, `n > 1`), while each `η^i ∈ U¹_v`, so
`v(Σ_{i<n} (η^i - 1)) < 1`, i.e. `v(n) < 1`. The order of a root of unity is prime to the
characteristic, so `n ≠ 0` in `K`. Hence: *if `v(n) = 1` for every integer `n` that is non-zero in
`K`, no root of unity `η ≠ 1` is a principal unit of `v`*
(`MilnorK.eq_one_of_isOfFinOrder_of_valuation_sub_one_lt_one`). This holds for every valuation
trivial on a subfield `k` (integers non-zero in `K` lie in `k^×`), in particular at every place of
a function field `F / k`, in every characteristic
(`Kronecker.FunctionFieldCurve.eq_one_of_isOfFinOrder`).

**Theorem V1 (local vanishing).** Let `v` be a discrete valuation of `K` such that no root of
unity `η ≠ 1` of `K` lies in `U¹_v`, and let `ψ` be a twist of `K`. Then `ψ(u) = u` for every
`u ∈ U¹_v` (`MilnorK.map_eq_self_of_mem_principalUnits`).

*Proof.* Write `ζ(z) = ψ(z)/z`; by 5.0 (a), `v(ζ(z)) = 1`. Let `v(x) = exp(-1)` and `y = 1 - x`;
then `v(y) = 1`, `y ∈ U¹_v`, `ord_v ψ(x) = ord_v x = 1` and `ord_v ψ(y) = 0`. Since
`{ψ x, ψ y} = 0`, the tame symbol `∂_v` (`MilnorK.tameSymbol`, from Tau Ceti's
`Valuation.tameSymbol`) shows that the tame unit `(-1)^{1·0} ψ(x)^0 ψ(y)^{-1} = ψ(y)^{-1}` lies in
`U¹_v` (`MilnorK.v_tameUnit_sub_one_lt_one_of_symbol_eq_zero`). As `y ∈ U¹_v`,
`ζ(y)^{-1} = y ψ(y)^{-1}` is a root of unity in `U¹_v`, so `ζ(y) = 1`: `ψ(1 + z) = 1 + z` whenever
`v(z) = exp(-1)` (`MilnorK.map_eq_self_of_valuation_eq`). Every `u = 1 + y ∈ U¹_v` is a product of
such elements: if `y = 0` there is nothing to do; if `v(y) = exp(-1)`, `u` is one of them;
otherwise `v(y) < exp(-1)` (no value lies strictly between `exp(-1)` and `1`) and, for a
uniformizer `π`, `u = (1 + π)(1 + (y - π)/(1 + π))` with `v((y - π)/(1 + π)) = v(π) = exp(-1)`. ∎

**Theorem V2 (two valuations).** Let `v₁`, `v₂` be discrete valuations of `K` with different
valuation rings, each as in V1. Then every twist of `K` is the identity
(`MilnorK.eq_id_of_valuationSubring_ne`).

*Proof.* (i) *There is `a` with `v₁(a) < 1 < v₂(a)`* (`MilnorK.exists_valuation_lt_one_lt`). The
valuation rings `O₁`, `O₂` are incomparable: if `O₁ ⊊ O₂`, pick `b ∈ O₂ ∖ O₁`; then
`v₁(b^{-1}) < 1`, so for every `x` and `N` large, `v₁(b^{-N} x) < 1` (the values lie in `ℤᵐ⁰`),
whence `b^{-N} x ∈ O₁ ⊆ O₂` and `x = b^N · b^{-N} x ∈ O₂`; so `O₂ = K`, contradicting the
surjectivity of `v₂` (`MilnorK.valuationSubring_eq_of_le`). Take `b ∈ O₁ ∖ O₂`, `c ∈ O₂ ∖ O₁`
and `a = b/c`.
(ii) *`K^× = U¹_{v₁} · U¹_{v₂}`* (`MilnorK.exists_mem_principalUnits_div_mem`). Let `x ∈ K^×`. For
`n ≥ 1` large, `v₁(a^n (x - 1)) < 1` and `v₂(a^{-n} (1 - x)/x) < 1`. Put
`y = (1 + a^n x)/(1 + a^n)`. Then `v₁(1 + a^n) = 1` and `y - 1 = a^n (x - 1)/(1 + a^n)`, so
`y ∈ U¹_{v₁}`; and `v₂(1 + a^{-n}) = 1` and `y/x - 1 = a^{-n} ((1 - x)/x) / (1 + a^{-n})`, so
`y/x ∈ U¹_{v₂}`, hence `x/y ∈ U¹_{v₂}`.
(iii) By V1 for `v₁` and for `v₂`, `ψ(x) = ψ(y) ψ(x/y) = y · x/y = x`. ∎

No general approximation theorem is used; (ii) is the case needed here. With `a` given, the
hypothesis on the valuation rings can be dropped (`MilnorK.eq_id_of_valuation_lt_one_lt`).

**Theorem V3 (no twist).** Let `K`, `L` each contain two elements algebraically independent over
the prime field, and let `K` have two discrete valuations as in V2. Then every graded ring
isomorphism `φ : K^M_*(K) → K^M_*(L)` is `τ_*` or `(-1)^deg ∘ τ_*` for a unique field isomorphism
`τ : K → L`, and only one of the two cases occurs
(`MilnorK.exists_eq_mapEquiv_of_valuationSubring_ne`,
`MilnorK.existsUnique_eq_mapEquiv_of_valuationSubring_ne`).

*Proof.* *(ND) for `L`.* For a prime `ℓ` and a uniformizer `π` of `v₁`, `π ∉ μ(K)(K^×)^ℓ`: from
`π = η z^ℓ` with `η` of finite order, `exp(-1) = v₁(z)^ℓ`, i.e. `-1 = ℓ · log v₁(z)`
(`MilnorK.exists_forall_not_isOfFinOrder_div_pow`). As noted in Section 2, the degree one part
`ψ : K^× ≅ L^×` (0.2) transports this to `L`: if `ψ(π) = η' w^ℓ`, then
`π = ψ^{-1}(η') ψ^{-1}(w)^ℓ` (`MilnorK.exists_forall_not_isOfFinOrder_div_pow_of_mulEquiv`). So
no hypothesis on `L` beyond the two independent elements is needed.
*No twist.* By Z2, `φ{x} = {ζ(x) τ₀(x)^ε}`. Put `θ = τ₀^{-1} ∘ ζ` and `ψ'(x) = θ(x)^ε x`; then
`ψ'(x)/x = θ(x)^ε` has finite order, and `ψ'(x) = (θ(x) x^ε)^ε` since `ε² = 1`. Applying
`(τ₀^{-1})_*` to `φ{x, y} = 0` (`x + y = 1`) gives `{θ(x) x^ε, θ(y) y^ε} = 0`, hence
`{ψ' x, ψ' y} = ε² {θ(x) x^ε, θ(y) y^ε} = 0`. So `ψ'` is a twist of `K`, and `ψ' = id` by V2:
`θ(x)^ε = 1`, `ζ = 1`, `φ{x} = {τ₀(x)^ε}`, which is `φ = τ₀_*` (`ε = 1`) or
`φ = (-1)^deg ∘ τ₀_*` (`ε = -1`) (`MilnorK.exists_eq_mapEquiv_of_forall_eq_id`; this abstract form
only assumes (ND) for `L` and that `K` has no twist).
*Uniqueness, in every characteristic.* `τ_* = τ'_*` gives `τ = τ'` by evaluating on `{x}`. If
`τ_* = (-1)^deg ∘ τ'_*`, then `τ(x) τ'(x) = 1` for all `x ≠ 0`; with `t` transcendental over the
prime field (it exists by hypothesis), `x = t` and `x = 1 + t` give `u s = 1` and
`(1 + u)(1 + s) = 1` for `u = τ(t)`, `s = τ'(t)`, so
`s² + s + 1 = s ((1 + u)(1 + s) - 1) - (s + 1)(u s - 1) = 0`: `τ'(t)`, hence `t`, would be
algebraic over the prime field (`MilnorK.mapEquiv_ne_trans_negDeg_of_transcendental`). In
characteristic `0`, `MilnorK.mapEquiv_ne_trans_negDeg` (`τ(2) = 2 ≠ 1/2`) already sufficed. ∎

**Theorem P (function fields, constants not algebraic over the prime field).** Let `F / k`,
`F' / k'` be algebraic function fields of one variable (Tau Ceti's `IsFunctionField`) such that
neither `k` nor `k'` is algebraic over its prime field (`ℚ` or `𝔽_p`). Every graded ring
isomorphism `K^M_*(F) → K^M_*(F')` is `τ_*` or `(-1)^deg ∘ τ_*` for a unique field isomorphism
`τ`, in every characteristic (`MilnorK.exists_eq_mapEquiv_functionField_of_not_isAlgebraic`,
`existsUnique_…`, `MilnorK.nonempty_ringEquiv_functionField_iff_of_not_isAlgebraic`).

*Proof.* *Two independent elements.* Let `c ∈ k` be transcendental over the prime field `P_k` of
`k` and `s ∈ F` transcendental over `k`. Then `(s, c)` is algebraically independent over `P_k`
(Mathlib's `AlgebraicIndependent.sumElim_comp` for the tower `P_k ⊆ k ⊆ F`), hence over the prime
field of `F`, which is the image of `P_k`
(`Kronecker.FunctionFieldCurve.exists_algebraicIndependent_bot`). The same for `F'`.
*No twist* (`MilnorK.eq_id_functionField`, any constant field, any characteristic). Let `s ∈ F`
be transcendental over `k`; it has a zero `P` and a pole `Q` (Tau Ceti's `Place.exists_ord_pos`,
`Place.exists_ord_neg`), so `v_P(s) < 1 < v_Q(s)`. Places are discrete valuations trivial on `k`,
so 5.0 applies to both, and V2 (in the form with `a = s`) shows that `F` has no twist.
*(ND)* from any place of `F / k`, transported to `F'` as in V3. Then V3 in its abstract form. ∎

**Theorem F (function fields in characteristic `0`, arbitrary constants).** Let `k`, `k'` be fields
of characteristic `0` and `F / k`, `F' / k'` algebraic function fields of one variable. Every graded
ring isomorphism `φ : K^M_*(F) → K^M_*(F')` is `τ_*` or `(-1)^deg ∘ τ_*` for a unique field
isomorphism `τ : F → F'` (`MilnorK.exists_eq_mapEquiv_functionField_of_charZero`,
`existsUnique_…`, `isGraded_iff_…`), and `K^M_*(F) ≅ K^M_*(F')` as graded rings if and only if
`F ≅ F'` (`MilnorK.nonempty_ringEquiv_functionField_iff_of_charZero`). This is Blueprint
Theorem 9.3 without the hypothesis that `k` is algebraic over `ℚ`.

*Proof.* If `k` is algebraic over `ℚ`: Blueprint Theorem 9.3
(`MilnorK.exists_eq_mapEquiv_functionField'`). If `k'` is algebraic over `ℚ`: the same theorem for
`φ^{-1}` (graded by `MilnorK.IsGraded.symm`) gives `φ^{-1} = σ_*` or `(-1)^deg ∘ σ_*`, so
`φ = (σ^{-1})_*` or `(-1)^deg ∘ (σ^{-1})_*` (`MilnorK.eq_mapEquiv_or_of_symm`). Otherwise neither
`k` nor `k'` is algebraic over `ℚ`, which in characteristic `0` is the prime field: Theorem P. ∎

**Theorem G (fields finitely generated over `ℚ`).** Let `K`, `L` be fields finitely generated over
`ℚ` (`Algebra.EssFiniteType ℚ`), neither of them algebraic over `ℚ`. Every graded ring isomorphism
`K^M_*(K) → K^M_*(L)` is `τ_*` or `(-1)^deg ∘ τ_*` for a unique field isomorphism `τ`
(`MilnorK.exists_eq_mapEquiv_of_essFiniteType`, `existsUnique_…`,
`MilnorK.nonempty_ringEquiv_iff_of_essFiniteType`).

*Proof.* `K` is a function field of one variable over a subfield
(`Kronecker.exists_isFunctionField_of_essFiniteType`): let `s` be a finite transcendence basis of
`K / ℚ` (Mathlib's `exists_finset_isTranscendenceBasis`), non-empty as `K` is not algebraic, let
`x ∈ s` and `k = ℚ(s ∖ {x})`. Then `x` is transcendental over `k`, so `trdeg(K/k) ≥ 1`;
`trdeg(k/ℚ) ≥ |s| - 1`; and `trdeg(k/ℚ) + trdeg(K/k) = trdeg(K/ℚ) = |s|`. So `trdeg(K/k) = 1`, and
`K / k` is finitely generated, hence a function field of one variable (Tau Ceti's
`isFunctionField_iff_trdeg_eq_one`). The same for `L`, and Theorem F applies. ∎

**Remarks.** (1) For `K` of transcendence degree `1` over `ℚ`, `k = ℚ` and Theorem G is a case of
Blueprint Theorem 9.3; in transcendence degree `≥ 2` it is the characteristic-0 case of the
consequence stated after 3.2 (with transcendence degree `≥ 1` for both fields); in characteristic
`p` it would follow from Theorem P and the analogous reduction over `𝔽_p`, which is not
formalized. (2) Theorem P covers, for instance, function fields of curves over `𝔽_p(t)` or over an
algebraic closure of `𝔽_p(t)`; when `k` is algebraic over `𝔽_p`, for instance a finite field, `F`
has no two elements algebraically independent over the prime field, and nothing is proved here.
(3) V2 uses only two valuations, while the argument of 3.2 uses all of them; a single discrete
valuation does not suffice (3.3). (4) The valuations of V2 must be discrete. Let `K` be
algebraically closed. For `ζ ∈ μ_n(K)` and `a ∈ K^×`, write `a = b^n`: then
`{ζ, a} = n{ζ, b} = {ζ^n, b} = 0`. So every symbol with an entry in `μ(K)` vanishes, and for every
homomorphism `χ : K^× → μ(K)`, `{χ(x) x, χ(y) y} = {x, y}`: `x ↦ χ(x) x` is a twist. If `K` has
positive transcendence degree, `K^×/μ(K)` is a non-zero `ℚ`-vector space and `μ(K)` is divisible,
so there are non-trivial such `χ` with `χ(μ(K)) = 1`; the twist is then bijective, with inverse
`x ↦ χ(x)^{-1} x`. Such `K` has many rank-one valuations whose residue map is injective on `μ(K)`
(for `K` an algebraic closure of `ℚ(t)`, the extensions of the `t`-adic valuation, with residue
field `\overline{ℚ}`), but none of them is discrete (the value groups are divisible).

## 6. Integral reconstruction of curves modulo torsion

Let `K / k` and `L / l` be function fields of one variable over characteristic-zero fields
algebraic over `ℚ`. Let `H ≤ Kˣ` and `H' ≤ Lˣ` be subgroups of the roots of unity. Every graded
ring isomorphism `φ : MilnorKRel H ≃+* MilnorKRel H'` is induced by a field isomorphism
`τ : K ≃+* L` carrying `H` onto `H'`, possibly followed by multiplication by `(-1)^n` in degree
`n`. The field isomorphism and the sign are unique. The declarations in
[`Kronecker/Integral/Relative/Main.lean`](../MilnorAlgDep/Kronecker/Integral/Relative/Main.lean)
are `MilnorKRel.exists_eq_mapEquiv_functionField_of_torsion` and
`MilnorKRel.existsUnique_eq_mapEquiv_functionField_of_torsion`. Taking both subgroups to be all
roots of unity gives `MilnorKRel.existsUnique_eq_mapEquiv_functionField_mod_torsion`.

1. **Rationalization.** The projections from the absolute rational Milnor rings to the rational
   rings modulo `H` and `H'` are graded isomorphisms because the subgroups are torsion
   (`MilnorKQ.projEquiv`). Via these projections, `MilnorKRel.ratAlgEquiv φ` gives an absolute
   rational isomorphism. The [rational theorem for curves](rational-curves.md) writes it as
   `r^deg ∘ τ_*`. In degree one this identifies the rationalized image of `[x]` under `φ` with
   `r [τ(x)]`.
2. **The integral lattice.** The order at any place of `L / l` is a surjective homomorphism
   `Lˣ → ℤ` vanishing on `H'`. By
   `exists_forall_cls_ne_nsmul_of_surjective`, the image of `Lˣ/H'` in its rationalization is
   not divisible by any prime. The lattice lemma
   `eq_one_or_eq_neg_one_of_ofQuot_eq_smul` then gives `r = ±1`. In the negative case,
   postcompose with `negDeg H'` so the rationalized degree-one map has scale `1`.
3. **The twist modulo `H'`.** Precompose the resulting degree-one map with the map on units
   induced by `τ⁻¹` and with projection onto the source quotient. This gives a homomorphism
   `ψ : Lˣ → Lˣ/H'` that preserves Steinberg relations. If `b` represents `ψ(a)`, the
   rationalized class of `b/a` vanishes, so some positive power of `b/a` lies in `H'`.
   Since `H'` is torsion, `b/a` is a root of unity.
4. **Two places remove the twist.** The relative tame symbol `MilnorKRel.tameSymbol` takes
   values in the residue units modulo the image of `H'`. It descends because pairing with
   an element of `H'` in either slot gives a power of its residue. If `w - 1` has order one
   at a place, the symbol of the images of `w, 1-w` vanishes by Steinberg. Its tame value is
   the residue of a representative `b` of `ψ(w)`, so this residue belongs to the image of
   `H'`. The residue of `w` is one, and reduction at a curve place is injective on roots of
   unity. Thus `b/w ∈ H'`. Units of this form generate the principal units at the place.
   A zero and pole of a transcendental element give two places whose principal units
   generate `Lˣ`, by `MilnorK.exists_mem_principalUnits_div_mem`. It follows that `ψ` is
   the quotient map (`MilnorKRel.eq_mk_of_isSteinberg_functionField`).
5. **Subgroups and uniqueness.** The degree-one isomorphism now takes `[x]` to `[τ(x)]` in
   the positive orientation. Comparing the kernels of the maps on representatives gives
   `τ⁻¹(H') = H`. Generation in degree one gives the ring equality. The subfield of
   elements of `L` algebraic over `l` contains all roots of unity, and `L` has an element
   transcendental over that subfield. The uniqueness lemmas `MilnorKRel.eq_of_mapEquiv_eq`
   and `MilnorKRel.mapEquiv_ne_trans_negDeg` therefore determine `τ` and exclude mixed signs.
