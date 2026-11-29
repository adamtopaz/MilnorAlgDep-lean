# Milnor rings modulo an arbitrary subgroup of constants

Theorems G1–G3 are formalized in `MilnorAlgDep/Milnor/General/` and appear in blueprint
§11.3. The counterexample in G1 is a written example. The last paragraph of G3 is an
unformalized sketch. Theorems B, C and D are the two extreme cases of dividing out all
constants (`MilnorKQ (constUnits k K)`) or the trivial subgroup (`MilnorKQ ⊥`).

Notation. For a field `F` and `H ≤ F^×`: `VOf H = (F^×/H) ⊗ ℚ`, `[x]` the class of `x`,
`MilnorKQ H` the rational Milnor ring modulo `H`, `K^M_*(F/H)` (`MilnorKRel H`) the integral one.
`sat H = {x | x^n ∈ H for some n ≥ 1}` (`Subgroup.sat`); `[x] = 0` in `VOf H` iff `x ∈ sat H`, and
`MilnorKQ H ≅ MilnorKQ (sat H)` (`MilnorKQ.satEquiv`). "Relatively algebraically closed" is
abbreviated r.a.c.; `V_{L|l} = VOf lˣ`.

## G1. Theorem C modulo a subgroup (homomorphisms)

**Theorem G1** (`theoremC_general`, `General/TheoremC.lean`). Let `L` be perfect, `l ⊆ L` r.a.c.,
`H' ≤ lˣ`; `K` a field, `k ⊆ K` r.a.c. with `K ≠ k`, `H ≤ kˣ`. Let `φ : MilnorKQ H → MilnorKQ H'`
be graded with `φ₁` injective, such that `ψ = proj ∘ φ₁ ∘ [·] : K^× → V_{L|l}` satisfies (A3), and
(A4). Then there are `τ : K → L` and `r ≠ 0` with `φ₁[x] = r[τ x]` in `VOf H'` for all `x`. Hence
`τ(H) ⊆ sat H'` and `φ = r^deg ∘ τ_*` after `MilnorKQ H' ≅ MilnorKQ (sat H')`; if `H'` is
saturated, `φ = r^deg ∘ τ_*` (`theoremC_general_of_saturated`). Theorem C is the case `H = H' = ⊥`,
`k = k₀`, `l = l₀` (`theoremC_of_general`).

*The hypothesis on `H` is necessary.* The conclusion forces `H ⊆ τ⁻¹(l)`, a proper r.a.c. subfield.
Counterexample without it: `κ = ℚ(a, b)`, `K = κ((π))`, `H = ⟨π⟩(1 + πκ[[π]])`, `L = κ`, `l = ℚ`,
`H' = ⊥`. The specialization `π^n u ↦ ū` is a homomorphism `K^× → κ^×` with kernel `H`, compatible
with Steinberg relations (if `x + y = 1`: `v(x) > 0` gives `ȳ = 1`; `v(x) = v(y) = 0` gives
`x̄ + ȳ = 1`; `v(x) < 0` gives `ȳ = -x̄`). So it induces a graded `φ : MilnorKQ H → MilnorKQ_κ(⊥)`
with `φ₁` bijective, (A3) holds with `a, b`, (A4) is empty, but there is no embedding `K → κ`
(cardinality). (`φ` is even an isomorphism: its inverse is induced by `κ ⊆ K`.)

*Proof.* As for Theorem C, with `l₀` replaced by `l` and `⊥` by `H'`.

1. (`eq:dep`) `ψ(x), ψ(1 - x)` are dependent: `{φ₁x, φ₁(1-x)} = φ{x, 1-x} = 0`, projected to
   `𝒦_*(L|l)`, and Lemma 7.2(a).
2. **Tame symbol modulo `H'`** (`tameSymbolSub`, `General/Tame.lean`). For a valuation ring `A ⊇ l`
   of `L` with residue field `κ` and `H̄'` the image of `H'` in `κ^×`:
   `T(ια ιβ) = v(α) ⊗ 𝔲(β) - v(β) ⊗ 𝔲(α)` with values in `Γ_ℚ ⊗ VOf H̄'`, defined on `MilnorKQ H'`
   (the absolute tame symbol followed by `id ⊗ proj` vanishes on `{h, b}`, `h ∈ H'`). On
   `C = ker(VOf H' → V_{L|l})` (the classes `(1/N)[c]`, `c ∈ l`), `v = 0` and `𝔲` is injective:
   `c̄^n ∈ H̄'` gives `c^n = h ∈ H'` because the residue map is injective on `l`.
3. **Lemma 7.3 generalized** (`GeneralC.psi_eq_zero_of_add_eq_one`): `ψ(z) = 0`, `z + y = 1` imply
   `ψ(y) = 0`, so `k' = {0} ∪ ker ψ` is a subfield.
   * `[z] ≠ 0` in `VOf H`: `χ = φ₁[z] ∈ C` is non-zero, `ιχ · ιφ₁[y] = 0`; if `φ₁[y] = (1/N)[b]`
     with `b ∉ l`, the tame symbol of a valuation trivial on `l`, positive on `b`, gives
     `-v(φ₁[y]) ⊗ 𝔲(χ) = 0` with both factors non-zero.
   * `[z] = 0` in `VOf H` (so `z ∈ sat H ⊆ k`): let `c = 1 - z ∈ k`, `a = ψ(c)`, and suppose
     `a ≠ 0`. Choose `x ∉ k` with `ψ(x) ∉ G_a` (the subgroup of the point `Q_a`; possible by (A3)
     and `K ≠ k`). Put `b = ψ(x)`, `b' = ψ(1 - x)`, `e = ψ(1 - cx)`, and
     `u = c(1 - x)/(-z)`, `1 - u = (1 - cx)/z`, so `ψ(u) = a + b'`, `ψ(1 - u) = e`,
     `ψ(cx) = a + b`. The Steinberg pairs give: `b, b'` dependent; `a + b, e` dependent;
     `a + b', e` dependent. Also `e ≠ 0` (else, by the first case, `ψ(cx) = 0`, i.e. `b = -a`,
     unless `1 - cx ∈ sat H ⊆ k`, i.e. `x ∈ k`) and `b ≠ b'` (else `ψ(1 - 1/x) = 0`, hence
     `ψ(1/x) = 0` or `x ∈ k`). Exchange property of points (`GeneralC.false_of_not_vAlgIndep`):
     `b' ∈ G_b`, `a + b, a + b' ∈ G_e`, so `0 ≠ b - b' ∈ G_e ∩ G_b`, hence `Q_e = Q_b`; then
     `a ∈ G_b`, `Q_a = Q_b`, contradicting `b ∉ G_a`.

   This is the blueprint's characteristic `0` computation for case (iii) (with the root of unity
   `ζ` replaced by any `z ∈ sat H` and linear dependence of `dlog` replaced by equality of
   points). It works in every characteristic and does not use (A4); it also replaces case (ii).
4. Theorem A gives `τ`, `r` with `ψ = r[τ ·]` in `V_{L|l}`.
5. Lift (`GeneralC.degOne_cls_eq_of_proj`): `χ(x) = φ₁[x] - r[τx] ∈ C`; applying `φ` to
   `{x, 1 - x} = 0` with `τx ∉ l` and the tame symbol of a valuation trivial on `l`, positive on
   `τx`: only `r v(τx) ⊗ 𝔲(χ(1 - x))` survives, so `χ(1 - x) = 0`. Hence `χ = 0` off `k'`, and on
   `k'` by `y = (yu)/u`. The kernel `C` is zero when `H' = lˣ` and can be nonzero in any
   characteristic. ∎

## G2. Theorem D modulo subgroups (isomorphisms)

**Theorem G2** (`theoremD_general`, `General/TheoremD.lean`). Let `k ⊆ K`, `l ⊆ L` be r.a.c.,
`K` (resp. `L`) with two elements algebraically independent over `k` (resp. `l`), `H ≤ kˣ`,
`H' ≤ lˣ`, and `φ : MilnorKQ H ≅ MilnorKQ H'` graded. On perfect closures put
`H^i = satImage H = sat(image of H)` (`satImage`), similarly `H'^i`. Then there are
`τ : K^i ≅ L^i` with `τ(H^i) ⊆ H'^i` and `r ≠ 0` such that
`MilnorKQ H → MilnorKQ H' → MilnorKQ H'^i` equals `MilnorKQ H → MilnorKQ H^i → MilnorKQ H'^i`, the
last map `r^deg ∘ τ_*`; in degree one `[φ₁x] = r[τx]` in `VOf H'^i`. Theorem D is the case
`H = H' = ⊥` (`theoremD_of_general`).

*Choice of subgroups on `K^i`.* `MilnorKQ H ≅ MilnorKQ H^i` (`MilnorKQ.perfectClosureSatEquiv`,
generalizing `perfectClosureEquiv`). The saturation, not the image, is needed for `τ_*` to exist:
`φ₁[x] = r[τx]` only gives `τ(H) ⊆ sat H'`. For `H = ⊥`, `H^i = μ(K^i)`, which is invisible
rationally, and `theoremD` follows since `VOf ⊥ → VOf μ` is injective.

*Proof.* As for Theorem D. `H^i ≤ (k^i)ˣ` with `k^i` r.a.c. in `K^i`
(`satImage_le_constUnits_perfectClosureIn`); (A3) for `φ` and `φ⁻¹` from surjectivity of the
degree one parts; equal characteristics as in `theoremD`; G1 gives `τ`, `τ'`; `τ τ'` satisfies
`s[ττ'y] = [y]` in `VOf H'^i`, hence in `V_{L^i|l^i}`, so it is a power of Frobenius by the
uniqueness in Theorem A; so `τ` is bijective. ∎

*Both pairs of independent elements are needed in general*: the specialization example above is
an isomorphism `MilnorKQ H ≅ MilnorKQ_κ(⊥)` with `k = K`; `L = κ` has two independent elements
over `ℚ`, but `K^i ≇ κ`. In the characteristic-zero full-constants case `H = kˣ`, `H' = lˣ`,
the proof of `MilnorKRel.integralTheoremB_of_general` obtains the independent pair in `K` from
the pair in `L` using Theorem B.

## G3. Integral Milnor rings modulo subgroups

**Theorem G3** (`MilnorKRel.integralTheorem_general`, `General/Integral.lean`). Take the field
and subgroup hypotheses of G2. Write `p_K` and `p_L` for the exponential characteristics.

* (ND) For every prime `ℓ ≠ p_L`, the group `Lˣ/sat(H')`, identified with the subgroup of
  `VOf H'` formed by the classes of units, is not `ℓ`-divisible (there is a unit `y` such that
  `[y] ≠ ℓ • [z]` for every unit `z`).
* (P) Every element of `sat H` is a `p_K`-th power in `K` and every element of `sat H'` is
  a `p_L`-th power in `L`. On each side this is automatic in characteristic `0`, for the subgroup
  of roots of unity (`exists_pow_ringExpChar_eq_of_mem_sat_torsion`), or for a perfect constant
  field.

Then every graded ring isomorphism `φ : K^M_*(K/H) ≅ K^M_*(L/H')` satisfies
`φ{x} = {u_x τ₀(x)^ε}` with `τ₀ : K ≅ L`, `ε = ±1`, `u_x ∈ sat H'`, and `τ₀⁻¹(sat H') = sat H`.
If `H'` is saturated: `τ₀⁻¹(H') = H` and `φ = τ₀_*` or `(-1)^deg ∘ τ₀_*`
(`integralTheorem_general_of_saturated`).

*Special cases.* `MilnorKRel.integralTheoremD` (all characteristics) is the case `H = μ(K)`,
`H' = μ(L)`, `k = k₀`, `l = l₀` (`MilnorKRel.integralTheoremD_of_general`).
`MilnorKRel.integralTheoremB` (characteristic `0`) is the case `H = kˣ`, `H' = lˣ`
(`MilnorKRel.integralTheoremB_of_general`; the independent elements of `K` come from Theorem B).
In characteristic `p`, `MilnorKRel.integralTheoremB_of_perfect` takes `H = kˣ`, `H' = lˣ`
for perfect relatively algebraically closed subfields `k ⊆ K` and `l ⊆ L`. It assumes two
elements of `K` algebraically independent over `k`, two of `L` algebraically independent over
`l`, and that `Lˣ/lˣ` is not `ℓ`-divisible for any prime `ℓ ≠ p`. Perfection of the constant
fields is equivalent to (P) in this full-constants case.

*Proof.* Let `Φ = ratAlgEquiv φ`. As in G2 the two fields have the same exponential
characteristic, denoted by `p`. G2 gives `τ`, `r` with `[ψx] = r[τx]` in `VOf H'^i`, `ψx` a
representative of `φ₁[x]`. Then Steps 1-4 of Theorem Z2 (`notes/integral.md`) with `VOf ⊥` replaced
by `VOf H'^i` and `A` the image of `(L^i)^×` (`GeneralIntegral.*`): `rA ⊆ A`, `r⁻¹A ⊆ A`; if `A` is
`ℓ`-divisible then `L^×/sat H'` is (using `VOf H' ≅ VOf H'^i` and Bezout with `p^k`); so
`r = ±p^m`, and after a Frobenius twist `[ψx] = ε[τx]`, i.e. `u_x = ψ(x)/τ(x)^ε ∈ H'^i`. Step 6
(`GeneralIntegral.exists_restrict`): (P) gives `H'^i ⊆ L` and `H^i ⊆ K`
(`exists_units_map_eq_of_mem_satImage`: `u^n = h ∈ H'`, `n = p^e m`; `h = h_e^{p^e}` with
`h_e ∈ L` by (P), so `u^m = h_e`; and `u^{p^f} ∈ L`), so `τ(x)^ε = ψ(x)/u_x ∈ L`; for
surjectivity, `y = ψ(x) w`, `w ∈ sat H'`, and `τ⁻¹` maps `H'^i` into `H^i ⊆ K` (since `ψ` is
injective modulo `H`). ∎

**Open: G3 without (P)** (in particular `integralTheoremB` in characteristic `p` with `l`
imperfect). The argument stops at Step 6: `τ(x)^ε = ψ(x)/u_x` with `u_x ∈ (l^i)ˣ`, and `u_x` need
not lie in `L` (e.g. `u_x = s^{1/p}`, `s ∈ l ∖ l^p`). If `L/l` is separable, linear disjointness
of `L` and `l^i` over `l` should still give `τ(K) ⊆ L` (from `τx = yc`, `τ(x + 1) = y'c'` with
`y, y' ∈ L`, `c, c' ∈ l^i`; a sketch, not checked in detail and not formalized).
