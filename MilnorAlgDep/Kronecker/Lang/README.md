# Lang's theorem on torsion points of curves in `𝔾_m²`

An ingredient of the approach to the reconstruction theorem with rational coefficients (Blueprint
Remark 9.29 (1)); it is not used by Blueprint Section 9.

**Theorem (Lang; Ihara–Serre–Tate).** Let `Ω` be an algebraically closed field of characteristic
`0` and `P ∈ Ω[X, Y]` irreducible with infinitely many zeros `(ζ, ξ)`, `ζ, ξ` roots of unity.
Then there are `(a, b) ∈ ℤ² ∖ {0}` and a root of unity `ε` with `x^a y^b = ε` for every zero
`(x, y) ∈ (Ω^×)²` of `P`.

Lean statement (`Lang/Main.lean`):

```lean
theorem MilnorAlgDep.Lang.lang_torsion_points {Ω : Type*} [Field Ω] [IsAlgClosed Ω]
    [CharZero Ω] (P : MvPolynomial (Fin 2) Ω) (hP : Irreducible P)
    (hinf : {p : Ω × Ω | (∃ n, 0 < n ∧ p.1 ^ n = 1) ∧ (∃ n, 0 < n ∧ p.2 ^ n = 1) ∧
      MvPolynomial.eval ![p.1, p.2] P = 0}.Infinite) :
    ∃ a b : ℤ, (a, b) ≠ (0, 0) ∧ ∃ ε : Ω, (∃ n, 0 < n ∧ ε ^ n = 1) ∧
      ∀ x y : Ω, x ≠ 0 → y ≠ 0 → MvPolynomial.eval ![x, y] P = 0 → x ^ a * y ^ b = ε
```

## Status

**Complete.** Every file compiles without `sorry` and without warnings;
`#print axioms MilnorAlgDep.Lang.lang_torsion_points` gives
`[propext, Classical.choice, Quot.sound]`.

## Route: what changed relative to the suggested outline

The suggested outline (after Beukers–Smyth) is correct as far as I checked (the conjugation
claims of step 2, the degree count of step 4, `Q(ε₁X, ε₂Y) = ±Q` in step 5; in step 5 the
substitution for `(ε₁, ε₂) = (-1, -1)` leaves the polynomial ring and needs Laurent polynomials,
with the lattice area of the Newton polygon as the decreasing measure). The route formalized
here avoids that and is shorter in Lean. It differs in five places:

1. **No core statement over `ℚ` with `Q` irreducible, no induction for `e = 1`.** The descent
   (step 6) only produces *some* non-zero `Q ∈ ℚ[X, Y]` with `P ∣ Q` in `Ω[X, Y]`; the whole
   argument is then run on `P` itself (an irreducible factor of `Q` over `Ω`). Irreducibility of
   `Q` over `ℚ` is never used, and neither are Laurent polynomials or changes of variables.
2. **The seven substitutions are replaced by two families of Galois conjugations, according to
   the `2`-adic valuation of the orders of the torsion zeros of `P`.** For a torsion point `t`
   of order `n` and `k` prime to `n`, `t^k` is again a zero of `Q` (minimal polynomial of a
   primitive `n`-th root of unity over `ℚ` is the cyclotomic polynomial).
   * *Bounded case* (infinitely many torsion zeros `t` of `P` with `t^{2^s m} = 1`, `m` odd,
     for a fixed `s`): with `k ≡ 1 (mod 2^s)`, `k ≡ 2^j (mod m)` one gets
     `h · t^{2^j} ∈ V(Q)` with `h^{2^s} = 1`. So these `t` are zeros of
     `R_j = ∏_{h ∈ μ_{2^s}²} Q(h₀X^{2^j}, h₁Y^{2^j})`, hence `P ∣ R_j`. `R_j` is invariant
     under `μ_{2^j}²` and has degree `≤ 4^s 2^j deg Q`. This is the outline's case `e = 2`
     (with translations by a bounded group), and the orbit count of step 4 applies.
   * *Unbounded case* (for every `r`, infinitely many torsion zeros of order divisible by
     `2^{r+2}`): with `k = 1 + n/2^{r+1}` one gets `t · h ∈ V(Q)` with `h` of exact order
     `2^{r+1}`; by pigeonhole one such `h` works for infinitely many `t`, so `P ∣ Q(h·)`, that is
     `P(h⁻¹ ·)` is one of the finitely many irreducible factors of `Q`. Two of them coincide
     for `r ≠ r'` large, so `P` is stabilized (up to a scalar) by an element of `2`-power order
     `> D`. This replaces the outline's case `e = 1`.
3. **Stabilizer bound.** If `m₀, m₁, m₂ ∈ supp P` are not collinear with
   `D = |det(m₁ - m₀, m₂ - m₀)| ≠ 0`, then `P(g₀X, g₁Y) ∼ P` forces `g₀^D = g₁^D = 1`
   (adjugate of the `2 × 2` matrix), so at most `D²` such `g` exist; no lattice index needed.
4. **Descent (step 6) without linear systems or norms.** Let `K ⊆ Ω` be the algebraic closure
   of `ℚ` in `Ω` and `λ : Ω → K` a `K`-linear retraction. Normalize `P` to have a coefficient
   `1`, and apply `λ` to every coefficient: the result `P'` still vanishes at all torsion zeros
   of `P` (their coordinates lie in `K`), so `P ∣ P'` (finite intersection), `deg P' ≤ deg P`,
   and comparing the normalized coefficient `P' = P`. So `P` has algebraic coefficients, hence
   is integral over `ℚ[X, Y]`, and the constant term of a monic equation gives `Q`.
5. **End.** Once `supp P` lies on a line with direction `(a, b) = m₁ - m₀`, the one-parameter
   group `s ↦ (s^b, s^{-a})` multiplies `P` by `s^k`; its orbit through one torsion zero `t₀`
   is an infinite set of common zeros of `P` and of the binomial `x^a y^b - ε`,
   `ε = t₀^{(a,b)}` (a root of unity). So `P` divides the binomial (finite intersection), which
   is the conclusion. No primitivity of `(a, b)` and no irreducibility of a one-variable
   polynomial is needed.

## Files and statements

All files are in namespace `MilnorAlgDep.Lang`. Bivariate polynomials are
`MvPolynomial (Fin 2) Ω`; points of the torus are `t : Fin 2 → Ωˣ` (a commutative group, so
`orderOf`, `IsOfFinOrder`, `t ^ k` are available); `ev t P = eval (fun i ↦ (t i : Ω)) P`.

### `Basic.lean`
* `ev`, `torsionZeros P = {t | IsOfFinOrder t ∧ ev t P = 0}`.
* `weight g m = g 0 ^ m 0 * g 1 ^ m 1 : Ωˣ` (the character `t ↦ t^m`).
* `scale g : MvPolynomial (Fin 2) Ω ≃ₐ[Ω] MvPolynomial (Fin 2) Ω`, `X i ↦ C (g i) * X i`, with
  `eval_scale`, `ev_scale : ev t (scale g P) = ev (g * t) P`, `coeff_scale :
  (scale g P).coeff m = weight g m * P.coeff m`, `scale_mul`, `scale_one`, `totalDegree_scale`.
* `ev_expand : ev t (expand N P) = ev (t ^ N) P` (Mathlib's `MvPolynomial.expand`).
* `torsFinset N : Finset (Fin 2 → Ωˣ)`, `mem_torsFinset : g ∈ torsFinset N ↔ g ^ N = 1`,
  `card_torsFinset_le : card ≤ N ^ 2`, `card_torsFinset : card = N ^ 2` (alg. closed, char 0).
* `det3 m₀ m₁ m₂ : ℤ`, `SupportCollinear P := ∀ m₀ m₁ m₂ ∈ P.support, det3 m₀ m₁ m₂ = 0`.
* `binomial a b ε = X₀^{a⁺} X₁^{b⁺} - ε X₀^{a⁻} X₁^{b⁻}` and
  `ev_binomial_eq_zero_iff : ev t (binomial a b ε) = 0 ↔ t₀^a t₁^b = ε`.

### `FiniteIntersection.lean`
* `finite_common_zeros (h : IsRelPrime A B) : {x : Fin 2 → F | eval x A = 0 ∧ eval x B = 0}.Finite`
  for any field `F`. Proof: transport to `F[X][Y]` (`Polynomial.Bivariate.equivMvPolynomial`),
  relative primality survives in `Frac(F[X])[Y]` (Tau Ceti `IsRelPrime.map_localization_map`),
  which is a PID, so a Bézout identity there; clearing denominators
  (`IsLocalization.integerNormalization`) gives `u A + v B = r(X) ≠ 0`. Symmetrically (rename
  by `Equiv.swap 0 1`) for `Y`. Common zeros lie in a product of two finite root sets.
* `dvd_of_infinite (hP : Irreducible P) (hS : S.Infinite) (∀ t ∈ S, ev t P = 0)
  (∀ t ∈ S, ev t B = 0) : P ∣ B` (`Irreducible.dvd_or_isRelPrime`).

### `Conjugation.lean` (needs `[IsAlgClosed Ω] [CharZero Ω]`)
* `ev_pow_eq_zero_of_coprime (Q : MvPolynomial (Fin 2) ℚ) (htn : t ^ n = 1) (0 < n)
  (ev t (Q.map _) = 0) (k.Coprime n) : ev (t ^ k) (Q.map _) = 0`.
  Proof: `t i = ω ^ e i` for a primitive `n`-th root `ω`; `S = Q(X^{e₀}, X^{e₁}) ∈ ℚ[X]`
  vanishes at `ω`, so `minpoly ℚ ω = cyclotomic n ℚ = minpoly ℚ (ω ^ k)` divides `S`.
* `exists_translate_two_pow` (bounded case) and `exists_translate_order_two_pow` (unbounded
  case), as described above (Chinese remainder theorem for `k`).

### `Stabilizer.lean`
* `pow_det3_eq_one : m₀ m₁ m₂ ∈ P.support → Associated (scale g P) P →
  g ^ (det3 m₀ m₁ m₂).natAbs = 1`.
* `sq_mul_totalDegree_le` (orbit count): `P` irreducible, `∀ g, scale g P ∼ P → g ^ D = 1`,
  `R ≠ 0`, `P ∣ R`, `∀ g, g ^ N = 1 → scale g R = R` give `N² deg P ≤ D² deg R`. Proof: each
  `scale g P` (`g ∈ μ_N²`) is associated to some member of `UniqueFactorizationMonoid.factors R`;
  fibres of this choice have `≤ D²` elements; the image has `≤ deg R / deg P` elements.
* `not_forall_translate_dvd` (unbounded case): `P` irreducible with the stabilizer bound, `Q ≠ 0`;
  it is impossible that for every `r` some `g` of exact order `2^{r+1}` has `scale g P ∣ Q`.

### `Collinear.lean`
* `exists_infinite_fiber` (pigeonhole), `false_of_bounded`, `false_of_unbounded` (the two
  cases), and
  `supportCollinear_of_infinite (hP : Irreducible P) (Q ≠ 0) (P ∣ Q.map (algebraMap ℚ Ω))
  (torsionZeros P).Infinite : SupportCollinear P`.

### `Descent.lean` (any field of characteristic `0`)
* `coeffMap l P` (apply a `K`-linear `l : Ω → K` to the coefficients), `eval_coeffMap`,
  `eq_of_dvd_of_support_subset`, `exists_associated_isAlgebraic`, and
  `exists_rat_multiple (hP : Irreducible P) ((torsionZeros P).Infinite) :
  ∃ Q : MvPolynomial (Fin 2) ℚ, Q ≠ 0 ∧ P ∣ Q.map (algebraMap ℚ Ω)`.
  Uses `algebraicClosure ℚ Ω`, `LinearMap.exists_leftInverse_of_injective`,
  `MvPolynomial.isIntegral_iff_isIntegral_coeff`, `Ideal.under_ne_bot_of_integral_mem`.

### `Coset.lean` (any infinite field)
* `exists_ne_mem_support`, `infinite_range_orbit`, and
  `exists_eq_of_supportCollinear (hP : Irreducible P) (SupportCollinear P)
  (t₀ ∈ torsionZeros P) : ∃ a b, (a, b) ≠ 0 ∧ ∃ ε, IsOfFinOrder ε ∧ ∀ t, ev t P = 0 →
  t₀^a t₁^b = ε` (end of the proof, item 5 above).

### `Main.lean`
* `lang_torsion_points` (statement above): descent, collinearity, end, plus the translation
  between `Ω × Ω` with roots of unity and torus points `Fin 2 → Ωˣ`.

## Mathlib / Tau Ceti used

* Mathlib: `cyclotomic_eq_minpoly_rat`, `IsPrimitiveRoot.eq_pow_of_pow_eq_one`,
  `HasEnoughRootsOfUnity` for algebraically closed fields, `MvPolynomial.funext`,
  `MvPolynomial.expand`, `totalDegree_mul_of_isDomain`, UFD structure of `MvPolynomial`,
  `Polynomial.Bivariate.equivMvPolynomial`, `algebraicClosure`, `isRelPrime_iff_isCoprime`.
* Tau Ceti: `IsRelPrime.map_localization_map` (`TauCeti.RingTheory.Polynomial.Localization`).
  The resultant and roots-of-unity files were not needed.

## Progress

* Stage 1 (plan): done.
* Stage 2 (statements): done.
* Stage 3 (proofs): done; no `sorry` remains.

The variant over `ℚ` of the outline (step 1: `Q ∈ ℚ[X, Y]` irreducible over `ℚ`, conclusion
`(x^a y^b)^m = 1` on all zeros of `Q`) is not formalized: the route above does not need it, and
deducing it from the main theorem needs the Galois conjugacy of the irreducible factors of `Q`
over `Ω`.
