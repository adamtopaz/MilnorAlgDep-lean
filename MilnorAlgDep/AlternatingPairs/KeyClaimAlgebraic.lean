module

public import MilnorAlgDep.AlternatingPairs.ValDer
public import MilnorAlgDep.Kronecker.NoGo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Key Claim for coefficient fields algebraic over their prime field

This file belongs to the valuation-or-derivation theorem (generalizing Theorem 3.1 of
A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, and Step B of Blueprint
Theorem A), **not** to the blueprint. It formalizes the criterion for the Key Claim in §10 of
`notes/valuation-derivation.md` (the counterexample is `KeyClaimCounterexample.lean`).

The derivation `δ` of a logarithmic derivation of a valuation `D` kills the maximal ideal, so it
vanishes at every `x ∈ R` such that `τ x` is a simple root of a polynomial with integer
coefficients (`ValDer.δ_eq_zero_of_aeval`); since the prime field is perfect, this applies when
`τ x` is algebraic over the prime field of `E` (`ValDer.δ_eq_zero_of_isAlgebraic`). So if `E` is
algebraic over its prime field, no `ValDer` with values in an `E`-vector space has residual rank
`≥ 2`, case (II) of the valuation-or-derivation theorem does not occur, and the Key Claim holds
(`keyClaim_of_isAlgebraic`). This contains `keyClaim_of_isPrimeField` for `2 ≠ 0` (with a
different proof) and is new for `ℚ̄`, `𝔽̄_ℓ`, number fields.

## Main results

* `exists_intPoly_aeval_eq_zero`: an element algebraic over the prime field is a simple root of a
  polynomial with integer coefficients.
* `ValDer.not_residualRankTwo_of_isAlgebraic`.
* `keyClaim_iff_forall_not_residualRankTwo`: for `2 ≠ 0` in `Λ`, the Key Claim holds iff no
  logarithmic derivation of a valuation with values in `Λ²` has residual rank `≥ 2`.
* `keyClaim_of_isAlgebraic`, `exists_valuationSubring_of_isAlternating_of_isAlgebraic`: the Key
  Claim and the alternating pair theorem (map form) for coefficient fields with `2 ≠ 0` which are
  algebraic over their prime field.
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open Polynomial Submodule

variable {K E Ω : Type*} [Field K] [Field E] [AddCommGroup Ω] [Module E Ω]

/-! ### Integer polynomials -/

/-- Every element of the prime subfield is a quotient of two integers. -/
lemma exists_intCast_div_of_mem_bot {c : E} (hc : c ∈ (⊥ : Subfield E)) :
    ∃ n m : ℤ, (m : E) ≠ 0 ∧ c = n / m := by
  rw [← Subfield.closure_empty, Subfield.mem_closure_iff] at hc
  obtain ⟨y, hy, z, hz, rfl⟩ := hc
  rw [Subring.closure_empty, Subring.mem_bot] at hy hz
  obtain ⟨n, rfl⟩ := hy
  obtain ⟨m, rfl⟩ := hz
  by_cases hm : (m : E) = 0
  · exact ⟨0, 1, by simp, by simp [hm]⟩
  · exact ⟨n, m, hm, rfl⟩

/-- Clearing denominators: a non-zero integer multiple of a polynomial over the prime subfield is
the image of a polynomial with integer coefficients. -/
lemma exists_intPoly_eq_C_mul (p : (⊥ : Subfield E)[X]) :
    ∃ m : ℤ, (m : E) ≠ 0 ∧ ∃ f : ℤ[X],
      f.map (Int.castRingHom E) = C (m : E) * p.map (⊥ : Subfield E).subtype := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m, hm, f, hf⟩ := hp
    obtain ⟨m', hm', f', hf'⟩ := hq
    refine ⟨m * m', by rw [Int.cast_mul]; exact mul_ne_zero hm hm', C m' * f + C m * f', ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, hf, hf', eq_intCast,
      Int.cast_mul, C_mul, Polynomial.map_intCast, C_eq_intCast]
    ring
  | monomial n c =>
    obtain ⟨a, b, hb, hc⟩ := exists_intCast_div_of_mem_bot c.property
    refine ⟨b, hb, monomial n a, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.map_monomial, C_mul_monomial, Subfield.subtype_apply,
      hc, eq_intCast, mul_div_cancel₀ _ hb]

/-- An element algebraic over the prime subfield is a simple root of a polynomial with integer
coefficients (the prime field is perfect, so the minimal polynomial is separable). -/
theorem exists_intPoly_aeval_eq_zero {a : E} (ha : IsAlgebraic (⊥ : Subfield E) a) :
    ∃ f : ℤ[X], aeval a f = 0 ∧ aeval a (derivative f) ≠ 0 := by
  have := perfectField_bot E
  set p := minpoly (⊥ : Subfield E) a
  have hsep : p.Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral)
  obtain ⟨m, hm, f, hf⟩ := exists_intPoly_eq_C_mul p
  have key (g : ℤ[X]) : aeval a g = eval a (g.map (Int.castRingHom E)) := by
    rw [aeval_def, eval₂_eq_eval_map]
    rfl
  have key' (q : (⊥ : Subfield E)[X]) : aeval a q = eval a (q.map (⊥ : Subfield E).subtype) := by
    rw [aeval_def, eval₂_eq_eval_map]
    rfl
  refine ⟨f, ?_, ?_⟩
  · rw [key, hf, eval_mul, eval_C, ← key', minpoly.aeval, mul_zero]
  · rw [key, ← derivative_map, hf, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul,
      eval_C, derivative_map, ← key']
    exact mul_ne_zero hm (hsep.aeval_derivative_ne_zero (minpoly.aeval _ _))

/-! ### Derivations along a place vanish on algebraic elements -/

namespace ValDer

variable (D : ValDer K E Ω)

/-- `Ω` regarded as an `R`-module through `τ` (so that `δ` is a derivation with values in it). -/
@[nolint unusedArguments]
def Tw (_D : ValDer K E Ω) : Type _ := Ω

instance : AddCommGroup D.Tw := inferInstanceAs (AddCommGroup Ω)

noncomputable instance : Module D.R D.Tw := Module.compHom Ω D.τ

/-- The identity map from `Ω` to `D.Tw`. -/
def toTw : Ω ≃+ D.Tw := AddEquiv.refl Ω

lemma smul_toTw (c : D.R) (v : Ω) : c • D.toTw v = D.toTw (D.τ c • v) := rfl

/-- `δ` as a derivation of `R` (over `ℤ`) with values in `Ω`, regarded as an `R`-module through
`τ`. -/
noncomputable def derivation : Derivation ℤ D.R D.Tw :=
  Derivation.mk'
    { toFun := fun x ↦ D.toTw (D.δ x)
      map_add' := fun x y ↦ by simp
      map_smul' := fun n x ↦ by
        change D.toTw (D.δ (n • x)) = n • D.toTw (D.δ x)
        rw [map_zsmul, map_zsmul] }
    (fun x y ↦ by
      change D.toTw (D.δ (x * y)) = x • D.toTw (D.δ y) + y • D.toTw (D.δ x)
      rw [smul_toTw, smul_toTw, D.δ_mul, map_add])

lemma derivation_apply (x : D.R) : D.derivation x = D.toTw (D.δ x) := rfl

/-- `δ x = 0` if `τ x` is a simple root of a polynomial with integer coefficients: `f (x)` lies in
the maximal ideal, so `0 = δ (f x) = f' (τ x) • δ x`. -/
theorem δ_eq_zero_of_aeval (x : D.R) {f : ℤ[X]} (hf : aeval (D.τ x) f = 0)
    (hf' : aeval (D.τ x) (derivative f) ≠ 0) : D.δ x = 0 := by
  have hτ (g : ℤ[X]) : D.τ (aeval x g) = aeval (D.τ x) g :=
    (Polynomial.aeval_algHom_apply D.τ.toIntAlgHom x g).symm
  have h := D.derivation.map_aeval f x
  rw [derivation_apply, derivation_apply, smul_toTw, hτ,
    D.δ_eq_zero_of_mem_nonunits _ ((D.ker_τ _).1 (by rw [hτ, hf]))] at h
  have h' := (D.toTw.map_eq_zero_iff).1 h.symm
  exact (smul_eq_zero.1 h').resolve_left hf'

/-- `δ x = 0` if `τ x` is algebraic over the prime field of `E`
(`notes/valuation-derivation.md` §10). -/
theorem δ_eq_zero_of_isAlgebraic (x : D.R) (h : IsAlgebraic (⊥ : Subfield E) (D.τ x)) :
    D.δ x = 0 := by
  obtain ⟨f, hf, hf'⟩ := exists_intPoly_aeval_eq_zero h
  exact D.δ_eq_zero_of_aeval x hf hf'

/-- `dlog u = 0` for a unit `u` of `R` such that `τ u` is algebraic over the prime field. -/
theorem dlog_eq_zero_of_isAlgebraic {u : Kˣ} (hu : u ∈ D.R.unitGroup)
    (h : IsAlgebraic (⊥ : Subfield E) (D.τ ⟨u, mem_of_mem_unitGroup hu⟩)) :
    D.dlog (.ofMul u) = 0 := by
  have := D.δ_eq_zero_of_isAlgebraic _ h
  rw [D.δ_unit hu] at this
  exact (smul_eq_zero.1 this).resolve_left (D.τ_ne_zero_of_mem_unitGroup hu)

/-- If `E` is algebraic over its prime field, no logarithmic derivation of a valuation with
values in an `E`-vector space has residual rank `≥ 2` (`notes/valuation-derivation.md` §10). -/
theorem not_residualRankTwo_of_isAlgebraic (hE : ∀ a : E, IsAlgebraic (⊥ : Subfield E) a) :
    ¬ D.ResidualRankTwo := by
  rintro ⟨x, hx, _, _, hlin⟩
  exact hlin.ne_zero 0 (by simpa using D.dlog_eq_zero_of_isAlgebraic hx (hE _))

end ValDer

/-! ### The Key Claim -/

/-- **When does the Key Claim hold?** (`notes/valuation-derivation.md` §10): for `2 ≠ 0` in `Λ`,
the Key Claim
`KeyClaim K Λ` holds iff no logarithmic derivation of a valuation of `K` with values in `Λ²` has
residual rank `≥ 2`. -/
theorem keyClaim_iff_forall_not_residualRankTwo {Λ : Type*} [Field Λ] (h2 : (2 : Λ) ≠ 0) :
    KeyClaim K Λ ↔ ∀ D : ValDer K Λ (Λ × Λ), ¬ D.ResidualRankTwo := by
  constructor
  · rintro hkey D ⟨x, hx, y, hy, hlin⟩
    exact hkey D.dlog D.isAlternating D.dlog_neg_one x y
      (D.isNonrigid_of_mem_unitGroup hx (hlin.ne_zero 0))
      (D.isNonrigid_of_mem_unitGroup hy (by simpa using hlin.ne_zero 1)) hlin
  · intro h ψ hψ _ x y hx hy hlin
    obtain ⟨D, -, hD⟩ := exists_valDer_of_isAlternating h2 hψ ⟨x, y, hx, hy, hlin⟩
    exact h D hD

/-- **The Key Claim for coefficient fields algebraic over their prime field**
(`notes/valuation-derivation.md` §10): if
`2 ≠ 0` in `Λ` and `Λ` is algebraic over its prime field (for instance `ℚ`, `𝔽_ℓ` with `ℓ` odd,
a number field, `ℚ̄`, `𝔽̄_ℓ`), then `KeyClaim K Λ` holds. -/
theorem keyClaim_of_isAlgebraic {Λ : Type*} [Field Λ] (h2 : (2 : Λ) ≠ 0)
    (hΛ : ∀ a : Λ, IsAlgebraic (⊥ : Subfield Λ) a) : KeyClaim K Λ :=
  (keyClaim_iff_forall_not_residualRankTwo h2).2 fun D ↦ D.not_residualRankTwo_of_isAlgebraic hΛ

/-- **The alternating pair theorem, map form, for coefficient fields algebraic over their prime
field** (2211.14665, Theorem 3.1, extended from prime fields): if `2 ≠ 0` in `Λ`, `Λ` is algebraic
over its prime field, and `Ψ : Kˣ → V` is alternating, there is a valuation ring `R` of `K` such
that `Ψ` kills `1 + 𝔪_R` and maps `Rˣ` into a line. -/
theorem exists_valuationSubring_of_isAlternating_of_isAlgebraic {Λ V : Type*} [Field Λ]
    [AddCommGroup V] [Module Λ V] (h2 : (2 : Λ) ≠ 0)
    (hΛ : ∀ a : Λ, IsAlgebraic (⊥ : Subfield Λ) a) {Ψ : Additive Kˣ →+ V}
    (hΨ : IsAlternating Λ Ψ) :
    ∃ R : ValuationSubring K, (∀ x ∈ R.principalUnitGroup, Ψ (.ofMul x) = 0) ∧
      ∃ w : V, ∀ x ∈ R.unitGroup, Ψ (.ofMul x) ∈ Λ ∙ w :=
  exists_valuationSubring_of_isAlternating h2 (keyClaim_of_isAlgebraic h2 hΛ) hΨ

end MilnorAlgDep.AlternatingPairs
