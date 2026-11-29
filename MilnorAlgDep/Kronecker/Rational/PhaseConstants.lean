module

public import MilnorAlgDep.Kronecker.Rational.PhaseScales
public import MilnorAlgDep.Kronecker.PolynomialPair

/-!
# Reconstructing the constant fields

Lemmas 4 and 5 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

open Filter

variable {k l : Type*} [Field k] [Field l]

/-- Lemma 4 of `notes/rational-curves.md` (WP3). Applying Theorem A in the
ultrapower gives a field embedding with a signed rational scale and corrections in `H U`. -/
theorem phaseTheoremA [CharZero k] (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (h : PhaseRelation α i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (a : kˣ → Dˣ) (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k)))) :
    ∃ (E : Subfield ((U : Filter ℕ).Germ k))
      (θ : (U : Filter ℕ).Germ k →+* Ω U) (p : ℤ) (q : ℕ), p ≠ 0 ∧ 0 < q ∧
      (∀ x, θ x ∈ H U ↔ x ∈ E) ∧
      (∃ x, x ∉ E) ∧ (PolynomialPair.constants U k ≤ E) ∧
      ∀ z : ℕ → kˣ,
        (((fun n ↦ (a (z n) : D)) : ℕ → D) : Ω U) ^ q /
          (θ (((fun n ↦ (z n : k)) : ℕ → k) : (U : Filter ℕ).Germ k)) ^ p ∈ H U := by
  sorry

/-- Lemma 5 of `notes/rational-curves.md` (WP3). The polynomial relation
forces the action on constants to be a field isomorphism times a nonzero rational scale. -/
theorem phaseConstants [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D) (h : PhaseRelation α i) :
    ∃ (σ : k ≃+* l) (s : ℚ), s ≠ 0 ∧ ∀ x : k, α (ratCls x) = s • ratCls (σ x) := by
  sorry

end MilnorAlgDep.Kronecker.RationalCurve
