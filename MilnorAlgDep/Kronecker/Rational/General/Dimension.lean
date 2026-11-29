module

public import MilnorAlgDep.Milnor.TheoremD
public import Mathlib.FieldTheory.PrimeField
public import TauCeti.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Characteristic-zero dimension split and uniqueness

The dimension and uniqueness arguments from §§11 and 12 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.MilnorKQ

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- §1 of `notes/rational-general.md` (WP6). Passing to the full constants preserves
transcendence degree one. -/
theorem full_constants_trdeg (hK : Algebra.trdeg ℚ K = 1) :
    Algebra.trdeg (algebraicClosure ℚ K) K = 1 := by
  rwa [TauCeti.trdeg_eq_of_isAlgebraic_base (R := ℚ)]

/-- §11 of `notes/rational-general.md` (WP6). In positive transcendence degree, the scaled Milnor
map determines both its scale and its field isomorphism. -/
theorem eq_of_degScale_comp_map_eq_charZero (hL : ¬ Algebra.IsAlgebraic ℚ L)
    {τ τ' : K ≃+* L} {r r' : ℚ} (hr : r ≠ 0)
    (h : (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) =
      (degScale (⊥ : Subgroup Lˣ) r').comp (map (τ' : K →+* L) bot_le)) :
    τ = τ' ∧ r = r' := by sorry

/-- §12 of `notes/rational-general.md` (WP6). A nonalgebraic characteristic-zero field has
transcendence degree one or admits an independent pair. -/
theorem one_or_independent (hK : ¬ Algebra.IsAlgebraic ℚ K) :
    Algebra.trdeg ℚ K = 1 ∨ ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x := by sorry

/-- §12 of `notes/rational-general.md` (WP6). There is no graded equivalence from the
one-variable case to a field with an independent pair. -/
theorem no_gradedEquiv_one_high (hK : Algebra.trdeg ℚ K = 1)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x) :
    ¬ ∃ φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ),
      IsGraded φ.toAlgHom := by sorry

/-- §12 of `notes/rational-general.md` (WP6). With independent pairs on both sides, Theorem D
gives the field isomorphism and scale on the fields themselves. -/
theorem exists_eq_degScale_comp_map_high
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
  let : IsPerfectClosure (algebraMap K K) 1 := IsPRadical.of_id _ _
  let : IsPerfectClosure (algebraMap L L) 1 := IsPRadical.of_id _ _
  obtain ⟨τ, r, hr, h⟩ := theoremD hK hL φ hφ 1 K 1 L
  refine ⟨τ, r, hr, ?_⟩
  simpa only [Algebra.algebraMap_self, map_id, AlgHom.id_comp, AlgHom.comp_id] using h

end MilnorAlgDep.MilnorKQ
