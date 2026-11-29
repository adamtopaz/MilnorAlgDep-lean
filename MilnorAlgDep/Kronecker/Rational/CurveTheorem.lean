module

public import Mathlib.NumberTheory.NumberField.Basic
public import MilnorAlgDep.Kronecker.Integral.FunctionField.Main
public import MilnorAlgDep.Kronecker.Rational.CurveGlue
public import MilnorAlgDep.Kronecker.Rational.PencilLift
public import MilnorAlgDep.Kronecker.Rational.PhaseConstants
public import MilnorAlgDep.Kronecker.Rational.PhaseRelation

/-!
# Rational Milnor reconstruction for function fields of curves

Lemma 11 and the main theorem of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.MilnorKQ

open TauCeti

/-- Lemma 11 of `notes/rational-curves.md` (WP5). The scaled graded map determines
both the scale and the field isomorphism. -/
theorem eq_of_degScale_comp_map_eq_functionField
    {l K L : Type*} [Field l] [Field K] [Field L] [Algebra l L] [CharZero L]
    (hL : IsFunctionField l L) (el : IsIntegrallyClosedIn l L)
    {τ τ' : K ≃+* L} {r r' : ℚ} (hr : r ≠ 0)
    (h : (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) =
      (degScale (⊥ : Subgroup Lˣ) r').comp (map (τ' : K →+* L) bot_le)) :
    τ = τ' ∧ r = r' := by
  sorry

/-- The main theorem of `notes/rational-curves.md` (WP5, assembled in Lemma 11). A graded
rational Milnor isomorphism for curves over algebraic extensions of the rationals
comes from a unique field isomorphism and a unique nonzero rational degree scale. -/
theorem existsUnique_eq_degScale_comp_map_functionField'
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ k] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp
        (map (p.1 : K →+* L) bot_le) := by
  sorry

/-- The number-field specialization of the main theorem of `notes/rational-curves.md`
(WP0, by application of the general theorem assembled in Lemma 11). -/
theorem existsUnique_eq_degScale_comp_map_functionField_of_numberField
    {k l K L : Type*} [Field k] [Field l] [Field K] [Field L] [Algebra k K] [Algebra l L]
    [NumberField k] [NumberField l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp
        (map (p.1 : K →+* L) bot_le) :=
  existsUnique_eq_degScale_comp_map_functionField' hK hL φ hφ

end MilnorAlgDep.MilnorKQ
