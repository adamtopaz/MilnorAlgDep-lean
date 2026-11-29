module

public import MilnorAlgDep.Kronecker.Rational.General.Theorem

/-!
# Rational reconstruction in characteristic zero

The dimension split and Target B in §12 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.MilnorKQ

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L]

/-- §12 of `notes/rational-general.md` (WP7). Target B. A graded equivalence for fields of
positive transcendence degree is induced by a unique field isomorphism and nonzero degree
scale. -/
theorem existsUnique_eq_degScale_comp_map_charZero
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (K ≃+* L) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) p.2).comp (map (p.1 : K →+* L) bot_le) := by
  rcases one_or_independent hK with hKone | hKhigh
  · rcases one_or_independent hL with hLone | hLhigh
    · exact existsUnique_eq_degScale_comp_map_trdegOne hKone hLone φ hφ
    · exact (no_gradedEquiv_one_high hKone hLhigh ⟨φ, hφ⟩).elim
  · rcases one_or_independent hL with hLone | hLhigh
    · exact (no_gradedEquiv_one_high hLone hKhigh ⟨φ.symm, hφ.symm⟩).elim
    · obtain ⟨τ, r, hr, h⟩ := exists_eq_degScale_comp_map_high hKhigh hLhigh φ hφ
      refine ⟨(τ, r), ⟨hr, h⟩, fun ⟨τ', r'⟩ ⟨_, h'⟩ ↦ ?_⟩
      obtain ⟨hτ, hr'⟩ := eq_of_degScale_comp_map_eq_charZero hL hr (h.symm.trans h')
      rw [hτ, hr']

end MilnorAlgDep.MilnorKQ
