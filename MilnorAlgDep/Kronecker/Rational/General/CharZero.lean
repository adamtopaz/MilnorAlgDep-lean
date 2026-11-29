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

/-- For characteristic-zero fields not algebraic over `ℚ` (Kronecker dimension at least two),
each graded `ℚ`-algebra isomorphism of the absolute rational Milnor rings is induced by a unique
pair `(τ, r)`. Here `τ` is a field isomorphism and `r` is a nonzero rational number acting
in degree `d` by multiplication by `r^d`. There is no finite generation hypothesis.

This theorem is outside the blueprint. Target B of `notes/rational-general.md` combines the
transcendence-degree-one theorem with Blueprint Theorem D and the exclusion of a graded
isomorphism when one field has transcendence degree one and the other has a larger degree. -/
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

/-- For characteristic-zero fields not algebraic over `ℚ`, each graded `ℚ`-algebra
isomorphism of the absolute rational Milnor rings comes from a field isomorphism and
a nonzero rational degree scale. -/
theorem exists_eq_degScale_comp_map_charZero
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom = (degScale (⊥ : Subgroup Lˣ) r).comp (map (τ : K →+* L) bot_le) := by
  obtain ⟨⟨τ, r⟩, ⟨hr, h⟩, _⟩ := existsUnique_eq_degScale_comp_map_charZero hK hL φ hφ
  exact ⟨τ, r, hr, h⟩

/-- The absolute rational Milnor rings of characteristic-zero fields not algebraic over `ℚ`
are isomorphic as graded `ℚ`-algebras if and only if the fields are isomorphic. -/
theorem nonempty_algEquiv_iff_charZero
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L) :
    (∃ φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ),
      IsGraded φ.toAlgHom) ↔ Nonempty (K ≃+* L) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapAlgEquiv τ, isGraded_map _ _⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_degScale_comp_map_charZero hK hL φ hφ
  exact ⟨τ⟩

end MilnorAlgDep.MilnorKQ
