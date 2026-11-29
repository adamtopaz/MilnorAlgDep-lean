module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces

/-!
# Specialization by eventual regularity

Evaluation into an ultrapower in §6 of `notes/rational-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open Filter RationalCurve

variable {l L : Type*} [Field l] [Field L] [Algebra l L]

/-- §6 of `notes/rational-general.md` (WP4). Eventual regularity for each input makes evaluation
a field embedding over the diagonal constants. -/
theorem specialize_of_eventually_mem (U : Ultrafilter ℕ) (P : ℕ → Point l L)
    (reg : ∀ z : L, ∀ᶠ n in (U : Filter ℕ), z ∈ (P n).val)
    (i : l →+* D) (j : ∀ n, κ (P n) →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (κ (P n))) = i) :
    ∃ J : L →+* Ω U, (∀ z : L, J z = ((fun n ↦ j n (value (P n) z)) : Ω U)) ∧
      J.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by
  let J : L →+* Ω U :=
    { toFun := fun z ↦ ((fun n ↦ j n (value (P n) z)) : Ω U)
      map_zero' := by
        rw [← Germ.coe_zero]
        apply Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
        rw [(value_spec (P n)).1 0 (zero_mem _)]
        exact map_zero ((j n).comp (IsLocalRing.residue (P n).val))
      map_one' := by
        rw [← Germ.coe_one]
        apply Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
        rw [(value_spec (P n)).1 1 (one_mem _)]
        exact map_one ((j n).comp (IsLocalRing.residue (P n).val))
      map_add' := fun x y ↦ by
        apply Germ.coe_eq.mpr
        filter_upwards [reg x, reg y] with n hx hy
        rw [(value_spec (P n)).1 _ (add_mem hx hy),
          (value_spec (P n)).1 x hx, (value_spec (P n)).1 y hy]
        exact map_add ((j n).comp (IsLocalRing.residue (P n).val)) ⟨x, hx⟩ ⟨y, hy⟩
      map_mul' := fun x y ↦ by
        apply Germ.coe_eq.mpr
        filter_upwards [reg x, reg y] with n hx hy
        rw [(value_spec (P n)).1 _ (mul_mem hx hy),
          (value_spec (P n)).1 x hx, (value_spec (P n)).1 y hy]
        exact map_mul ((j n).comp (IsLocalRing.residue (P n).val)) ⟨x, hx⟩ ⟨y, hy⟩ }
  refine ⟨J, fun _ ↦ rfl, RingHom.ext fun c ↦ ?_⟩
  apply Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
  change j n (value (P n) (algebraMap l L c)) = i c
  rw [(value_spec (P n)).2]
  exact DFunLike.congr_fun (hj n) c

end MilnorAlgDep.Kronecker.RationalGeneral
