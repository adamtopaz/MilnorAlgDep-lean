module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces

/-!
# Ultrapower evaluation

Evaluation at an eventually regular sequence in Parts B6–B9 of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

open Filter
open RationalGeneral (Point κ value value_spec)

/-- The ultrapower of the coefficient type by the given ultrafilter on the natural
numbers. See Parts B2–B9 of `notes/relative-general.md`. -/
abbrev Omega (D : Type*) (U : Ultrafilter ℕ) := (U : Filter ℕ).Germ D

variable {l L : Type*} [Field l] [Field L]

-- TODO(move): The absolute evaluator specializes this proof to the algebraic numbers.
/-- Eventually regular evaluations with residue maps into a common field define a
field homomorphism into its ultrapower, diagonal on the base.
See Parts B6–B9 of `notes/relative-general.md`. Proof package S. -/
theorem evaluate [Algebra l L] {D : Type*} [Field D] (U : Ultrafilter ℕ) (p : ℕ → Point l L)
    (reg : ∀ z : L, ∀ᶠ n in (U : Filter ℕ), z ∈ (p n).val)
    (i : l →+* D) (j : ∀ n, κ (p n) →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (κ (p n))) = i) :
    ∃ E : L →+* Omega D U, (∀ z : L, E z = ((fun n ↦ j n (value (p n) z)) : Omega D U)) ∧
      E.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by
  let J : L →+* Omega D U :=
    { toFun := fun z ↦ ((fun n ↦ j n (value (p n) z)) : Omega D U)
      map_zero' := by
        rw [← Germ.coe_zero]
        apply Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
        rw [(value_spec (p n)).1 0 (zero_mem _)]
        exact map_zero ((j n).comp (IsLocalRing.residue (p n).val))
      map_one' := by
        rw [← Germ.coe_one]
        apply Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
        rw [(value_spec (p n)).1 1 (one_mem _)]
        exact map_one ((j n).comp (IsLocalRing.residue (p n).val))
      map_add' := fun x y ↦ by
        apply Germ.coe_eq.mpr
        filter_upwards [reg x, reg y] with n hx hy
        rw [(value_spec (p n)).1 _ (add_mem hx hy),
          (value_spec (p n)).1 x hx, (value_spec (p n)).1 y hy]
        exact map_add ((j n).comp (IsLocalRing.residue (p n).val)) ⟨x, hx⟩ ⟨y, hy⟩
      map_mul' := fun x y ↦ by
        apply Germ.coe_eq.mpr
        filter_upwards [reg x, reg y] with n hx hy
        rw [(value_spec (p n)).1 _ (mul_mem hx hy),
          (value_spec (p n)).1 x hx, (value_spec (p n)).1 y hy]
        exact map_mul ((j n).comp (IsLocalRing.residue (p n).val)) ⟨x, hx⟩ ⟨y, hy⟩ }
  refine ⟨J, fun _ ↦ rfl, RingHom.ext fun c ↦ ?_⟩
  apply Germ.coe_eq.mpr (Eventually.of_forall fun n ↦ ?_)
  change j n (value (p n) (algebraMap l L c)) = i c
  rw [(value_spec (p n)).2]
  exact DFunLike.congr_fun (hj n) c

end MilnorAlgDep.Kronecker.RationalRelative
