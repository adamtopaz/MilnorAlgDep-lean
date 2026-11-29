module

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import MilnorAlgDep.Heights.IntegralDefs
public import MilnorAlgDep.Milnor.Defs

/-!
# The Gaussian exchange

The rational Gaussian prime exchange and its integral obstruction (Lemma 14 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open MilnorKRel

/-- The Gaussian number field `ℚ(i)`, realized as the fourth cyclotomic field for the exchange
example in Lemma 14. Used in “The rational obstruction and an integral test” in
`notes/heights.md`. -/
abbrev Gaussian := CyclotomicField 4 ℚ

variable {K : Type*} [Field K] [NumberField K]

/-- All degree-two symbols in the absolute rational Milnor ring of a number field vanish. Part
of Lemma 14 of `notes/heights.md` (package Example). -/
theorem rational_square_zero (x y : Kˣ) :
    MilnorKQ.symbol (⊥ : Subgroup Kˣ) x y = 0 := by sorry

/-- Exchanging the specified Gaussian primes gives a height-preserving automorphism of rational
Milnor theory with no graded integral lift modulo the roots of unity. Part of Lemma 14 of
`notes/heights.md` (package Example). -/
theorem gaussian_exchange :
    ∃ (i a b : Gaussianˣ) (v w : FinitePlace Gaussian) (u : G Gaussian ≃* G Gaussian),
      IsPrimitiveRoot (i : Gaussian) 4 ∧ (a : Gaussian) = 2 + i ∧ (b : Gaussian) = 2 - i ∧
      v ≠ w ∧ ordAt v a = 1 ∧ ordAt w b = 1 ∧
      (∀ x : Gaussianˣ, u (x : G Gaussian) =
        ((x * (b / a) ^ (ordAt v x - ordAt w x) : Gaussianˣ) : G Gaussian)) ∧
      (∀ x, height Gaussian le_rfl (u x) = height Gaussian le_rfl x) ∧
      (∃ f : MilnorKQ (Mu Gaussian) ≃ₐ[ℚ] MilnorKQ (Mu Gaussian),
        MilnorKQ.IsGraded f.toAlgHom ∧ ∀ x y : Gaussianˣ,
          u (x : G Gaussian) = (y : G Gaussian) →
          f (MilnorKQ.ι _ (VOf.cls _ (.ofMul x))) = MilnorKQ.ι _ (VOf.cls _ (.ofMul y))) ∧
      ¬ ∃ (f : MilnorKRel (Mu Gaussian) ≃+* MilnorKRel (Mu Gaussian))
          (hf : IsGraded f.toRingHom), degOneEquiv f hf = u := by sorry

end MilnorAlgDep.Heights
