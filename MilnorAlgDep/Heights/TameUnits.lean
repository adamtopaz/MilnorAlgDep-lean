module

public import MilnorAlgDep.Heights.IntegralDefs
public import MilnorAlgDep.Kronecker.Integral.Relative.Tame

/-!
# The relative tame test for principal units

The integral principal-unit test for relative Milnor rings (Lemma 9 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open WithZero
open MilnorKRel

variable {F E : Type*} [Field F] [Field E] {B : Subgroup Fˣ} {C : Subgroup Eˣ}

/-- A graded isomorphism matching primitive orders up to sign carries the principal-unit image
onto the corresponding principal-unit image. Part of Lemma 9 of `notes/heights.md` (package W6). -/
theorem tame_first_units (v : Valuation F ℤᵐ⁰) (w : Valuation E ℤᵐ⁰)
    (hv : Function.Surjective v) (hw : Function.Surjective w)
    (hB : B ≤ v.valuationSubring.unitGroup) (hC : C ≤ w.valuationSubring.unitGroup)
    (φ : MilnorKRel B ≃+* MilnorKRel C) (hφ : IsGraded φ.toRingHom) (s : ℤˣ)
    (ho : ∀ (x : Fˣ) (y : Eˣ), degOneEquiv φ hφ (x : Fˣ ⧸ B) = (y : Eˣ ⧸ C) →
      w.ord (y : E) = (s : ℤ) * v.ord (x : F)) :
    (U1image v B).map (degOneEquiv φ hφ).toMonoidHom = U1image w C := by sorry

end MilnorAlgDep.Heights
