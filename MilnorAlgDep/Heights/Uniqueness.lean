module

public import MilnorAlgDep.Heights.IntegralDefs

/-!
# Uniqueness of induction

Uniqueness of the signed field isomorphism (Lemma 13 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

/-- A field isomorphism and sign inducing a given relative Milnor ring isomorphism are uniquely
determined. Part of Lemma 13 of `notes/heights.md` (package W8). -/
theorem unique_inducing {φ : MilnorKRel H ≃+* MilnorKRel H'} (hH' : H' ≤ Mu L)
    {a b : (K ≃+* L) × ℤˣ} (ha : Induces a φ) (hb : Induces b φ) : a = b := by sorry

end MilnorAlgDep.Heights
