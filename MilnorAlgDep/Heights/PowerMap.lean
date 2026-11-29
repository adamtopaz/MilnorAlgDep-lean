module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import MilnorAlgDep.Heights.Defs

/-!
# The power lift

The power map that removes the dependence on a root-of-unity lift (Lemma 10 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Raising a representative of the image class to the order of the target root group gives a
well-defined multiplicative lift. Part of Lemma 10 of `notes/heights.md` (package W7). -/
theorem power_lift (u : G K ≃* G L) :
    ∃ T : Kˣ →* Lˣ, ∀ (x : Kˣ) (y : Lˣ), u (x : G K) = (y : G L) →
      T x = y ^ NumberField.Units.torsionOrder L := by sorry

end MilnorAlgDep.Heights
