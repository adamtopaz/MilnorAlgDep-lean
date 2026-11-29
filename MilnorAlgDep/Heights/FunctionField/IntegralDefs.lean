module

public import MilnorAlgDep.Heights.FunctionField.Defs
public import MilnorAlgDep.Heights.IntegralDefs

/-!
# Principal-unit images in degree one

Stage II, Lemma 7 of `notes/heights-function-fields.md`. The common predicates
`Heights.U1image` and `Heights.Induces` apply to function fields through the same
relative integral Milnor ring interface.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The equivalence of unit quotients modulo their base-field units carries each principal-unit
image onto the corresponding image at the matched place.
Stage II, Lemma 7 of `notes/heights-function-fields.md`. -/
def FirstUnits (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) : Prop :=
  ∀ P, (U1image P.valuation (constUnits k K)).map u.toMonoidHom =
    U1image (π P).valuation (constUnits l L)

end MilnorAlgDep.Heights.FunctionField
