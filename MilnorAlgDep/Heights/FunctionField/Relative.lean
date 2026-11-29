module

public import MilnorAlgDep.Heights.FunctionField.IntegralDefs
public import MilnorAlgDep.Heights.Relative
public import TauCeti.FieldTheory.FunctionField.Place.Approximation

/-!
# Relative descent over finite constants

Stage II, Lemmas 6 and 13–14 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti MilnorKRel

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]
variable {H : Subgroup Kˣ} {J : Subgroup Lˣ}

/-- The units of the exact finite constant field are precisely the field’s multiplicative torsion.
Stage II, Lemmas 6 and 13 of `notes/heights-function-fields.md` (FF7). -/
theorem constUnits_eq_mu [Finite k] (exK : IsIntegrallyClosedIn k K) :
    constUnits k K = Mu K := by sorry

/-- Every unit is a ratio of principal units at two distinct places.
Stage II, Lemma 13 of `notes/heights-function-fields.md` (FF7). -/
theorem two_place_factor (hK : IsFunctionField k K) (x : Kˣ) :
    ∃ (P W : Place k K) (a : Kˣ), P ≠ W ∧ a ∈ MilnorK.principalUnits P.valuation ∧
      a * x ∈ MilnorK.principalUnits W.valuation := by sorry

/-- A graded automorphism trivial on degree one modulo all constants is the identity.
Stage II, Lemma 13 of `notes/heights-function-fields.md` (FF7). -/
theorem no_twist (hK : IsFunctionField k K) (hH : H ≤ constUnits k K)
    (φ : MilnorKRel H ≃+* MilnorKRel H) (hφ : IsGraded φ.toRingHom)
    (hid : ∀ (x y : Kˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H) →
      (x : PG k K) = (y : PG k K)) : φ = RingEquiv.refl _ := by sorry

/-- A field isomorphism restricts to an isomorphism of the exact finite constant fields.
Stage II, Lemma 14 of `notes/heights-function-fields.md` (FF7). -/
theorem field_constants [Finite k] [Finite l] (exK : IsIntegrallyClosedIn k K)
    (exL : IsIntegrallyClosedIn l L) (σ : K ≃+* L) :
    ∃ θ : k ≃+* l, ∀ a, σ (algebraMap k K a) = algebraMap l L (θ a) := by sorry

end MilnorAlgDep.Heights.FunctionField
