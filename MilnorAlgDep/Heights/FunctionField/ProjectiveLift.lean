module

public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import MilnorAlgDep.Heights.FunctionField.Counts

/-!
# Lifting projective collineations

Stage II, Lemmas 11–12 of `notes/heights-function-fields.md`. The lift uses
projective incidence and multiplication on classes of field units.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The field-valued map induces the given action on all nonzero projective classes.
Stage II, Lemma 12 of `notes/heights-function-fields.md`. -/
def Represents (u : PG k K ≃* PG l L) (f : K → L) : Prop :=
  ∀ x : Kˣ, ∃ y : Lˣ, (y : L) = f (x : K) ∧ u (x : PG k K) = (y : PG l L)

attribute [local instance] RingHomInvPair.of_ringEquiv
  RingHomInvPair.of_ringEquiv_symm

/-- A bijection fixing zero and carrying affine lines with their directions is semilinear.
Stage II, Lemma 12 of `notes/heights-function-fields.md` (FF6). -/
theorem affine_chart_lift {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module l W] (hd : ∃ a b : V, LinearIndependent k ![a, b])
    (f : V ≃ W) (h0 : f 0 = 0)
    (hp : ∀ a v : V, f '' (Set.range fun t : k ↦ a + t • v) =
      Set.range fun t : l ↦ f a + t • f v) :
    ∃ (θ : k ≃+* l) (S : V ≃ₛₗ[(θ : k →+* l)] W), ∀ x, S x = f x := by sorry

/-- A multiplicative collineation has a semilinear lift over a constant-field isomorphism,
fixing one.
Stage II, Lemma 12 of `notes/heights-function-fields.md` (FF6). -/
theorem semilinear_lift (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃ (θ : k ≃+* l) (S : K ≃ₛₗ[(θ : k →+* l)] L), S 1 = 1 ∧ Represents u S := by sorry

/-- A multiplicative collineation is induced by a unique field isomorphism.
Stage II, Lemma 12 of `notes/heights-function-fields.md` (FF6). -/
theorem field_of_lines (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃! σ : K ≃+* L, Represents u σ := by sorry

end MilnorAlgDep.Heights.FunctionField
