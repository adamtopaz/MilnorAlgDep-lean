module

public import MilnorAlgDep.Heights.FunctionField.Evaluation
public import MilnorAlgDep.Heights.FunctionField.IntegralDefs
public import MilnorAlgDep.Heights.TameUnits

/-!
# Principal units, translates and projective lines

Stage II, Lemmas 7–11 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti AlgebraicGeometry MilnorKRel

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- A graded integral map matching primitive orders with either sign transports first-unit images.
Stage II, Lemma 7 of `notes/heights-function-fields.md` (FF5). -/
theorem firstUnits_of_orders
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) (a : Action k K l L) (ha : Orders (degOneEquiv φ hφ) a) :
    FirstUnits (degOneEquiv φ hφ) a.1 := by sorry

/-- Equal source residues of local units give target residues proportional by a nonzero constant.
Stage II, Lemma 7 of `notes/heights-function-fields.md` (FF5). -/
theorem matching_residues (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L)
    (ho : Orders u (π, 1)) (hu : FirstUnits u π) (W : Place k K)
    (x z : Kˣ) (y b : Lˣ) (hx : W.ord (x : K) = 0) (hz : W.ord (z : K) = 0)
    (hv : Kronecker.RationalCurve.value W (x : K) = Kronecker.RationalCurve.value W (z : K))
    (hy : u (x : PG k K) = (y : PG l L)) (hb : u (z : PG k K) = (b : PG l L)) :
    ∃ a : lˣ, Kronecker.RationalCurve.value (π W) (y : L) =
      algebraMap l (π W).ResidueField (a : l) * Kronecker.RationalCurve.value (π W) (b : L) :=
  by sorry

/-- The second function is an affine translate of the first with both coefficients
nonzero constants.
Stage II, Lemmas 8 and 10 of `notes/heights-function-fields.md`. -/
def AffinePair (y b : Lˣ) (l : Type*) [Field l] [Algebra l L] : Prop :=
  ∃ A B : lˣ, (b : L) = algebraMap l L (A : l) * (y : L) + algebraMap l L (B : l)

/-- Images of nonconstant functions and their translates by one form affine pairs
on representatives.
Stage II, Lemma 10 of `notes/heights-function-fields.md`. -/
def Translates (u : PG k K ≃* PG l L) : Prop :=
  ∀ (x z : Kˣ) (y b : Lˣ), x ∉ constUnits k K → (z : K) = 1 + (x : K) →
    u (x : PG k K) = (y : PG l L) → u (z : PG k K) = (b : PG l L) → AffinePair y b l

/-- A function with just one simple pole and its translate by one give an affine pair in the target.
Stage II, Lemma 8 of `notes/heights-function-fields.md` (FF5). -/
theorem simple_pole (hL : IsFunctionField l L) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) (P : Place k K) (x z : Kˣ) (y b : Lˣ)
    (hx : P.ord (x : K) = -1) (hr : (x : K) ∈ riemannRochSpace (WeilDivisor.ofPoint P))
    (hz : (z : K) = 1 + (x : K)) (hy : u (x : PG k K) = (y : PG l L))
    (hb : u (z : PG k K) = (b : PG l L)) : AffinePair y b l := by sorry

/-- Residue sampling extends the simple-pole affine identity to all nonconstant inputs.
Stage II, Lemma 10 of `notes/heights-function-fields.md` (FF5). -/
theorem sampled_translates [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) : Translates u := by sorry

/-- The translate property in both directions identifies all lines in the projective spaces.
Stage II, Lemma 11 of `notes/heights-function-fields.md` (FF5). -/
theorem lines_of_translates (u : PG k K ≃* PG l L) (h : Translates u)
    (hi : Translates u.symm) : Lines u := by sorry

end MilnorAlgDep.Heights.FunctionField
