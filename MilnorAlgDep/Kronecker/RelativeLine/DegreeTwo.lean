module

public import MilnorAlgDep.Kronecker.RelativeLine.Factors
public import MilnorAlgDep.Kronecker.Integral.Relative.Tame

/-!
# Degree two on the relative rational line

The integral direct sum decomposition in Part A of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RelativeLine

variable {k : Type*} [Field k]

/-- The additive group of the degree-two component of the integral relative Milnor ring.
See the product calculation in Part A of `notes/relative-general.md`. -/
abbrev M₂ {F : Type*} [Field F] (J : Subgroup Fˣ) : Type _ := ↥(MilnorKRel.grade J 2)

/-- A direct sum of copies of an additive group indexed by `ι`. Part A of
`notes/relative-general.md` uses one copy of the constant quotient per affine point. -/
abbrev copies (ι A : Type*) [AddCommGroup A] := ι →₀ A

/-- Insert an element into one summand of the direct sum in the degree-two calculation
of Part A of `notes/relative-general.md`. -/
def singleCopy {ι A : Type*} [AddCommGroup A] (i : ι) (a : A) : copies ι A :=
  Finsupp.single i a

/-- Split degree two into the constant part and one copy of the constant unit
quotient per affine point, with the mixed symbol giving the inverse coordinate.
See Part A (The product in degree two) of `notes/relative-general.md`. Proof package F. -/
theorem lineDegreeTwo [IsAlgClosed k] (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) :
    ∃ d : M₂ (lineGroup J) ≃+ M₂ J × (copies k (Additive (kˣ ⧸ J))),
      (∀ z : M₂ J, (d.symm (z, 0) : MilnorKRel (lineGroup J)) =
        MilnorKRel.map (algebraMap k (RatFunc k)) (H₀ := J) (H := lineGroup J)
          (Subgroup.le_comap_map _ _) z) ∧
      ∀ (a : k) (c : kˣ), (d.symm (0, singleCopy a (.ofMul (c : kˣ ⧸ J))) :
        MilnorKRel (lineGroup J)) = MilnorKRel.symbol (lineGroup J) (factor a)
          (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c) := by sorry

end MilnorAlgDep.Kronecker.RelativeLine
