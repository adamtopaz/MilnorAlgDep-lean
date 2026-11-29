module

public import MilnorAlgDep.Kronecker.RelativeLine.DegreeTwo

/-!
# Permuting the factors of the relative line

The product compatibility construction in Part A of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RelativeLine

variable {k : Type*} [Field k]

/-- A permutation preserving each secant difference modulo `J` induces a graded
integral Milnor automorphism fixing constants and permuting linear factor classes.
See Part A (The product in degree two) of `notes/relative-general.md`. Proof package J. -/
theorem permuteFactors [IsAlgClosed k] (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) (j : k ≃ k)
    (hj : ∀ a b : k, a ≠ b → ∃ u ∈ J, j a - j b = (u : k) * (a - b)) :
    ∃ φ : MilnorKRel (lineGroup J) ≃+* MilnorKRel (lineGroup J),
      MilnorKRel.IsGraded φ.toRingHom ∧
      (∀ a, φ (MilnorKRel.ι (lineGroup J) (.ofMul (factor a : (RatFunc k)ˣ ⧸ _))) =
        MilnorKRel.ι (lineGroup J) (.ofMul (factor (j a) : (RatFunc k)ˣ ⧸ _))) ∧
      ∀ c : kˣ, let x := Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c
                let z := MilnorKRel.ι (lineGroup J) (.ofMul (x : (RatFunc k)ˣ ⧸ _))
                φ z = z := by sorry

end MilnorAlgDep.Kronecker.RelativeLine
