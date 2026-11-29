module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The real zero-sum space

The finitely supported zero-sum space and roots used in the section `Similarities of the zero-sum
space` of `notes/heights.md` (Lemmas 4–5).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

/-- The real vector space of finitely supported families on `I` whose sum is zero. Used in
“Similarities of the zero-sum space” in `notes/heights.md`. -/
abbrev X (I : Type*) :=
  LinearMap.ker (Finsupp.linearCombination ℝ (fun _ : I ↦ (1 : ℝ)))

/-- The mass of a zero-sum family, equal to half the sum of the absolute values of its
coordinates. Used in “Similarities of the zero-sum space” in `notes/heights.md`. -/
def mass {I : Type*} (x : X I) : ℝ := x.val.sum (fun _ a ↦ |a|) / 2

/-- A root is the difference of two coordinate vectors with distinct indices. Used in
“Similarities of the zero-sum space” in `notes/heights.md`. -/
def IsRoot {I : Type*} (x : X I) : Prop :=
  ∃ i j : I, i ≠ j ∧ x.val = Finsupp.single i 1 - Finsupp.single j 1

variable {I : Type*} [Infinite I]

/-- The difference of the `i`-th and `j`-th coordinate vectors in the zero-sum space. It is zero
when the indices coincide. Used in “Similarities of the zero-sum space” in `notes/heights.md`. -/
def root (i j : I) : X I :=
  ⟨Finsupp.single i 1 - Finsupp.single j 1, by simp [LinearMap.mem_ker]⟩

/-- A set of roots in which the difference of any two distinct members is a root. Used in
“Similarities of the zero-sum space” in `notes/heights.md`. -/
def IsRootClique (S : Set (X I)) : Prop :=
  (∀ x ∈ S, IsRoot x) ∧ S.Pairwise (fun x y ↦ IsRoot (x - y))

/-- The set of roots with positive coordinate at `i`. Used in “Similarities of the zero-sum
space” in `notes/heights.md`. -/
def headStar (i : I) : Set (X I) := {x | ∃ j, i ≠ j ∧ x = root i j}

end MilnorAlgDep.Heights
