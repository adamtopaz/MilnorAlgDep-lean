module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Analysis.Convex.Extreme
public import MilnorAlgDep.Heights.Space

/-!
# Similarities of the zero-sum space

Classification of similarities by extreme points and root stars, as in Lemmas 4–5 of
`notes/heights.md`.
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

variable {I J : Type*} [Infinite I] [Infinite J]

/-- The extreme points of the mass-one ball are exactly the roots. Part of Lemma 4 of
`notes/heights.md` (package W1). -/
theorem extreme_iff (x : X I) :
    x ∈ ({a : X I | mass a ≤ 1} : Set _).extremePoints ℝ ↔ IsRoot x := by sorry

/-- Distinct roots differ by a root exactly when they share a head or a tail. Part of Lemma 5 of
`notes/heights.md` (package W1). -/
theorem root_difference {i j k l : I} (h₁ : i ≠ j) (h₂ : k ≠ l)
    (hne : (i, j) ≠ (k, l)) :
    IsRoot (root i j - root k l) ↔ i = k ∨ j = l := by sorry

/-- The maximal cliques of roots are the head and tail stars. Part of Lemma 5 of
`notes/heights.md` (package W1). -/
theorem maximal_stars (S : Set (X I)) :
    (IsRootClique S ∧ ∀ T, IsRootClique T → S ⊆ T → T ⊆ S) ↔
      ∃ i, S = headStar i ∨ S = (fun x ↦ -x) '' headStar i := by sorry

/-- A linear equivalence preserving the roots in both directions acts by a unique signed
permutation of the coordinates. Part of Lemma 5 of `notes/heights.md` (package W1). -/
theorem root_stars (A : X I ≃ₗ[ℝ] X J) (hr : ∀ x, IsRoot (A x) ↔ IsRoot x) :
    ∃! g : (I ≃ J) × ℤˣ, ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * x.val i := by sorry

/-- An additive mass similarity is homogeneous over the real numbers. Part of Lemma 5 of
`notes/heights.md` (package W1). -/
theorem similarity_smul (A : X I ≃+ X J) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, mass (A x) = c * mass x) (r : ℝ) (x : X I) :
    A (r • x) = r • A x := by sorry

/-- An additive mass similarity acts by a unique signed permutation and the given positive
scale. Part of Lemma 5 of `notes/heights.md` (package W1). -/
theorem additive_similarity (A : X I ≃+ X J) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, mass (A x) = c * mass x) :
    ∃! g : (I ≃ J) × ℤˣ, ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * c * x.val i := by sorry

end MilnorAlgDep.Heights
