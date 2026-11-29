module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Tactic.Linarith
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.MetricSpace.Lipschitz
public import MilnorAlgDep.Heights.Space

/-!
# Similarities of the zero-sum space

Classification of similarities on infinite index sets by extreme points and root stars,
as in Lemmas 4–5 of `notes/heights.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

variable {I J : Type*}

namespace Geometry

/-- Evaluation of the difference of two coordinate vectors. -/
private theorem root_apply (i j t : I) [DecidableEq I] :
    (root i j).val t = (if i = t then 1 else 0) - (if j = t then 1 else 0) := by
  simp [root, Finsupp.single_apply]

/-- A root with distinct labels is one exactly at its positive label. -/
private theorem root_head_iff {i j t : I} (hij : i ≠ j) :
    (root i j).val t = 1 ↔ t = i := by
  classical
  by_cases hi : i = t
  · subst t
    simp [root_apply, hij.symm]
  · by_cases hj : j = t <;> norm_num [root_apply, hi, hj, Ne.symm hi]

/-- A root with distinct labels is minus one exactly at its negative label. -/
private theorem root_tail_iff {i j t : I} (hij : i ≠ j) :
    (root i j).val t = -1 ↔ t = j := by
  classical
  by_cases hj : j = t
  · subst t
    simp [root_apply, hij]
  · by_cases hi : i = t <;> norm_num [root_apply, hi, hj, Ne.symm hj]

/-- Equality of two roots with distinct labels identifies their positive and negative labels. -/
private theorem root_labels {i j k l : I} (hij : i ≠ j) (hkl : k ≠ l)
    (h : root i j = root k l) : i = k ∧ j = l := by
  constructor
  · exact (root_head_iff hkl).mp (h ▸ (root_head_iff hij).mpr rfl)
  · exact (root_tail_iff hkl).mp (h ▸ (root_tail_iff hij).mpr rfl)

/-- A root in the zero-sum space is represented by two distinct labels. -/
private theorem isRoot_iff_exists (x : X I) :
    IsRoot x ↔ ∃ i j, i ≠ j ∧ x = root i j :=
  ⟨fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, Subtype.ext h⟩,
    fun ⟨i, j, hij, h⟩ ↦ ⟨i, j, hij, congrArg Subtype.val h⟩⟩

/-- The difference of coordinate vectors at distinct labels is a root. -/
private theorem isRoot_root {i j : I} (hij : i ≠ j) : IsRoot (root i j) :=
  ⟨i, j, hij, rfl⟩

/-- Negating a root exchanges its labels. -/
private theorem neg_root (i j : I) : -root i j = root j i := by
  apply Subtype.ext
  change -(Finsupp.single i 1 - Finsupp.single j 1) = _
  exact neg_sub _ _

/-- Root membership is invariant under negation. -/
private theorem isRoot_neg (x : X I) : IsRoot (-x) ↔ IsRoot x := by
  have forward : ∀ y : X I, IsRoot y → IsRoot (-y) := by
    intro y hy
    obtain ⟨i, j, hij, rfl⟩ := (isRoot_iff_exists y).mp hy
    rw [neg_root]
    exact isRoot_root hij.symm
  exact ⟨fun h ↦ neg_neg x ▸ forward _ h, forward x⟩

/-- The coordinates of a zero-sum vector sum to zero on its support. -/
private theorem coord_sum (x : X I) : ∑ i ∈ x.val.support, x.val i = 0 := by
  have h := LinearMap.mem_ker.mp x.property
  change Finsupp.linearCombination ℝ (fun _ : I ↦ (1 : ℝ)) x.val = 0 at h
  simpa only [Finsupp.linearCombination_apply, smul_eq_mul, mul_one, Finsupp.sum] using h

/-- The sum of the positive parts of the coordinates is the mass. -/
private theorem sum_pos_mass (x : X I) :
    ∑ i ∈ x.val.support, max (x.val i) 0 = mass x := by
  unfold mass Finsupp.sum
  have h (i : I) : 2 * max (x.val i) 0 = |x.val i| + x.val i := by
    by_cases hi : 0 ≤ x.val i
    · rw [max_eq_left hi, abs_of_nonneg hi]
      ring
    · rw [max_eq_right (le_of_not_ge hi), abs_of_neg (lt_of_not_ge hi)]
      ring
  rw [eq_div_iff (by norm_num : (2 : ℝ) ≠ 0), mul_comm, Finset.mul_sum]
  simp_rw [h]
  rw [Finset.sum_add_distrib, coord_sum, add_zero]

/-- Negation preserves mass. -/
private theorem mass_neg (x : X I) : mass (-x) = mass x := by
  unfold mass Finsupp.sum
  simp [Finsupp.support_neg]

/-- The absolute value of a single coordinate is bounded by the mass. -/
private theorem abs_coord_le_mass (x : X I) (i : I) : |x.val i| ≤ mass x := by
  classical
  have upper (y : X I) : y.val i ≤ mass y := by
    rw [← sum_pos_mass]
    by_cases hi : i ∈ y.val.support
    · exact (le_max_left _ _).trans (Finset.single_le_sum (fun j _ ↦ le_max_right _ _) hi)
    · rw [Finsupp.notMem_support_iff.mp hi]
      exact Finset.sum_nonneg (fun j _ ↦ le_max_right _ _)
  exact abs_le.mpr ⟨neg_le.mp (by simpa [mass_neg] using upper (-x)), upper x⟩

/-- A vector of mass zero has every coordinate zero. -/
private theorem eq_zero_of_mass_zero {x : X I} (h : mass x = 0) : x = 0 := by
  apply Subtype.ext
  ext i
  exact abs_eq_zero.mp (le_antisymm ((abs_coord_le_mass x i).trans_eq h) (abs_nonneg _))

/-- Mass is nonnegative. -/
private theorem mass_nonneg (x : X I) : 0 ≤ mass x :=
  div_nonneg (Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)) (by norm_num)

/-- Mass satisfies the triangle inequality. -/
private theorem mass_add_le (x y : X I) : mass (x + y) ≤ mass x + mass y := by
  classical
  let s := x.val.support ∪ y.val.support
  unfold mass
  change (x.val + y.val).sum _ / 2 ≤ x.val.sum _ / 2 + y.val.sum _ / 2
  rw [Finsupp.sum_of_support_subset _ Finsupp.support_add _ (fun _ _ ↦ abs_zero),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_left : x.val.support ⊆ s) _
      (fun _ _ ↦ abs_zero),
    Finsupp.sum_of_support_subset _ (Finset.subset_union_right : y.val.support ⊆ s) _
      (fun _ _ ↦ abs_zero),
    ← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun i _ ↦ abs_add_le _ _)) (by norm_num)

/-- A root with distinct labels has mass one. -/
private theorem mass_root {i j : I} (hij : i ≠ j) : mass (root i j) = 1 := by
  classical
  have hs : (root i j).val.support ⊆ {i, j} := by
    intro k hk
    by_contra h
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
    exact (Finsupp.mem_support_iff.mp hk) (by simp [root_apply, Ne.symm h.1, Ne.symm h.2])
  rw [mass, Finsupp.sum_of_support_subset _ hs _ (fun _ _ ↦ abs_zero)]
  norm_num [Finset.sum_insert, hij, root_apply, hij.symm]

/-- In the mass-one ball, a coordinate of one and a coordinate of minus one exhaust the mass and
determine a root. -/
private theorem eq_root_of_saturated {x : X I} (hx : mass x ≤ 1) {i j : I} (hij : i ≠ j)
    (hi : x.val i = 1) (hj : x.val j = -1) : x = root i j := by
  classical
  have hzero {k : I} (hki : k ≠ i) (hkj : k ≠ j) : x.val k = 0 := by
    by_cases hk : k ∈ x.val.support
    · have hs : {i, j, k} ⊆ x.val.support := by
        refine Finset.insert_subset (Finsupp.mem_support_iff.mpr (by simp [hi])) ?_
        exact Finset.insert_subset (Finsupp.mem_support_iff.mpr (by simp [hj]))
          (Finset.singleton_subset_iff.mpr hk)
      have hle := Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun t _ _ ↦ abs_nonneg (x.val t))
      simp [Finset.sum_insert, hij, Ne.symm hki, Ne.symm hkj, hi, hj] at hle
      change (∑ t ∈ x.val.support, |x.val t|) / 2 ≤ 1 at hx
      exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    · exact Finsupp.notMem_support_iff.mp hk
  apply Subtype.ext
  ext k
  by_cases hki : k = i
  · subst k
    simp [root_apply, hij.symm, hi]
  by_cases hkj : k = j
  · subst k
    simp [root_apply, hij, hj]
  simp [root_apply, hzero hki hkj, Ne.symm hki, Ne.symm hkj]

/-- The linear map that evaluates a zero-sum vector at one coordinate. -/
private def coord (i : I) : X I →ₗ[ℝ] ℝ :=
  (Finsupp.lapply i).comp (X I).subtype

/-- The coordinate linear map evaluates the underlying finitely supported family. -/
private theorem coord_apply (i : I) (x : X I) : coord i x = x.val i := rfl

/-- The difference of a coordinate vector with itself is zero. -/
private theorem root_self (i : I) : root i i = 0 := by
  apply Subtype.ext
  simp [root]

/-- For infinite index type, zero is the midpoint of two opposite roots and lies in their convex
hull. -/
private theorem zero_mem_root_hull [Infinite I] :
    (0 : X I) ∈ convexHull ℝ {x | IsRoot x} := by
  let i : I := Classical.arbitrary I
  obtain ⟨j, hji⟩ := exists_ne i
  have hi := subset_convexHull ℝ {x : X I | IsRoot x} (isRoot_root hji.symm)
  have hj := subset_convexHull ℝ {x : X I | IsRoot x} (isRoot_root hji)
  have h := (convex_convexHull ℝ {x : X I | IsRoot x}) hi hj
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simpa only [← neg_root i j, smul_neg, add_neg_cancel] using h

/-- For infinite index type, each vector of mass at most one belongs to the convex hull of the
roots. -/
private theorem mem_root_hull [Infinite I] {x : X I} (hx : mass x ≤ 1) :
    x ∈ convexHull ℝ {y | IsRoot y} := by
  classical
  let t := mass x
  let s := x.val.support
  let pos (i : I) := max (x.val i) 0
  let neg (i : I) := max (-x.val i) 0
  -- The transport weights have row totals `pos` and column totals `neg`.
  let w (p : I × I) := pos p.1 * neg p.2 / t
  by_cases ht : t = 0
  · rw [eq_zero_of_mass_zero ht]
    exact zero_mem_root_hull
  have ht' : 0 < t := lt_of_le_of_ne (mass_nonneg x) (Ne.symm ht)
  have hp : ∑ i ∈ s, pos i = t := sum_pos_mass x
  have hn : ∑ i ∈ s, neg i = t := by
    simpa [s, neg, t, mass_neg, Finsupp.support_neg] using sum_pos_mass (-x)
  have hrow (i : I) : ∑ j ∈ s, w (i, j) = pos i := by
    change ∑ j ∈ s, pos i * neg j / t = pos i
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.mul_sum, hn, mul_assoc, mul_inv_cancel₀ ht, mul_one]
  have hcol (j : I) : ∑ i ∈ s, w (i, j) = neg j := by
    change ∑ i ∈ s, pos i * neg j / t = neg j
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hp, ← div_eq_mul_inv, mul_div_cancel_left₀ _ ht]
  have htotal : ∑ p ∈ s ×ˢ s, w p = t := by simp_rw [Finset.sum_product, hrow, hp]
  have hsum : ∑ p ∈ s ×ˢ s, w p • root p.1 p.2 = x := by
    apply Subtype.ext
    ext k
    change coord k (∑ p ∈ s ×ˢ s, w p • root p.1 p.2) = x.val k
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, coord_apply, root_apply, mul_sub, Finset.sum_sub_distrib]
    have left : ∑ p ∈ s ×ˢ s, w p * (if p.1 = k then 1 else 0) = pos k := by
      rw [Finset.sum_product]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, hrow,
        Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hk
        simp [pos, Finsupp.notMem_support_iff.mp hk]
    have right : ∑ p ∈ s ×ˢ s, w p * (if p.2 = k then 1 else 0) = neg k := by
      rw [Finset.sum_product_right]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, hcol,
        Finset.sum_ite_eq']
      split
      · rfl
      · rename_i hk
        simp [neg, Finsupp.notMem_support_iff.mp hk]
    rw [left, right]
    by_cases hk : 0 ≤ x.val k
    · simp [pos, neg, max_eq_left hk, max_eq_right (neg_nonpos.mpr hk)]
    · simp [pos, neg, max_eq_right (le_of_not_ge hk),
        max_eq_left (neg_nonneg.mpr (le_of_not_ge hk))]
  -- The normalized weights give the center `t⁻¹ • x`. The remaining weight goes at zero.
  have hconv := convex_convexHull ℝ {y : X I | IsRoot y}
  have hcenter : (s ×ˢ s).centerMass w (fun p ↦ root p.1 p.2) ∈
      convexHull ℝ {y : X I | IsRoot y} := by
    refine hconv.centerMass_mem (fun p _ ↦ ?_) (htotal.symm ▸ ht') (fun p _ ↦ ?_)
    · exact div_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _)) ht'.le
    · by_cases h : p.1 = p.2
      · rw [h, root_self]
        exact zero_mem_root_hull
      · exact subset_convexHull ℝ _ (isRoot_root h)
  rw [Finset.centerMass, htotal, hsum] at hcenter
  have h := hconv hcenter zero_mem_root_hull (a := t) (b := 1 - t)
    ht'.le (sub_nonneg.mpr hx) (by ring)
  simpa only [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ ht, one_smul] using h

end Geometry

open Geometry

variable [Infinite I] [Infinite J]

/-- For an infinite index set, the extreme points of the mass unit ball are exactly the roots.
Part of Lemma 4 of `notes/heights.md` (package W1). -/
theorem extreme_iff (x : X I) :
    x ∈ ({a : X I | mass a ≤ 1} : Set _).extremePoints ℝ ↔ IsRoot x := by
  let ball : Set (X I) := {a | mass a ≤ 1}
  change x ∈ ball.extremePoints ℝ ↔ IsRoot x
  have hconv : Convex ℝ ball := by
    intro y hy z hz a b ha hb hab
    change mass y ≤ 1 at hy
    change mass z ≤ 1 at hz
    change mass (a • y + b • z) ≤ 1
    calc
      _ ≤ mass (a • y) + mass (b • z) := mass_add_le _ _
      _ = a * mass y + b * mass z := by rw [mass_smul, mass_smul, abs_of_nonneg ha,
        abs_of_nonneg hb]
      _ ≤ a + b := by
        simpa only [mul_one] using add_le_add
          (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)
      _ = 1 := hab
  have hull : convexHull ℝ {a : X I | IsRoot a} = ball := by
    refine Set.Subset.antisymm (convexHull_min ?_ hconv) (fun y hy ↦ mem_root_hull hy)
    intro y hy
    obtain ⟨i, j, hij, rfl⟩ := (isRoot_iff_exists y).mp hy
    exact (mass_root hij).le
  refine ⟨fun h ↦ extremePoints_convexHull_subset (hull.symm ▸ h), ?_⟩
  intro hx
  obtain ⟨i, j, hij, rfl⟩ := (isRoot_iff_exists x).mp hx
  refine mem_extremePoints_iff_left.mpr ⟨(mass_root hij).le, ?_⟩
  rintro y hy z hz ⟨a, b, ha, hb, hab, he⟩
  have upper (u : X I) (hu : u ∈ ball) (k : I) : |u.val k| ≤ 1 :=
    (abs_coord_le_mass u k).trans hu
  have sat {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) (h : a * u + b * v = 1) : u = 1 := by
    by_contra! hne
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hu hne) ha
    have hle := mul_le_mul_of_nonneg_left hv hb.le
    linarith
  have hc (k : I) : a * y.val k + b * z.val k = (root i j).val k := by
    simpa only [map_add, map_smul, smul_eq_mul, coord_apply] using congrArg (coord k) he
  have hi : (root i j).val i = 1 := (root_head_iff hij).mpr rfl
  have hj : (root i j).val j = -1 := (root_tail_iff hij).mpr rfl
  refine eq_root_of_saturated hy hij
    (sat (abs_le.mp (upper y hy i)).2 (abs_le.mp (upper z hz i)).2 ((hc i).trans hi)) ?_
  have hneg : a * -y.val j + b * -z.val j = 1 := by
    rw [mul_neg, mul_neg, ← neg_add, hc j, hj, neg_neg]
  have h := sat (neg_le.mp (abs_le.mp (upper y hy j)).1)
    (neg_le.mp (abs_le.mp (upper z hz j)).1) hneg
  linarith


omit [Infinite I] in
/-- Distinct roots differ by a root exactly when they share a head or a tail. Part of Lemma 5 of
`notes/heights.md` (package W1). -/
theorem root_difference {i j k l : I} (h₁ : i ≠ j) (h₂ : k ≠ l)
    (hne : (i, j) ≠ (k, l)) :
    IsRoot (root i j - root k l) ↔ i = k ∨ j = l := by
  classical
  constructor
  · intro h
    by_contra! hn
    obtain ⟨a, b, hab, he⟩ := (isRoot_iff_exists _).mp h
    have atLabel (t : I) : (root i j).val t - (root k l).val t = (root a b).val t :=
      congrArg (fun x : X I ↦ x.val t) he
    have hil : i ≠ l := by
      rintro rfl
      have hi := atLabel i
      simp only [root_apply, ite_true, ite_eq_right h₁.symm, ite_eq_right hn.1.symm] at hi
      split_ifs at hi <;> norm_num at hi
    have hi := atLabel i
    have hl := atLabel l
    simp [root_apply i j i, root_apply k l i, h₁.symm, hn.1.symm, hil.symm] at hi
    simp [root_apply i j l, root_apply k l l, h₂, hn.2, hil] at hl
    exact hil (((root_head_iff hab).mp hi.symm).trans ((root_head_iff hab).mp hl.symm).symm)
  · rintro (rfl | rfl)
    · have h : root i j - root i l = root l j := by
        apply Subtype.ext
        change (Finsupp.single i 1 - Finsupp.single j 1) -
          (Finsupp.single i 1 - Finsupp.single l 1) = Finsupp.single l 1 - Finsupp.single j 1
        abel
      rw [h]
      exact isRoot_root (fun e ↦ hne (by rw [e]))
    · have h : root i j - root k j = root i k := by
        apply Subtype.ext
        change (Finsupp.single i 1 - Finsupp.single j 1) -
          (Finsupp.single k 1 - Finsupp.single j 1) = Finsupp.single i 1 - Finsupp.single k 1
        abel
      rw [h]
      exact isRoot_root (fun e ↦ hne (by rw [e]))

namespace Geometry

open scoped Pointwise

omit [Infinite I] in
/-- A root belongs to the head star at its positive label. -/
private theorem root_mem_headStar {i j k : I} (hij : i ≠ j) :
    root i j ∈ headStar k ↔ i = k := by
  constructor
  · rintro ⟨l, hkl, h⟩
    exact (root_labels hij hkl h).1
  · rintro rfl
    exact ⟨j, hij, rfl⟩

omit [Infinite I] in
/-- A root belongs to the negative of the head star at its negative label. -/
private theorem root_mem_tailStar {i j k : I} (hij : i ≠ j) :
    root i j ∈ -headStar k ↔ j = k := by
  rw [← Set.neg_mem_neg, neg_neg, neg_root, root_mem_headStar hij.symm]

omit [Infinite I] in
/-- Roots with a shared positive label form a clique. -/
private theorem headStar_clique (i : I) : IsRootClique (headStar i) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨j, hij, rfl⟩
    exact isRoot_root hij
  · rintro x ⟨j, hij, rfl⟩ y ⟨k, hik, rfl⟩ h
    exact (root_difference hij hik (fun he ↦ h (congrArg (fun p : I × I ↦ root p.1 p.2) he))).mpr
      (Or.inl rfl)

omit [Infinite I] in
/-- Negating a clique of roots gives a clique. -/
private theorem neg_clique {S : Set (X I)} (hS : IsRootClique S) : IsRootClique (-S) := by
  refine ⟨fun x hx ↦ (isRoot_neg x).mp (hS.1 _ (Set.mem_neg.mp hx)), ?_⟩
  intro x hx y hy hxy
  have h : IsRoot (-y - -x) :=
    hS.2 (Set.mem_neg.mp hy) (Set.mem_neg.mp hx) (fun e ↦ hxy.symm (neg_injective e))
  rwa [neg_sub_neg] at h

omit [Infinite I] in
/-- If a clique contains two distinct roots with the same positive label, every root in that
clique has that positive label. -/
private theorem clique_subset_headStar {S : Set (X I)} (hS : IsRootClique S) {i j k : I}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hj : root i j ∈ S) (hk : root i k ∈ S) : S ⊆ headStar i := by
  intro x hx
  obtain ⟨a, b, hab, rfl⟩ := (isRoot_iff_exists _).mp (hS.1 x hx)
  rw [root_mem_headStar hab]
  by_contra hai
  have adj (l : I) (hil : i ≠ l) (hl : root i l ∈ S) : b = l := by
    have hp : (a, b) ≠ (i, l) := fun h ↦ hai (congrArg Prod.fst h)
    have he : root a b ≠ root i l := fun h ↦ hai (root_labels hab hil h).1
    exact ((root_difference hab hil hp).mp (hS.2 hx hl he)).resolve_left hai
  exact hjk ((adj j hij hj).symm.trans (adj k hik hk))

/-- For infinite index type, a clique containing a head star equals that star. -/
private theorem maximal_headStar (i : I) {T : Set (X I)} (hT : IsRootClique T)
    (h : headStar i ⊆ T) : T ⊆ headStar i := by
  classical
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({i, j} : Finset I)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact clique_subset_headStar hT hij.symm (Ne.symm hk.1) (Ne.symm hk.2)
    (h ⟨j, hij.symm, rfl⟩) (h ⟨k, Ne.symm hk.1, rfl⟩)

end Geometry

open scoped Pointwise

/-- For an infinite index set, the maximal root cliques are exactly the head and tail stars.
Part of Lemma 5 of `notes/heights.md` (package W1). -/
theorem maximal_stars (S : Set (X I)) :
    (IsRootClique S ∧ ∀ T, IsRootClique T → S ⊆ T → T ⊆ S) ↔
      ∃ i, S = headStar i ∨ S = (fun x ↦ -x) '' headStar i := by
  classical
  simp only [Set.image_neg_eq_neg]
  constructor
  · rintro ⟨hS, hmax⟩
    obtain ⟨x, hx⟩ : S.Nonempty := by
      let i : I := Classical.arbitrary I
      obtain ⟨j, hij⟩ := exists_ne i
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hsub : S ⊆ headStar i := h ▸ Set.empty_subset _
      have hj : root i j ∈ S := hmax _ (headStar_clique i) hsub ⟨j, hij.symm, rfl⟩
      simp [h] at hj
    obtain ⟨i, j, hij, rfl⟩ := (isRoot_iff_exists x).mp (hS.1 x hx)
    obtain ⟨y, hy, hyx⟩ : ∃ y ∈ S, y ≠ root i j := by
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({i, j} : Finset I)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      by_contra! h
      have hsub : S ⊆ headStar i := by
        intro z hz
        rw [h z hz]
        exact ⟨j, hij, rfl⟩
      exact hk.2 ((root_labels (Ne.symm hk.1) hij (h _ (hmax _ (headStar_clique i) hsub
        ⟨k, Ne.symm hk.1, rfl⟩))).2)
    obtain ⟨k, l, hkl, rfl⟩ := (isRoot_iff_exists y).mp (hS.1 y hy)
    have hp : (i, j) ≠ (k, l) := fun h ↦ hyx.symm (congrArg (fun p : I × I ↦ root p.1 p.2) h)
    rcases (root_difference hij hkl hp).mp (hS.2 hx hy hyx.symm) with rfl | rfl
    · have hjl : j ≠ l := fun h ↦ hp (Prod.ext rfl h)
      have hsub := clique_subset_headStar hS hij hkl hjl hx hy
      exact ⟨i, Or.inl (Set.Subset.antisymm hsub (hmax _ (headStar_clique i) hsub))⟩
    · have hik : i ≠ k := fun h ↦ hp (Prod.ext h rfl)
      have hx' : root j i ∈ -S := by simpa only [← neg_root i j, Set.neg_mem_neg] using hx
      have hy' : root j k ∈ -S := by simpa only [← neg_root k j, Set.neg_mem_neg] using hy
      have hsub := clique_subset_headStar (neg_clique hS) hij.symm hkl.symm hik hx' hy'
      have hsub' : S ⊆ -headStar j := by simpa only [neg_neg] using Set.neg_subset_neg.mpr hsub
      exact ⟨j, Or.inr (Set.Subset.antisymm hsub' (hmax _ (neg_clique (headStar_clique j)) hsub'))⟩
  · rintro ⟨i, rfl | rfl⟩
    · exact ⟨headStar_clique i, fun _ hT h ↦ maximal_headStar i hT h⟩
    · refine ⟨neg_clique (headStar_clique i), fun T hT h ↦ ?_⟩
      have h' : headStar i ⊆ -T := by simpa only [neg_neg] using Set.neg_subset_neg.mpr h
      simpa only [neg_neg] using Set.neg_subset_neg.mpr (maximal_headStar i (neg_clique hT) h')

namespace Geometry

/-- A root clique that is maximal under inclusion. -/
private def IsMaxRootClique {α : Type*} (S : Set (X α)) : Prop :=
  IsRootClique S ∧ ∀ T, IsRootClique T → S ⊆ T → T ⊆ S

omit [Infinite I] [Infinite J] in
/-- A linear equivalence preserving roots in both directions carries maximal root cliques to
maximal root cliques. -/
private theorem image_maxClique (A : X I ≃ₗ[ℝ] X J)
    (hr : ∀ x, IsRoot (A x) ↔ IsRoot x) {S : Set (X I)} (hS : IsMaxRootClique S) :
    IsMaxRootClique (A '' S) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    exact (hr x).mpr (hS.1.1 x hx)
  · rintro y ⟨x, hx, rfl⟩ y' ⟨x', hx', rfl⟩ hne
    rw [← map_sub]
    exact (hr _).mpr (hS.1.2 hx hx' (fun e ↦ hne (congrArg A e)))
  · intro T hT hsub y hy
    have hpre : IsRootClique (A ⁻¹' T) := by
      refine ⟨fun x hx ↦ (hr x).mp (hT.1 _ hx), ?_⟩
      intro x hx x' hx' hne
      exact (hr _).mp (by rw [map_sub]; exact hT.2 hx hx' (fun e ↦ hne (A.injective e)))
    obtain ⟨x, rfl⟩ := A.surjective y
    exact ⟨x, hS.2 _ hpre (fun z hz ↦ hsub ⟨z, hz, rfl⟩) hy, rfl⟩

omit [Infinite I] [Infinite J] in
/-- A linear equivalence carries the negative of a set to the negative of its image. -/
private theorem image_neg_set (A : X I ≃ₗ[ℝ] X J) (S : Set (X I)) :
    A '' (-S) = -(A '' S) := by
  simp only [← Set.image_neg_eq_neg, Set.image_image, map_neg]

/-- For infinite index type, a head star determines its label. -/
private theorem headStar_injective {α : Type*} [Infinite α] :
    Function.Injective (headStar : α → Set (X α)) := by
  intro i k he
  obtain ⟨j, hji⟩ := exists_ne i
  exact (root_mem_headStar hji.symm).mp (he ▸ ⟨j, hji.symm, rfl⟩)

/-- For infinite index type, a head star differs from the negative of every head star. -/
private theorem headStar_ne_tailStar {α : Type*} [Infinite α] (i j : α) :
    headStar i ≠ -headStar j := by
  classical
  intro he
  obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset ({i, j} : Finset α)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  exact hk.2 ((root_mem_tailStar (Ne.symm hk.1)).mp (he ▸ ⟨k, Ne.symm hk.1, rfl⟩))

/-- For infinite index types, if a root-preserving linear equivalence sends one head star to a
head star, it does so for every head star. -/
private theorem head_images (A : X I ≃ₗ[ℝ] X J) (hr : ∀ x, IsRoot (A x) ↔ IsRoot x)
    {i₀ : I} {j₀ : J} (h₀ : A '' headStar i₀ = headStar j₀) (i : I) :
    ∃ j, A '' headStar i = headStar j := by
  have hmax := (maximal_stars (headStar i)).mpr ⟨i, Or.inl rfl⟩
  obtain ⟨j, hj | hj⟩ := (maximal_stars _).mp (image_maxClique A hr hmax)
  · exact ⟨j, hj⟩
  rw [Set.image_neg_eq_neg] at hj
  exfalso
  by_cases he : j₀ = j
  · subst j
    rw [← h₀, ← image_neg_set] at hj
    exact headStar_ne_tailStar i i₀ (A.injective.image_injective hj)
  · have h₁ : root j₀ j ∈ A '' headStar i₀ := by
      rw [h₀]
      exact (root_mem_headStar he).mpr rfl
    have h₂ : root j₀ j ∈ A '' headStar i := by
      rw [hj]
      exact (root_mem_tailStar he).mpr rfl
    obtain ⟨x, hx, hx'⟩ := h₁
    obtain ⟨y, hy, hy'⟩ := h₂
    have e : x = y := A.injective (hx'.trans hy'.symm)
    obtain ⟨k, hik, rfl⟩ := hx
    have hi : i₀ = i := (root_mem_headStar hik).mp (e.symm ▸ hy)
    exact headStar_ne_tailStar j₀ j (h₀.symm.trans (hi ▸ hj : A '' headStar i₀ = _))

/-- For infinite source and target index sets, the images of all head stars under a
root-preserving linear equivalence taking head stars to head stars define a bijection on the
labels. -/
private theorem perm_of_head_images (A : X I ≃ₗ[ℝ] X J)
    (hr : ∀ x, IsRoot (A x) ↔ IsRoot x) (hh : ∀ i, ∃ j, A '' headStar i = headStar j) :
    ∃ π : I ≃ J, ∀ i, A '' headStar i = headStar (π i) := by
  classical
  choose f hf using hh
  have hinj : Function.Injective f := by
    intro i j he
    exact headStar_injective (A.injective.image_injective
      ((hf i).trans ((congrArg headStar he).trans (hf j).symm)))
  have hsurj : Function.Surjective f := by
    intro j
    have hr' (y : X J) : IsRoot (A.symm y) ↔ IsRoot y := by
      simpa only [A.apply_symm_apply] using (hr (A.symm y)).symm
    have hmax := (maximal_stars (headStar j)).mpr ⟨j, Or.inl rfl⟩
    have hcancel : A '' (A.symm '' headStar j) = headStar j := by
      simp [Set.image_image]
    obtain ⟨i, hi | hi⟩ := (maximal_stars _).mp (image_maxClique A.symm hr' hmax)
    · have himage := congrArg (Set.image A) hi
      rw [hcancel, hf] at himage
      exact ⟨i, headStar_injective himage.symm⟩
    · rw [Set.image_neg_eq_neg] at hi
      have himage := congrArg (Set.image A) hi
      rw [hcancel, image_neg_set, hf] at himage
      exact (headStar_ne_tailStar _ _ himage).elim
  exact ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, hf⟩

omit [Infinite I] [Infinite J] in
/-- A root-preserving linear equivalence acting by a given bijection on head stars acts by that
bijection on both labels of a root. -/
private theorem image_root_of_heads (A : X I ≃ₗ[ℝ] X J) (π : I ≃ J)
    (hr : ∀ x, IsRoot (A x) ↔ IsRoot x) (hh : ∀ i, A '' headStar i = headStar (π i))
    (i j : I) : A (root i j) = root (π i) (π j) := by
  by_cases hij : i = j
  · subst j
    rw [root_self, root_self, map_zero]
  have hi : A (root i j) ∈ headStar (π i) := by
    rw [← hh]
    exact ⟨_, (root_mem_headStar hij).mpr rfl, rfl⟩
  have hj : A (root i j) ∈ -headStar (π j) := by
    rw [← hh, ← image_neg_set]
    exact ⟨_, (root_mem_tailStar hij).mpr rfl, rfl⟩
  obtain ⟨a, b, hab, he⟩ := (isRoot_iff_exists _).mp ((hr _).mpr (isRoot_root hij))
  rw [he, root_mem_headStar hab] at hi
  rw [he, root_mem_tailStar hab] at hj
  rw [he, hi, hj]

omit [Infinite I] in
/-- The differences from a fixed coordinate vector express each zero-sum vector as a finite
linear combination. -/
private theorem sum_roots (x : X I) (o : I) :
    ∑ i ∈ x.val.support, x.val i • root i o = x := by
  classical
  apply Subtype.ext
  ext k
  change coord k (∑ i ∈ x.val.support, x.val i • root i o) = x.val k
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, coord_apply, root_apply, mul_sub, Finset.sum_sub_distrib]
  have hzero : (∑ i ∈ x.val.support, x.val i * (if o = k then 1 else 0)) = 0 := by
    rw [← Finset.sum_mul, coord_sum, zero_mul]
  rw [hzero, sub_zero]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split
  · rfl
  · rename_i hk
    exact (Finsupp.notMem_support_iff.mp hk).symm

omit [Infinite I] [Infinite J] in
/-- A root-preserving linear equivalence acting by a bijection on head stars permutes all
coordinates by that bijection. -/
private theorem coords_of_heads (A : X I ≃ₗ[ℝ] X J) (π : I ≃ J)
    (hr : ∀ x, IsRoot (A x) ↔ IsRoot x) (hh : ∀ i, A '' headStar i = headStar (π i))
    (x : X I) (i : I) : (A x).val (π i) = x.val i := by
  classical
  have hroot (a b : I) : (A (root a b)).val (π i) = (root a b).val i := by
    rw [image_root_of_heads A π hr hh]
    simp only [root_apply, π.apply_eq_iff_eq]
  have hsum := congrArg (fun y ↦ (A y).val (π i)) (sum_roots x i)
  change coord (π i) (A (∑ a ∈ x.val.support, x.val a • root a i)) = _ at hsum
  simp only [map_sum, map_smul, smul_eq_mul, coord_apply, hroot] at hsum
  rw [← hsum]
  have h := congrArg (coord i) (sum_roots x i)
  simpa only [map_sum, map_smul, smul_eq_mul, coord_apply] using h

omit [Infinite I] [Infinite J] in
/-- A linear equivalence satisfying the signed coordinate rule maps a root by the label bijection
and exchanges its labels for negative sign. -/
private theorem root_image_of_coords (A : X I ≃ₗ[ℝ] X J) (π : I ≃ J) (s : ℤˣ)
    (h : ∀ x i, (A x).val (π i) = (s : ℤ) * x.val i) (i j : I) :
    A (root i j) = if s = 1 then root (π i) (π j) else root (π j) (π i) := by
  classical
  apply Subtype.ext
  ext k
  obtain ⟨k, rfl⟩ := π.surjective k
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [root_apply] using h (root i j) k
  · calc
      (A (root i j)).val (π k) = -(root i j).val k := by simpa using h (root i j) k
      _ = (root j i).val k := congrArg (coord k) (neg_root i j)
      _ = _ := by simp [root_apply]

/-- For infinite index types, the signed coordinate rule determines the bijection and sign of a
linear equivalence. -/
private theorem unique_pair (A : X I ≃ₗ[ℝ] X J) (g g' : (I ≃ J) × ℤˣ)
    (h : ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * x.val i)
    (h' : ∀ x i, (A x).val (g'.1 i) = (g'.2 : ℤ) * x.val i) : g = g' := by
  classical
  have himage (π : I ≃ J) (s : ℤˣ) (hs : ∀ x i, (A x).val (π i) = (s : ℤ) * x.val i)
      (i : I) : A '' headStar i = if s = 1 then headStar (π i) else -headStar (π i) := by
    ext y
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp only [ite_true]
      constructor
      · rintro ⟨x, ⟨j, hij, rfl⟩, rfl⟩
        rw [root_image_of_coords A π 1 hs, ite_eq_left rfl]
        exact ⟨π j, fun e ↦ hij (π.injective e), rfl⟩
      · rintro ⟨j, hij, rfl⟩
        obtain ⟨j, rfl⟩ := π.surjective j
        exact ⟨root i j, ⟨j, fun e ↦ hij (congrArg π e), rfl⟩, by
          rw [root_image_of_coords A π 1 hs, ite_eq_left rfl]⟩
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp only [ite_eq_right hne, Set.mem_neg]
      constructor
      · rintro ⟨x, ⟨j, hij, rfl⟩, rfl⟩
        rw [root_image_of_coords A π (-1) hs, ite_eq_right hne, neg_root]
        exact ⟨π j, fun e ↦ hij (π.injective e), rfl⟩
      · intro hy
        obtain ⟨j, hij, he⟩ := hy
        obtain ⟨j, rfl⟩ := π.surjective j
        refine ⟨root i j, ⟨j, fun e ↦ hij (congrArg π e), rfl⟩, ?_⟩
        rw [root_image_of_coords A π (-1) hs, ite_eq_right hne, ← neg_root, ← he, neg_neg]
  have hs : g.2 = g'.2 := by
    have eq := (himage g.1 g.2 h (Classical.arbitrary I)).symm.trans
      (himage g'.1 g'.2 h' (Classical.arbitrary I))
    rcases Int.units_eq_one_or g.2 with hg | hg <;>
      rcases Int.units_eq_one_or g'.2 with hg' | hg'
    · exact hg.trans hg'.symm
    · exact (headStar_ne_tailStar _ _ (by simpa [hg, hg'] using eq)).elim
    · exact (headStar_ne_tailStar _ _ (by simpa [hg, hg'] using eq.symm)).elim
    · exact hg.trans hg'.symm
  refine Prod.ext (Equiv.ext (fun i ↦ ?_)) hs
  have eq := (himage g.1 g.2 h i).symm.trans (himage g'.1 g'.2 h' i)
  rw [← hs] at eq
  split at eq
  · exact headStar_injective eq
  · exact headStar_injective (neg_injective eq)

end Geometry

/-- For infinite source and target index sets, a linear equivalence preserving the roots
in both directions acts by a unique signed permutation.
Part of Lemma 5 of `notes/heights.md` (package W1). -/
theorem root_stars (A : X I ≃ₗ[ℝ] X J) (hr : ∀ x, IsRoot (A x) ↔ IsRoot x) :
    ∃! g : (I ≃ J) × ℤˣ, ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * x.val i := by
  suffices hex : ∃ g : (I ≃ J) × ℤˣ, ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * x.val i by
    obtain ⟨g, hg⟩ := hex
    exact ⟨g, hg, fun g' hg' ↦ unique_pair A g' g hg' hg⟩
  let i₀ : I := Classical.arbitrary I
  have hmax := (maximal_stars (headStar i₀)).mpr ⟨i₀, Or.inl rfl⟩
  obtain ⟨j, hj | hj⟩ := (maximal_stars _).mp (image_maxClique A hr hmax)
  · obtain ⟨π, hπ⟩ := perm_of_head_images A hr (head_images A hr hj)
    exact ⟨(π, 1), fun x i ↦ by simpa using coords_of_heads A π hr hπ x i⟩
  · let B := A.trans (LinearEquiv.neg ℝ)
    have hB (x : X I) : IsRoot (B x) ↔ IsRoot x := (isRoot_neg (A x)).trans (hr x)
    have hj' : B '' headStar i₀ = headStar j := by
      change (fun x ↦ -A x) '' headStar i₀ = _
      calc
        _ = (fun y : X J ↦ -y) '' (A '' headStar i₀) := (Set.image_image _ _ _).symm
        _ = _ := by rw [hj, Set.image_neg_eq_neg, Set.image_neg_eq_neg, neg_neg]
    obtain ⟨π, hπ⟩ := perm_of_head_images B hB (head_images B hB hj')
    refine ⟨(π, -1), fun x i ↦ ?_⟩
    have he := coords_of_heads B π hB hπ x i
    change -(A x).val (π i) = x.val i at he
    simpa using neg_eq_iff_eq_neg.mp he

omit [Infinite I] [Infinite J] in
/-- An additive mass similarity is homogeneous over the real numbers. Part of Lemma 5 of
`notes/heights.md` (package W1). -/
theorem similarity_smul (A : X I ≃+ X J) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, mass (A x) = c * mass x) (r : ℝ) (x : X I) :
    A (r • x) = r • A x := by
  apply Subtype.ext
  ext i
  let K : NNReal := ⟨c * mass x, mul_nonneg hc.le (mass_nonneg x)⟩
  let f (t : ℝ) := (A (t • x)).val i
  let g (t : ℝ) := t * (A x).val i
  have hf : LipschitzWith K f := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [Real.dist_eq, Real.dist_eq]
    change |(A (s • x) - A (t • x)).val i| ≤ (c * mass x) * |s - t|
    rw [← map_sub, ← sub_smul]
    calc
      _ ≤ mass (A ((s - t) • x)) := abs_coord_le_mass _ _
      _ = _ := by
        rw [h, mass_smul]
        ring
  have hg : Continuous g := continuous_id.mul continuous_const
  have hrat : f ∘ ((↑) : ℚ → ℝ) = g ∘ ((↑) : ℚ → ℝ) := by
    funext q
    have he : A ((q : ℝ) • x) = (q : ℝ) • A x := by
      simpa only [Rat.cast_smul_eq_qsmul] using map_rat_smul A q x
    exact congrArg (coord i) he
  exact congr_fun (Rat.denseRange_cast.equalizer hf.continuous hg hrat) r

/-- For infinite source and target index sets, an additive mass similarity of positive
ratio acts by a unique signed permutation at that ratio.
Part of Lemma 5 of `notes/heights.md` (package W1). -/
theorem additive_similarity (A : X I ≃+ X J) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, mass (A x) = c * mass x) :
    ∃! g : (I ≃ J) × ℤˣ, ∀ x i, (A x).val (g.1 i) = (g.2 : ℤ) * c * x.val i := by
  let L : X I ≃ₗ[ℝ] X J := { A with map_smul' := similarity_smul A hc h }
  let B : X I ≃ₗ[ℝ] X J := L.trans (LinearEquiv.smulOfNeZero ℝ _ c⁻¹ (inv_ne_zero hc.ne'))
  have hB (x : X I) : B x = c⁻¹ • A x := rfl
  have hmass (x : X I) : mass (B x) = mass x := by
    rw [hB, mass_smul, abs_of_pos (inv_pos.mpr hc), h, ← mul_assoc, inv_mul_cancel₀ hc.ne',
      one_mul]
  let source : Set (X I) := {a | mass a ≤ 1}
  let target : Set (X J) := {a | mass a ≤ 1}
  have himage : B '' source = target := by
    ext y
    obtain ⟨x, rfl⟩ := B.surjective y
    rw [B.injective.mem_set_image]
    change mass x ≤ 1 ↔ mass (B x) ≤ 1
    rw [hmass]
  have hroots (x : X I) : IsRoot (B x) ↔ IsRoot x := by
    rw [← extreme_iff (B x), ← extreme_iff x]
    change B x ∈ target.extremePoints ℝ ↔ x ∈ source.extremePoints ℝ
    rw [← himage, ← image_extremePoints B, B.injective.mem_set_image]
  refine (existsUnique_congr (fun g ↦ ?_)).mp (root_stars B hroots)
  have hcoord (x : X I) (i : J) : (A x).val i = c * (B x).val i := by
    change coord i (A x) = c * coord i (B x)
    rw [hB, map_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  constructor
  · intro hg x i
    rw [hcoord, hg]
    ring
  · intro hg x i
    apply mul_left_cancel₀ hc.ne'
    rw [← hcoord, hg]
    ring

end MilnorAlgDep.Heights
