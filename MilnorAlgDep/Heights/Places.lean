module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Localization.FractionRing
public import MilnorAlgDep.Heights.Geometry
public import MilnorAlgDep.Heights.Realification

/-!
# The place correspondence from height

Extension of height similarities and the place correspondence A1 (Lemmas 3 and 6 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open scoped BigOperators TensorProduct

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Places

/-- The logarithm vectors span the real zero-sum space of places. -/
private theorem log_span :
    Submodule.span ℝ (Set.range (logVector K)) = ⊤ := by
  obtain ⟨E, hE, _⟩ := log_realification (K := K)
  refine Submodule.eq_top_iff'.mpr fun z ↦ ?_
  obtain ⟨t, rfl⟩ := E.surjective z
  induction t using TensorProduct.inductionOn with
  | tmul r x =>
    rw [← mul_one r, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, hE]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self x))
  | add a b ha hb => exact map_add E a b ▸ Submodule.add_mem _ ha hb

/-- The mass of a finite linear combination is continuous in its real coefficients. -/
private theorem continuous_mass_sum {I ι : Type*} [Fintype ι] (z : ι → X I) :
    Continuous (fun r : ι → ℝ ↦ mass (∑ i, r i • z i)) := by
  classical
  -- This support bound works for every tuple of coefficients.
  let s := Finset.univ.biUnion fun i ↦ (z i).val.support
  have heval (r : ι → ℝ) (j : I) :
      (∑ i, r i • z i).val j = ∑ i, r i * (z i).val j := by
    simp [smul_eq_mul]
  have hsupport (r : ι → ℝ) : (∑ i, r i • z i).val.support ⊆ s := by
    intro j hj
    by_contra hnot
    apply Finsupp.mem_support_iff.mp hj
    rw [heval]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hji : j ∉ (z i).val.support :=
      fun hmem ↦ hnot (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
    rw [Finsupp.notMem_support_iff.mp hji, mul_zero]
  have hmass (r : ι → ℝ) :
      mass (∑ i, r i • z i) = (∑ j ∈ s, |∑ i, r i * (z i).val j|) / 2 := by
    simp only [mass, Finsupp.sum_of_support_subset _ (hsupport r) _ (fun _ _ ↦ abs_zero), heval]
  simp_rw [hmass]
  exact (continuous_finsetSum s fun j _ ↦
    (continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_apply i).mul continuous_const).abs).div_const 2

/-- A linear equivalence scaling the mass of every group logarithm scales the mass of all their
finite real linear combinations by the same factor. -/
private theorem mass_sum_log (A : X (Places K) ≃ₗ[ℝ] X (Places L)) {c : ℝ}
    (h : ∀ x : Additive (G K), mass (A (logVector K x)) = c * mass (logVector K x))
    {ι : Type*} [Fintype ι] (x : ι → Additive (G K)) (r : ι → ℝ) :
    mass (A (∑ i, r i • logVector K (x i))) = c * mass (∑ i, r i • logVector K (x i)) := by
  have hleft : Continuous (fun r : ι → ℝ ↦ mass (A (∑ i, r i • logVector K (x i)))) := by
    simpa only [map_sum, map_smul] using continuous_mass_sum (fun i ↦ A (logVector K (x i)))
  have hright : Continuous (fun r : ι → ℝ ↦ c * mass (∑ i, r i • logVector K (x i))) :=
    continuous_const.mul (continuous_mass_sum _)
  have hdense : DenseRange (fun q : ι → ℚ ↦ fun i ↦ (q i : ℝ)) :=
    DenseRange.piMap (fun _ ↦ Rat.denseRange_cast)
  refine isClosed_property hdense (isClosed_eq hleft hright) (fun q ↦ ?_) r
  -- A positive common denominator turns the combination into one group element.
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) q
  choose n hn using hd
  have hcoeff (i : ι) : (d.val : ℝ) * (q i : ℝ) = (n i : ℝ) := by
    have hi : (d.val : ℚ) * q i = (n i : ℚ) := by
      simpa [Algebra.smul_def] using (hn i).symm
    exact_mod_cast hi
  have hdpos : (0 : ℝ) < d.val := Int.cast_pos.mpr d.property
  let z := ∑ i, (q i : ℝ) • logVector K (x i)
  have hz : (d.val : ℝ) • z = logVector K (∑ i, n i • x i) := by
    simp only [z, Finset.smul_sum, smul_smul, hcoeff, map_sum, map_zsmul, Int.cast_smul_eq_zsmul]
  have hm := h (∑ i, n i • x i)
  rw [← hz, map_smul, mass_smul, mass_smul, abs_of_pos hdpos] at hm
  change mass (A z) = c * mass z
  exact mul_left_cancel₀ hdpos.ne' (by simpa only [mul_left_comm c (d.val : ℝ)] using hm)

end Places

/-- A height similarity on the quotient groups extends to a linear mass similarity with the same
ratio. Part of Lemma 3 of `notes/heights.md` (package W3). -/
theorem extend_similarity (u : G K ≃* G L) {c : ℝ}
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∃ A : X (Places K) ≃ₗ[ℝ] X (Places L),
      (∀ x : G K, A (logVector K (.ofMul x)) = logVector L (.ofMul (u x))) ∧
      ∀ z, mass (A z) = c * mass z := by
  obtain ⟨E, hE, _⟩ := log_realification (K := K)
  obtain ⟨F, hF, _⟩ := log_realification (K := L)
  let U : RealGroup K ≃ₗ[ℝ] RealGroup L :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℝ ℝ) u.toAdditive.toIntLinearEquiv
  let A := E.symm.trans (U.trans F)
  have hA (x : G K) : A (logVector K (.ofMul x)) = logVector L (.ofMul (u x)) := by
    rw [← hE, ← hF]
    simp [A, U]
  refine ⟨A, hA, fun z ↦ ?_⟩
  have hz : z ∈ Submodule.span ℝ (Set.range (logVector K)) := by
    rw [Places.log_span]
    exact Submodule.mem_top
  obtain ⟨r, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hz
  simp only [Finsupp.sum]
  rw [← Finset.sum_coe_sort]
  refine Places.mass_sum_log A (fun x ↦ ?_) (fun i : r.support ↦ i.val) (fun i ↦ r i.val)
  change mass (A (logVector K (.ofMul x.toMul))) = c * mass (logVector K (.ofMul x.toMul))
  rw [hA x.toMul, log_mass, log_mass, h]

namespace Places

/-- Either integer sign has absolute value one. -/
private theorem abs_sign (s : ℤˣ) : |((s : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- The absolute logarithmic coordinate at a finite place is the absolute order times the weight.
-/
private theorem abs_finite_coord (v : FinitePlace K) (x : Kˣ) :
    |coord K x (.inl v)| = |(ordAt v x : ℝ)| * weight v := by
  obtain ⟨_, hpos, hcoord⟩ := finite_coord v
  rw [hcoord, abs_mul, abs_neg, abs_of_pos hpos]

/-- An element of primitive order one realizes the place weight in absolute value. -/
private theorem exists_abs_coord_eq_weight (v : FinitePlace K) :
    ∃ x : Kˣ, |coord K x (.inl v)| = weight v := by
  obtain ⟨x, hx⟩ := (finite_coord v).1 1
  exact ⟨x, by simp only [abs_finite_coord, hx, Int.cast_one, abs_one, one_mul]⟩

/-- A nonzero finite logarithmic coordinate has absolute value at least the weight. -/
private theorem weight_le_abs_coord (v : FinitePlace K) (x : Kˣ)
    (hx : coord K x (.inl v) ≠ 0) : weight v ≤ |coord K x (.inl v)| := by
  obtain ⟨_, hpos, hcoord⟩ := finite_coord v
  have hn : ordAt v x ≠ 0 := by
    intro hn
    exact hx (by simp [hcoord, hn])
  have hle : (1 : ℝ) ≤ |(ordAt v x : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_finite_coord]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hle hpos.le

/-- Among the finite and infinite places, precisely the infinite places have dense logarithmic
coordinate range. -/
private theorem denseRange_coord_iff (v : Places K) :
    DenseRange (fun x : Kˣ ↦ coord K x v) ↔ v.isRight := by
  cases v with
  | inr w => simpa using infinite_coord w
  | inl v =>
    simp only [Sum.isRight_inl, Bool.false_eq_true, iff_false]
    intro hd
    obtain ⟨x, hx⟩ := hd.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr (finite_coord v).2.1)
    have hp : 0 < coord K x (.inl v) := hx.1
    have hle := weight_le_abs_coord v x hp.ne'
    rw [abs_of_pos hp] at hle
    exact (not_lt_of_ge hle) hx.2

/-- Coordinates transported by a quotient-group isomorphism and a nonzero scalar have dense
ranges simultaneously. -/
private theorem denseRange_matched_coord_iff (u : G K ≃* G L) {a : ℝ} (ha : a ≠ 0)
    {v : Places K} {w : Places L}
    (h : ∀ (x : Kˣ) (y : Lˣ), u (x : G K) = (y : G L) → coord L y w = a * coord K x v) :
    DenseRange (fun y : Lˣ ↦ coord L y w) ↔ DenseRange (fun x : Kˣ ↦ coord K x v) := by
  let scale := Homeomorph.mulLeft₀ a ha
  have hr : Set.range (fun y : Lˣ ↦ coord L y w) =
      Set.range (scale ∘ fun x : Kˣ ↦ coord K x v) := by
    ext t
    constructor
    · rintro ⟨y, rfl⟩
      let x := (u.symm (y : G L)).out
      have hx : u (x : G K) = (y : G L) := by
        rw [show (x : G K) = u.symm (y : G L) from Quotient.out_eq _, u.apply_symm_apply]
      exact ⟨x, (h x y hx).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(u (x : G K)).out, h x _ (Quotient.out_eq _).symm⟩
  change Dense (Set.range _) ↔ _
  rw [hr]
  change DenseRange (scale ∘ _) ↔ _
  constructor
  · intro hd
    simpa [Function.comp_def] using
      scale.symm.surjective.denseRange.comp hd scale.symm.continuous
  · exact fun hd ↦ scale.surjective.denseRange.comp hd scale.continuous

/-- A sum-type equivalence preserving the two summands is induced by equivalences of the separate
summands. -/
private theorem split_sum_equiv {α β γ δ : Type*} (e : α ⊕ β ≃ γ ⊕ δ)
    (h : ∀ i, i.isRight ↔ (e i).isRight) :
    ∃ (f : α ≃ γ) (g : β ≃ δ), f.sumCongr g = e := by
  have hleft (i : α ⊕ β) : i.isLeft ↔ (e i).isLeft :=
    Sum.not_isRight.symm.trans ((not_congr (h i)).trans Sum.not_isRight)
  let f := Equiv.sumIsLeft.symm.trans ((e.subtypeEquiv hleft).trans Equiv.sumIsLeft)
  let g := Equiv.sumIsRight.symm.trans ((e.subtypeEquiv h).trans Equiv.sumIsRight)
  refine ⟨f, g, Equiv.ext fun i ↦ ?_⟩
  cases i with
  | inl i =>
    exact congrArg Subtype.val
      (Equiv.sumIsLeft.symm_apply_apply ⟨e (.inl i), (hleft _).mp Sum.isLeft_inl⟩)
  | inr i =>
    exact congrArg Subtype.val
      (Equiv.sumIsRight.symm_apply_apply ⟨e (.inr i), (h _).mp Sum.isRight_inr⟩)

/-- The coordinate formula on group logarithms extends to their real span. -/
private theorem linear_matches {u : G K ≃* G L} {c : ℝ}
    (A : X (Places K) ≃ₗ[ℝ] X (Places L))
    (hA : ∀ x : G K, A (logVector K (.ofMul x)) = logVector L (.ofMul (u x)))
    {b : PlaceAction K L} (hb : Matches u c b) (z : X (Places K)) (v : Places K) :
    (A z).val ((b.fin.sumCongr b.arch) v) = (b.sign : ℤ) * c * z.val v := by
  let evalK := (Finsupp.lapply v).comp (X (Places K)).subtype
  let evalL := (Finsupp.lapply ((b.fin.sumCongr b.arch) v)).comp (X (Places L)).subtype
  have heq : evalL.comp A.toLinearMap = ((b.sign : ℤ) * c : ℝ) • evalK := by
    apply LinearMap.ext_on_range log_span
    intro x
    let y := x.toMul.out
    let y' := (u x.toMul).out
    have hy : (y : G K) = x.toMul := Quotient.out_eq _
    have hy' : (y' : G L) = u x.toMul := Quotient.out_eq _
    change (A (logVector K (.ofMul x.toMul))).val ((b.fin.sumCongr b.arch) v) =
      (b.sign : ℤ) * c * (logVector K (.ofMul x.toMul)).val v
    rw [hA, ← hy', ← hy, logVector_mk, logVector_mk]
    exact hb y y' (by rw [hy, hy']) v
  exact DFunLike.congr_fun heq z

end Places

/-- A1 of `notes/heights.md` (outside the blueprint). Let `K` and `L` be number fields and
let `u` be an isomorphism of their multiplicative groups modulo all roots of unity. If `u`
scales the normalized absolute logarithmic height by a given positive ratio `c`, there are
unique bijections of their finite and infinite places and a unique common sign such that the
signed ratio scales every matched logarithmic coordinate. -/
theorem places_of_height (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∃! a : PlaceAction K L, Matches u c a := by
  let _ : Infinite (Places K) := places_infinite
  let _ : Infinite (Places L) := places_infinite
  obtain ⟨A, hA, hmass⟩ := extend_similarity u h
  obtain ⟨g, hg, hg_unique⟩ := additive_similarity A.toAddEquiv hc hmass
  have hcoord (x : Kˣ) (y : Lˣ) (hxy : u (x : G K) = (y : G L)) (v : Places K) :
      coord L y (g.1 v) = (g.2 : ℤ) * c * coord K x v := by
    have he := hg (logVector K (.ofMul (x : G K))) v
    change (A (logVector K (.ofMul (x : G K)))).val (g.1 v) = _ at he
    simpa only [hA, hxy, logVector_mk] using he
  have hscale : ((g.2 : ℤ) * c : ℝ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr g.2.ne_zero) hc.ne'
  have htypes (v : Places K) : v.isRight ↔ (g.1 v).isRight :=
    (Places.denseRange_coord_iff v).symm.trans
      ((Places.denseRange_matched_coord_iff u hscale (fun x y hxy ↦ hcoord x y hxy v)).symm.trans
        (Places.denseRange_coord_iff (g.1 v)))
  obtain ⟨f, a, hfa⟩ := Places.split_sum_equiv g.1 htypes
  refine ⟨⟨f, a, g.2⟩, ?_, fun b hb ↦ ?_⟩
  · intro x y hxy v
    change coord L y ((f.sumCongr a) v) = _
    rw [hfa]
    exact hcoord x y hxy v
  · have hb_eq := hg_unique (b.fin.sumCongr b.arch, b.sign) (Places.linear_matches A hA hb)
    have hp : b.fin.sumCongr b.arch = f.sumCongr a := (congrArg Prod.fst hb_eq).trans hfa.symm
    have hf : b.fin = f := Equiv.ext fun v ↦
      Sum.inl.inj (congrArg (fun e : Places K ≃ Places L ↦ e (.inl v)) hp)
    have ha : b.arch = a := Equiv.ext fun v ↦
      Sum.inr.inj (congrArg (fun e : Places K ≃ Places L ↦ e (.inr v)) hp)
    have hs : b.sign = g.2 := congrArg Prod.snd hb_eq
    cases b
    cases hf
    cases ha
    cases hs
    rfl

/-- A height-preserving isomorphism of the multiplicative groups of two number fields modulo
all roots of unity matches their finite and infinite logarithmic coordinates by unique place
bijections and one unique common sign. This is A1 with height ratio one. -/
theorem places_of_height_preserving (u : G K ≃* G L)
    (h : ∀ x, height L le_rfl (u x) = height K le_rfl x) :
    ∃! a : PlaceAction K L, Matches u 1 a :=
  places_of_height u zero_lt_one (fun x ↦ by simpa only [one_mul] using h x)

/-- At matched finite places the weights scale by the height ratio and primitive orders agree up
to the common sign. Part of Lemma 6 of `notes/heights.md` (package W3). -/
theorem matched_orders {u : G K ≃* G L} {c : ℝ} (hc : 0 < c)
    {a : PlaceAction K L} (ha : Matches u c a) (v : FinitePlace K) :
    weight (a.fin v) = c * weight v ∧ ∀ (x : Kˣ) (y : Lˣ),
      u (x : G K) = (y : G L) → ordAt (a.fin v) y = (a.sign : ℤ) * ordAt v x := by
  let w := a.fin v
  have hcoord (x : Kˣ) (y : Lˣ) (hxy : u (x : G K) = (y : G L)) :
      coord L y (.inl w) = (a.sign : ℤ) * c * coord K x (.inl v) := ha x y hxy (.inl v)
  have habs (x : Kˣ) (y : Lˣ) (hxy : u (x : G K) = (y : G L)) :
      |coord L y (.inl w)| = c * |coord K x (.inl v)| := by
    rw [hcoord x y hxy, abs_mul, abs_mul, Places.abs_sign, abs_of_pos hc, one_mul]
  have hweight : weight w = c * weight v := by
    apply le_antisymm
    · obtain ⟨x, hx⟩ := Places.exists_abs_coord_eq_weight v
      let y := (u (x : G K)).out
      have hy := habs x y (Quotient.out_eq _).symm
      rw [hx] at hy
      have hyn : coord L y (.inl w) ≠ 0 := abs_pos.mp (hy ▸ mul_pos hc (finite_coord v).2.1)
      exact (Places.weight_le_abs_coord w y hyn).trans_eq hy
    · obtain ⟨y, hy⟩ := Places.exists_abs_coord_eq_weight w
      let x := (u.symm (y : G L)).out
      have hx : u (x : G K) = (y : G L) :=
        (congrArg u (Quotient.out_eq _)).trans (u.apply_symm_apply _)
      have he := habs x y hx
      rw [hy] at he
      have hxn : coord K x (.inl v) ≠ 0 := by
        intro hzero
        rw [hzero, abs_zero, mul_zero] at he
        exact (finite_coord w).2.1.ne' he
      exact (mul_le_mul_of_nonneg_left (Places.weight_le_abs_coord v x hxn) hc.le).trans_eq he.symm
  refine ⟨hweight, fun x y hxy ↦ ?_⟩
  have he := hcoord x y hxy
  rw [(finite_coord w).2.2, (finite_coord v).2.2, hweight] at he
  have hn := mul_right_cancel₀ (mul_pos hc (finite_coord v).2.1).ne'
    (show -(ordAt w y : ℝ) * (c * weight v) =
        (-((a.sign : ℤ) : ℝ) * (ordAt v x : ℝ)) * (c * weight v) by
      rw [he]
      ring)
  exact_mod_cast (neg_inj.mp (by simpa only [neg_mul] using hn :
    -(ordAt w y : ℝ) = -(((a.sign : ℤ) : ℝ) * (ordAt v x : ℝ))))

end MilnorAlgDep.Heights
