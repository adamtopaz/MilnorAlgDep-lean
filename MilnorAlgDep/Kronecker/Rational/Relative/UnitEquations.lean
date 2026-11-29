module

public import MilnorAlgDep.Kronecker.Integral.Relative.Formula
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import MilnorAlgDep.Kronecker.Lang.Main
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# Unit-equation finiteness

The hypotheses and arithmetic inputs in Part B of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalRelative

open scoped BigOperators Topology

variable {k : Type*} [Field k]

/-- The saturation of the image of `J` in the units of an algebraic closure of `k`.
Membership means that some positive power lies in that image. This is the group used
in the two finiteness tests of Part B of `notes/relative-general.md`. -/
noncomputable abbrev Rad (k : Type*) [Field k] (J : Subgroup kˣ) :=
  Subgroup.sat (inField (AlgebraicClosure k) J)

/-- Finiteness of solutions of a sum-one equation in two fixed cosets of `B`. This is
the first test in Part B of `notes/relative-general.md`. -/
def Binary {D : Type*} [Field D] (B : Subgroup Dˣ) : Prop :=
  ∀ a b : Dˣ, {z : B × B | (a : D) * (z.1.val : D) + (b : D) * (z.2.val : D) = 1}.Finite

/-- Finiteness of the exceptional indices for the scales with bases `p` and `1 - p`.
The coefficients may vary by factors in `B`, and at least one coefficient after
collecting terms with identical exponent pairs must be nonzero. This is the second
test in Part B of `notes/relative-general.md`. -/
def Sparse {D : Type*} [Field D] (B : Subgroup Dˣ) (p : ℕ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → D) (e : Fin m → ℕ × ℕ),
    {n : ℕ | ∃ u : Fin m → B,
      (∑ j, c j * ((u j).val : D) * ((p : D) ^ (e j).1 * (1 - (p : D)) ^ (e j).2) ^ n) = 0 ∧
      ∃ h : Fin m,
        (∑ j ∈ Finset.univ.filter (fun j ↦ e j = e h), c j * ((u j).val : D)) ≠ 0}.Finite

/-- The two unit-equation finiteness tests on the radical of the denominator, with some
integer base `p > 1` for the second test. See Part B of `notes/relative-general.md`. -/
def UnitEquationFiniteness (J : Subgroup kˣ) : Prop :=
  Binary (Rad k J) ∧
  ∃ p : ℕ, 1 < p ∧ Sparse (Rad k J) p

/-- Finiteness of normalized unit equations without a nonempty vanishing subsum in every
saturated finite enlargement of `B`. This is the sufficient arithmetic hypothesis
in Part B of `notes/relative-general.md`. -/
def Stable {D : Type*} [Field D] (B : Subgroup Dˣ) : Prop :=
  ∀ (S : Finset Dˣ) (m : ℕ), let G := Subgroup.sat (B ⊔ Subgroup.closure (S : Set Dˣ))
    {x : Fin m → G | (∑ j, ((x j).val : D)) = 1 ∧
      ∀ s : Finset (Fin m), s.Nonempty → (∑ j ∈ s, ((x j).val : D)) ≠ 0}.Finite

namespace UnitEquations

variable {D : Type*} [Field D]

/-- Adjoin finitely many units to the denominator and take the saturation. -/
private abbrev enlargement (B : Subgroup Dˣ) (S : Finset Dˣ) :=
  Subgroup.sat (B ⊔ Subgroup.closure (S : Set Dˣ))

/-- The original denominator is contained in each saturated enlargement. -/
private theorem le_enlargement (B : Subgroup Dˣ) (S : Finset Dˣ) : B ≤ enlargement B S :=
  le_sup_left.trans (Subgroup.le_sat _)

/-- Each adjoined unit belongs to the saturated enlargement. -/
private theorem mem_enlargement {B : Subgroup Dˣ} {S : Finset Dˣ} {a : Dˣ} (ha : a ∈ S) :
    a ∈ enlargement B S :=
  (Subgroup.le_sat _ : B ⊔ Subgroup.closure (S : Set Dˣ) ≤ _)
    ((le_sup_right : Subgroup.closure (S : Set Dˣ) ≤ B ⊔ _) (Subgroup.subset_closure ha))

/-- The saturation of any subgroup of units contains minus one. -/
private theorem neg_one_mem_sat (B : Subgroup Dˣ) : -1 ∈ Subgroup.sat B :=
  ⟨2, two_pos, by rw [neg_one_sq]; exact B.one_mem⟩

/-- The two-entry sum-one equation is nondegenerate because both entries are units. -/
private theorem finite_pairs {B : Subgroup Dˣ} (h : Stable B) (S : Finset Dˣ) :
    {z : enlargement B S × enlargement B S | (z.1.val : D) + (z.2.val : D) = 1}.Finite := by
  classical
  let f (z : enlargement B S × enlargement B S) : Fin 2 → enlargement B S := ![z.1, z.2]
  have hf : Function.Injective f := fun x y he ↦ Prod.ext (congrFun he 0) (congrFun he 1)
  refine ((h S 2).preimage hf.injOn).subset fun z hz ↦ ⟨?_, ?_⟩
  · rw [Fin.sum_univ_two]
    exact hz
  · intro t ht
    have ht' : t = {0} ∨ t = {1} ∨ t = Finset.univ := by
      obtain ⟨i, hi⟩ := ht
      fin_cases i
      · by_cases h1 : (1 : Fin 2) ∈ t
        · right; right; ext j; fin_cases j <;> simp_all
        · left; ext j; fin_cases j <;> simp_all
      · by_cases h0 : (0 : Fin 2) ∈ t
        · right; right; ext j; fin_cases j <;> simp_all
        · right; left; ext j; fin_cases j <;> simp_all
    rcases ht' with rfl | rfl | rfl
    · rw [Finset.sum_singleton]
      exact z.1.val.ne_zero
    · rw [Finset.sum_singleton]
      exact z.2.val.ne_zero
    · rw [Fin.sum_univ_two]
      exact ne_of_eq_of_ne hz one_ne_zero

/-- Finiteness of nondegenerate equations in saturated enlargements implies the binary test. -/
private theorem binary_of_stable {B : Subgroup Dˣ} (h : Stable B) : Binary B := by
  classical
  intro a b
  let S : Finset Dˣ := {a, b}
  let f (z : B × B) : enlargement B S × enlargement B S :=
    (⟨a * z.1.val, mul_mem (mem_enlargement (by simp [S])) (le_enlargement B S z.1.property)⟩,
     ⟨b * z.2.val, mul_mem (mem_enlargement (by simp [S])) (le_enlargement B S z.2.property)⟩)
  have hf : Function.Injective f := by
    intro x y he
    exact Prod.ext (Subtype.ext (mul_left_cancel (congrArg (fun z ↦ z.1.val) he)))
      (Subtype.ext (mul_left_cancel (congrArg (fun z ↦ z.2.val) he)))
  exact ((finite_pairs h S).preimage hf.injOn).subset fun _ hz ↦ hz

variable [CharZero D]

/-- A natural number greater than one regarded as a unit in a characteristic-zero field. -/
private def natUnit (p : ℕ) (hp : 1 < p) : Dˣ :=
  Units.mk0 (p : D) (Nat.cast_ne_zero.mpr (by omega))

/-- The complement of a natural number greater than one, regarded as a unit. -/
private def complementUnit (p : ℕ) (hp : 1 < p) : Dˣ :=
  Units.mk0 (1 - (p : D)) (sub_ne_zero.mpr (by exact_mod_cast (show 1 ≠ p by omega)))

/-- Binary finiteness forces some natural number greater than one to survive modulo the subgroup.
-/
private theorem exists_natUnit_outside {B : Subgroup Dˣ} (h : Binary B)
    (hneg : (-1 : Dˣ) ∈ B) : ∃ (p : ℕ) (hp : 1 < p), natUnit (D := D) p hp ∉ B := by
  by_contra! hall
  let f (n : ℕ) : B × B :=
    (⟨natUnit (n + 3) (by omega), hall _ _⟩,
     ⟨-natUnit (n + 2) (by omega), by
        have he : -natUnit (D := D) (n + 2) (by omega) = -1 * natUnit (n + 2) (by omega) := by
          ext
          simp [natUnit]
        rw [he]
        exact B.mul_mem hneg (hall _ _)⟩)
  have hf : Function.Injective f := by
    intro n m he
    have he' : ((n + 3 : ℕ) : D) = ((m + 3 : ℕ) : D) :=
      congrArg (fun z : B × B ↦ (z.1.val : D)) he
    have := Nat.cast_injective he'
    omega
  have hz := ((h 1 1).preimage hf.injOn)
  apply Set.infinite_univ (α := ℕ)
  refine hz.subset fun n _ ↦ ?_
  change (1 : D) * (n + 3 : ℕ) + 1 * -((n + 2 : ℕ) : D) = 1
  push_cast
  ring

/-- A surviving rational integer has a power whose complement survives the one-generator
enlargement. Otherwise the sum-one pairs of its positive powers contradict finiteness. -/
private theorem exists_scale_pair {B : Subgroup Dˣ} (h : Stable B) (hB : Subgroup.sat B = B) :
    ∃ (p : ℕ) (hp : 1 < p), natUnit (D := D) p hp ∉ B ∧
      ∃ S : Finset Dˣ, natUnit p hp ∈ enlargement B S ∧
        complementUnit p hp ∉ enlargement B S := by
  classical
  obtain ⟨a, ha, haB⟩ := exists_natUnit_outside (binary_of_stable h)
    (hB ▸ neg_one_mem_sat B)
  let a' : Dˣ := natUnit a ha
  let S : Finset Dˣ := {a'}
  let G := enlargement B S
  have haG : a' ∈ G := mem_enlargement (Finset.mem_singleton_self _)
  have hpow (n : ℕ) : 1 < a ^ (n + 1) :=
    (pow_right_strictMono₀ ha) (show 0 < n + 1 by omega)
  have hval (n : ℕ) : natUnit (D := D) (a ^ (n + 1)) (hpow n) = a' ^ (n + 1) := by
    ext
    simp [natUnit, a']
  have hex : ∃ n, complementUnit (D := D) (a ^ (n + 1)) (hpow n) ∉ G := by
    by_contra! hall
    let f (n : ℕ) : G × G :=
      (⟨a' ^ (n + 1), G.pow_mem haG _⟩, ⟨_, hall n⟩)
    have hf : Function.Injective f := by
      intro n m he
      have hv := congrArg (fun z : G × G ↦ (z.1.val : D)) he
      have hn : ((a ^ (n + 1) : ℕ) : D) = ((a ^ (m + 1) : ℕ) : D) := by
        simpa [f, a', natUnit] using hv
      exact Nat.succ.inj ((Nat.pow_right_injective ha) (Nat.cast_injective hn))
    apply Set.infinite_univ (α := ℕ)
    refine ((finite_pairs h S).preimage hf.injOn).subset fun n _ ↦ ?_
    change ((a' ^ (n + 1) : Dˣ) : D) + (1 - ((a ^ (n + 1) : ℕ) : D)) = 1
    rw [← hval]
    exact add_sub_cancel _ _
  obtain ⟨n, hn⟩ := hex
  refine ⟨_, hpow n, ?_, S, hval n ▸ G.pow_mem haG _, hn⟩
  rw [hval]
  intro hmem
  exact haB (hB ▸ Subgroup.mem_sat.mpr ⟨n + 1, by omega, hmem⟩)

/-- The class of an actual unit in the rational unit space for the given denominator. -/
private noncomputable abbrev unitClass (B : Subgroup Dˣ) (x : Dˣ) : VOf B := VOf.cls B (.ofMul x)

/-- The product of powers of the two scale bases for one exponent pair. -/
private def weight (a b : Dˣ) (e : ℕ × ℕ) : Dˣ := a ^ e.1 * b ^ e.2

omit [CharZero D] in
/-- Independent scale classes separate distinct exponent pairs modulo a saturated denominator. -/
private theorem weights_injective {B : Subgroup Dˣ} (hB : Subgroup.sat B = B)
    {S : Finset Dˣ} {a b : Dˣ} (ha : a ∉ B) (haG : a ∈ enlargement B S)
    (hbG : b ∉ enlargement B S) : Function.Injective (unitClass B ∘ weight a b) := by
  let G := B ⊔ Subgroup.closure (S : Set Dˣ)
  have ha0 : unitClass B a ≠ 0 := by
    rwa [Ne, VOf.cls_eq_zero_iff_mem_sat, hB]
  have hb0 : unitClass G b ≠ 0 := by
    rwa [Ne, VOf.cls_eq_zero_iff_mem_sat]
  have haG0 : unitClass G a = 0 := (VOf.cls_eq_zero_iff_mem_sat a).2 haG
  intro e f he
  have he' := congrArg (VOf.proj (H := B) (H' := G) le_sup_left) he
  have hh : e.2 = f.2 := by
    change VOf.proj le_sup_left (unitClass B (weight a b e)) =
      VOf.proj (H' := G) le_sup_left (unitClass B (weight a b f)) at he'
    rw [VOf.proj_cls, VOf.proj_cls] at he'
    change unitClass G (weight a b e) = unitClass G (weight a b f) at he'
    simp only [weight, VOf.cls_mul, VOf.cls_pow,
      haG0, ← Nat.cast_smul_eq_nsmul ℚ] at he'
    exact Nat.cast_injective (smul_left_injective ℚ hb0 he')
  have he₁ : e.1 = f.1 := by
    simp only [Function.comp_apply, weight, VOf.cls_mul, VOf.cls_pow, hh, add_right_cancel_iff,
      ← Nat.cast_smul_eq_nsmul ℚ] at he
    exact Nat.cast_injective (smul_left_injective ℚ ha0 he)
  exact Prod.ext he₁ hh

omit [CharZero D] in
/-- A vanishing collection with a nonzero sum in one exponent fibre contains a
minimal vanishing block with two different exponents. -/
private theorem exists_mixed_block {ι E : Type*} [DecidableEq E]
    (t : ι → D) (e : ι → E) (s : Finset ι) (hs : ∑ j ∈ s, t j = 0)
    (h : ∃ k : E, ∑ j ∈ s.filter (fun j ↦ e j = k), t j ≠ 0) :
    ∃ r ⊆ s, (∑ j ∈ r, t j) = 0 ∧
      (∀ v ⊂ r, v.Nonempty → (∑ j ∈ v, t j) ≠ 0) ∧
      ∃ i ∈ r, ∃ j ∈ r, e i ≠ e j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hmin : ∀ v ⊂ s, v.Nonempty → (∑ j ∈ v, t j) ≠ 0
    · refine ⟨s, Finset.Subset.rfl, hs, hmin, ?_⟩
      obtain ⟨k, hk⟩ := h
      obtain ⟨i, hi⟩ : (s.filter (fun j ↦ e j = k)).Nonempty := by
        by_contra! hempty
        exact hk (by rw [hempty, Finset.sum_empty])
      obtain ⟨his, hik⟩ := Finset.mem_filter.1 hi
      by_contra! hmono
      have heq : s.filter (fun j ↦ e j = k) = s :=
        Finset.filter_true_of_mem fun j hj ↦ (hmono i his j hj).symm.trans hik
      rw [heq] at hk
      exact hk hs
    · push Not at hmin
      obtain ⟨v, hv, hvne, hvzero⟩ := hmin
      have hw : s \ v ⊂ s := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, ?_⟩
        obtain ⟨i, hi⟩ := hvne
        exact fun he ↦ (Finset.mem_sdiff.1 (he ▸ hv.le hi)).2 hi
      have hwzero : ∑ j ∈ s \ v, t j = 0 := by
        rw [← Finset.sum_sdiff hv.le, hvzero, add_zero] at hs
        exact hs
      obtain ⟨k, hk⟩ := h
      have hsplit := Finset.sum_sdiff (s₂ := s) hv.le (f := fun j ↦ if e j = k then t j else 0)
      simp only [← Finset.sum_filter] at hsplit
      by_cases hkv : (∑ j ∈ v.filter (fun j ↦ e j = k), t j) = 0
      · rw [hkv, add_zero] at hsplit
        obtain ⟨r, hr, h0, hm, hmix⟩ := ih _ hw hwzero ⟨k, hsplit ▸ hk⟩
        exact ⟨r, hr.trans hw.le, h0, hm, hmix⟩
      · obtain ⟨r, hr, h0, hm, hmix⟩ := ih _ hv hvzero ⟨k, hkv⟩
        exact ⟨r, hr.trans hv.le, h0, hm, hmix⟩

omit [CharZero D] in
/-- The ratios in a minimal vanishing block lie in a finite set by normalization
at any member of the block. -/
private theorem finite_block_ratios {B : Subgroup Dˣ} (h : Stable B) (S : Finset Dˣ)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) {i j : ι} (hi : i ∈ s) (hj : j ∈ s.erase i) :
    {z : Dˣ | ∃ t : ι → enlargement B S, z = t j / t i ∧
      (∑ l ∈ s, (t l).val.val) = 0 ∧
      ∀ r ⊂ s, r.Nonempty → (∑ l ∈ r, (t l).val.val) ≠ 0}.Finite := by
  classical
  let G := enlargement B S
  let e := (Fintype.equivFin (s.erase i : Finset ι)).symm
  let j' := e.symm ⟨j, hj⟩
  refine ((h S _).image (fun x ↦ -((x j').val : Dˣ))).subset ?_
  rintro z ⟨t, rfl, hsum, hmin⟩
  have hneg : (-1 : Dˣ) ∈ G := neg_one_mem_sat _
  let v (l : ι) : G := ⟨-1 * ((t l).val / (t i).val),
    G.mul_mem hneg (G.div_mem (t l).property (t i).property)⟩
  let x : Fin _ → G := fun l ↦ v (e l).val
  have hnorm (r : Finset (Fin (Fintype.card (s.erase i : Finset ι)))) :
      (∑ l ∈ r, (x l).val.val) =
        -(∑ l ∈ r.map (e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩),
          (t l).val.val) / (t i).val.val := by
    rw [Finset.sum_map, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [x, v, neg_div]
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · rw [hnorm]
    have he : (Finset.univ.map (e.toEmbedding.trans
        ⟨Subtype.val, Subtype.val_injective⟩) : Finset ι) = s.erase i := by
      ext l
      simp only [Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun ⟨l', hl'⟩ ↦ hl' ▸ (e l').property,
        fun hl ↦ ⟨e.symm ⟨l, hl⟩, by simp [e]⟩⟩
    rw [he, Finset.sum_erase_eq_sub hi, hsum, zero_sub, neg_neg, div_self (t i).val.ne_zero]
  · intro r hr
    rw [hnorm]
    refine div_ne_zero (neg_ne_zero.mpr (hmin _ ?_ hr.map)) (t i).val.ne_zero
    refine (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
    · intro l hl
      rcases Finset.mem_map.1 hl with ⟨l', -, rfl⟩
      exact Finset.mem_of_mem_erase (e l').property
    · intro he
      obtain ⟨l, -, hl⟩ := Finset.mem_map.1 (he ▸ hi)
      exact (Finset.mem_erase.1 (e l).property).1 hl
  · apply Units.ext
    simp [x, v, j']

omit [CharZero D] in
/-- Only finitely many indices admit a mixed minimal vanishing block with
a specified pair of positions. -/
private theorem finite_mixed_indices {B : Subgroup Dˣ} (h : Stable B) {p q : Dˣ}
    (hw : Function.Injective (unitClass B ∘ weight p q)) {m : ℕ}
    (c : Fin m → Dˣ) (e : Fin m → ℕ × ℕ) (s : Finset (Fin m)) (i j : Fin m) :
    {n : ℕ | ∃ u : Fin m → B,
      let t (l : Fin m) := c l * (u l).val * weight p q (e l) ^ n
      i ∈ s ∧ j ∈ s.erase i ∧ e j ≠ e i ∧
      (∑ l ∈ s, (t l : D)) = 0 ∧
      ∀ r ⊂ s, r.Nonempty → (∑ l ∈ r, (t l : D)) ≠ 0}.Finite := by
  classical
  by_cases hmem : i ∈ s ∧ j ∈ s.erase i ∧ e j ≠ e i
  · let S : Finset Dˣ := insert p (insert q (Finset.univ.image c))
    have hG (n : ℕ) (u : Fin m → B) (l : Fin m) :
        c l * (u l).val * weight p q (e l) ^ n ∈ enlargement B S := by
      refine mul_mem (mul_mem (mem_enlargement (by simp [S]))
        (le_enlargement B S (u l).property)) ?_
      exact pow_mem (mul_mem (pow_mem (mem_enlargement (by simp [S])) _)
        (pow_mem (mem_enlargement (by simp [S])) _)) _
    let δ := unitClass B (weight p q (e j)) - unitClass B (weight p q (e i))
    have hδ : δ ≠ 0 := sub_ne_zero.mpr (hw.ne hmem.2.2)
    let f (n : ℕ) := unitClass B (c j) - unitClass B (c i) + (n : ℚ) • δ
    have hf : Function.Injective f := by
      intro n n' he
      exact Nat.cast_injective (smul_left_injective ℚ hδ (add_left_cancel he))
    have hrat := (finite_block_ratios h S s hmem.1 hmem.2.1).image (unitClass B)
    refine (hrat.preimage hf.injOn).subset ?_
    rintro n ⟨u, -, -, -, hsum, hmin⟩
    let t (l : Fin m) : enlargement B S := ⟨_, hG n u l⟩
    have hu (l : Fin m) : unitClass B (u l).val = 0 := VOf.cls_eq_zero_of_mem (u l).property
    refine ⟨(t j).val / (t i).val, ⟨t, rfl, hsum, hmin⟩, ?_⟩
    change unitClass B ((c j * (u j).val * weight p q (e j) ^ n) /
      (c i * (u i).val * weight p q (e i) ^ n)) = f n
    simp only [VOf.cls_div, VOf.cls_mul, VOf.cls_pow, hu, add_zero, f, δ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_sub]
    abel
  · exact Set.finite_empty.subset fun n ⟨_, hi, hj, he, _, _⟩ ↦ (hmem ⟨hi, hj, he⟩).elim

/-- Finiteness of nondegenerate equations in the enlarged group bounds the indices with nonzero
collected coefficients. -/
private theorem sparse_of_stable {B : Subgroup Dˣ} (h : Stable B)
    (p : ℕ) (hp : 1 < p)
    (hw : Function.Injective (unitClass B ∘ weight (natUnit p hp) (complementUnit p hp))) :
    Sparse B p := by
  classical
  intro m c e
  let c' (j : Fin m) : Dˣ := if h : c j = 0 then 1 else Units.mk0 (c j) h
  have fc (j : Fin m) (hj : c j ≠ 0) : (c' j : D) = c j := by simp [c', hj]
  let a := natUnit (D := D) p hp
  let b := complementUnit (D := D) p hp
  let A (s : Finset (Fin m)) (i j : Fin m) := {n : ℕ | ∃ u : Fin m → B,
    let t (l : Fin m) := c' l * (u l).val * weight a b (e l) ^ n
    i ∈ s ∧ j ∈ s.erase i ∧ e j ≠ e i ∧
    (∑ l ∈ s, (t l : D)) = 0 ∧
    ∀ r ⊂ s, r.Nonempty → (∑ l ∈ r, (t l : D)) ≠ 0}
  have hA : (⋃ s, ⋃ i, ⋃ j, A s i j).Finite :=
    Set.finite_iUnion fun s ↦ Set.finite_iUnion fun i ↦ Set.finite_iUnion fun j ↦
      finite_mixed_indices h hw c' e s i j
  refine hA.subset ?_
  rintro n ⟨u, hz, k, hk⟩
  let t (j : Fin m) := c j * ((u j).val : D) * (weight a b (e j)).val ^ n
  let s := Finset.univ.filter (fun j ↦ c j ≠ 0)
  have ht (j : Fin m) (hj : j ∈ s) :
      (c' j * (u j).val * weight a b (e j) ^ n : Dˣ).val = t j := by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, fc j (Finset.mem_filter.1 hj).2]
  have hz' : ∑ j, t j = 0 := hz
  have hsum (v : Finset (Fin m)) :
      ∑ j ∈ v.filter (fun j ↦ c j ≠ 0), t j = ∑ j ∈ v, t j := by
    refine Finset.sum_filter_of_ne fun j _ hne hzero ↦ hne ?_
    simp [t, hzero]
  have hs : (∑ j ∈ s, t j) = 0 := (hsum _).trans hz'
  have hw0 : (weight a b (e k)).val ^ n ≠ 0 := pow_ne_zero _ (weight a b (e k)).ne_zero
  have hs' : ∑ j ∈ s.filter (fun j ↦ e j = e k), t j ≠ 0 := by
    rw [show s.filter (fun j ↦ e j = e k) =
      (Finset.univ.filter (fun j ↦ e j = e k)).filter (fun j ↦ c j ≠ 0) by
        ext j
        simp [s, and_comm], hsum]
    refine ne_of_eq_of_ne ?_ (mul_ne_zero hk hw0)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by
      change c j * ((u j).val : D) * (weight a b (e j)).val ^ n = _
      rw [(Finset.mem_filter.1 hj).2]
  obtain ⟨r, hr, h0, hm, i, hi, j, hj, hij⟩ := exists_mixed_block t e s hs ⟨e k, hs'⟩
  refine Set.mem_iUnion.2 ⟨r, Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ?_⟩⟩⟩
  refine ⟨u, hi, Finset.mem_erase.2 ⟨ne_of_apply_ne e hij.symm, hj⟩, hij.symm, ?_, ?_⟩
  · exact (Finset.sum_congr rfl (fun j hj ↦ ht j (hr hj))).trans h0
  · intro v hv hvne
    rw [Finset.sum_congr rfl (fun j hj ↦ ht j (hr (hv.le hj)))]
    exact hm v hv hvne

end UnitEquations

/-- Finiteness for nondegenerate normalized unit equations in every saturated enlargement of
`Rad k J` by finitely many units implies the two tests.
See Part B (Arithmetic inputs for UnitEquationFiniteness) of `notes/relative-general.md`. Proof
package E. -/
theorem unitEquationFiniteness_of_stable [CharZero k] (J : Subgroup kˣ) (h : Stable (Rad k J)) :
    UnitEquationFiniteness J := by
  have hB : Subgroup.sat (Rad k J) = Rad k J :=
    le_antisymm (fun _ ⟨_, hn, hx⟩ ↦ Subgroup.mem_sat_of_pow_mem hn hx) (Subgroup.le_sat _)
  obtain ⟨p, hp, ha, S, hpS, hqS⟩ := UnitEquations.exists_scale_pair h hB
  exact ⟨UnitEquations.binary_of_stable h, p, hp,
    UnitEquations.sparse_of_stable h p hp (UnitEquations.weights_injective hB ha hpS hqS)⟩

namespace UnitEquations

variable {D : Type*} [Field D] [CharZero D]

open MvPolynomial in
/-- The Lang collinearity conclusion excludes a line with both coefficients nonzero. -/
private theorem binary_torsion [IsAlgClosed D] : Binary (CommGroup.torsion Dˣ) := by
  classical
  intro a b
  let P : MvPolynomial (Fin 2) D := C (-1) + (C (a : D) * X 0 + C (b : D) * X 1)
  let m₀ : Fin 2 →₀ ℕ := 0
  let m₁ : Fin 2 →₀ ℕ := Finsupp.single 0 1
  let m₂ : Fin 2 →₀ ℕ := Finsupp.single 1 1
  have hm₁₀ : m₁ ≠ 0 := by simp [m₁]
  have hm₂₀ : m₂ ≠ 0 := by simp [m₂]
  have hm₁₂ : m₁ ≠ m₂ := by
    intro h
    have h' := congrArg (fun m : Fin 2 →₀ ℕ ↦ m 0) h
    norm_num [m₁, m₂, Finsupp.single_apply] at h'
  have hcoeff (m : Fin 2 →₀ ℕ) :
      P.coeff m = (if 0 = m then -1 else 0) +
        ((a : D) * (if m₁ = m then 1 else 0) + (b : D) * (if m₂ = m then 1 else 0)) := by
    simp only [P, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X,
      m₁, m₂]
  have h₀ : P.coeff m₀ = -1 := by
    rw [hcoeff]
    change (if 0 = (0 : Fin 2 →₀ ℕ) then -1 else 0) +
      ((a : D) * (if m₁ = 0 then 1 else 0) + (b : D) * (if m₂ = 0 then 1 else 0)) = -1
    simp [hm₁₀, hm₂₀]
  have h₁ : P.coeff m₁ = a := by rw [hcoeff]; simp [hm₁₀.symm, hm₁₂.symm]
  have h₂ : P.coeff m₂ = b := by rw [hcoeff]; simp [hm₂₀.symm, hm₁₂]
  have hm₁ : m₁ ∈ P.support := mem_support_iff.2 (h₁.symm ▸ a.ne_zero)
  have hdeg : P.totalDegree = 1 := by
    apply le_antisymm
    · refine (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_add _ _).trans ?_))
      exact max_le ((totalDegree_mul _ _).trans (by simp))
        ((totalDegree_mul _ _).trans (by simp))
    · simpa [m₁] using le_totalDegree hm₁
  have hP : Irreducible P := irreducible_of_totalDegree_eq_one hdeg fun d hd ↦
    isUnit_of_dvd_unit (h₀ ▸ hd m₀) (isUnit_one.neg)
  let f (z : CommGroup.torsion Dˣ × CommGroup.torsion Dˣ) : Fin 2 → Dˣ :=
    ![z.1.val, z.2.val]
  have hf : Function.Injective f := fun x y he ↦
    Prod.ext (Subtype.ext (congrFun he 0)) (Subtype.ext (congrFun he 1))
  by_contra! hinf
  have hT : (Lang.torsionZeros P).Infinite := by
    intro hfinite
    apply hinf
    refine (hfinite.preimage hf.injOn).subset fun z hz ↦ ⟨?_, ?_⟩
    · obtain ⟨n, hn, hzn⟩ := z.1.property.exists_pow_eq_one
      obtain ⟨m, hm, hzm⟩ := z.2.property.exists_pow_eq_one
      refine isOfFinOrder_iff_pow_eq_one.2 ⟨n * m, Nat.mul_pos hn hm, ?_⟩
      funext i
      fin_cases i
      · change z.1.val ^ (n * m) = 1
        rw [pow_mul, hzn, one_pow]
      · change z.2.val ^ (n * m) = 1
        rw [mul_comm n m, pow_mul, hzm, one_pow]
    · change (a : D) * (z.1.val : D) + (b : D) * (z.2.val : D) = 1 at hz
      simp only [P, Lang.ev, f, map_add, eval_C, map_mul, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      rw [hz, neg_add_cancel]
  obtain ⟨Q, hQ, hPQ⟩ := Lang.exists_rat_multiple hP hT
  have hd := Lang.supportCollinear_of_infinite hP hQ hPQ hT m₀
    (mem_support_iff.2 (h₀.symm ▸ neg_ne_zero.mpr one_ne_zero)) m₁ hm₁ m₂
    (mem_support_iff.2 (h₂.symm ▸ b.ne_zero))
  norm_num [Lang.det3, m₀, m₁, m₂, Finsupp.single_apply] at hd

section Algebraic

variable [Algebra.IsAlgebraic ℚ D]

-- TODO(move): generalization of the private embedding bound in Rational/PhaseScales.lean.
/-- The absolute values of the images of one algebraic number under complex embeddings are
bounded. -/
private theorem exists_embedding_bound (a : D) : ∃ C : ℝ, ∀ e : D →+* ℂ, ‖e a‖ ≤ C := by
  let K := IntermediateField.adjoin ℚ ({a} : Set D)
  let aK : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : NumberField K := ⟨⟩
  exact ⟨NumberField.house aK, fun e ↦
    NumberField.norm_embedding_le_house aK (e.comp K.val.toRingHom)⟩

-- TODO(move): generalization of the private large embedding lemma in Rational/PhaseScales.lean.
/-- A nonzero algebraic integer has a complex embedding under which its absolute value is at least
one. -/
private theorem exists_large_embedding {a : D} (ha : IsIntegral ℤ a) (h0 : a ≠ 0) :
    ∃ e : D →+* ℂ, 1 ≤ ‖e a‖ := by
  let K := IntermediateField.adjoin ℚ ({a} : Set D)
  let aK : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : NumberField K := ⟨⟩
  have haK : IsIntegral ℤ aK := isIntegral_algebraMap_iff.1 ha
  have h0K : (⟨aK, haK⟩ : NumberField.RingOfIntegers K) ≠ 0 :=
    fun h ↦ h0 (congrArg (fun z : NumberField.RingOfIntegers K ↦ ((z : K) : D)) h)
  obtain ⟨e, he⟩ := NumberField.exists_conjugate_one_le_norm h0K
  refine ⟨NumberField.ComplexEmbedding.lift D e, ?_⟩
  change 1 ≤ ‖NumberField.ComplexEmbedding.lift D e (algebraMap K D aK)‖
  rwa [NumberField.ComplexEmbedding.lift_algebraMap_apply]

/-- The absolute value of the weight with bases three and minus two. -/
private def magnitude (e : ℕ × ℕ) : ℕ := 3 ^ e.1 * 2 ^ e.2

/-- Every weight magnitude is positive. -/
private theorem magnitude_pos (e : ℕ × ℕ) : 0 < magnitude e := by unfold magnitude; positivity

/-- Unique factorization makes the magnitudes of distinct weights distinct. -/
private theorem magnitude_injective : Function.Injective magnitude := by
  intro e f h
  have hfac (e : ℕ × ℕ) : (magnitude e).factorization =
      Finsupp.single 3 e.1 + Finsupp.single 2 e.2 := by
    unfold magnitude
    rw [Nat.factorization_mul (by positivity) (by positivity),
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3),
      Nat.Prime.factorization_pow Nat.prime_two]
  have he := congrArg Nat.factorization h
  rw [hfac, hfac] at he
  apply Prod.ext
  · simpa [Finsupp.single_apply] using DFunLike.congr_fun he 3
  · simpa [Finsupp.single_apply] using DFunLike.congr_fun he 2

/-- The complex norm of a weight is the natural magnitude of that weight. -/
private theorem norm_three_weight (e : ℕ × ℕ) :
    ‖(3 : ℂ) ^ e.1 * (1 - (3 : ℂ)) ^ e.2‖ = (magnitude e : ℝ) := by
  rw [show (1 : ℂ) - 3 = -2 by norm_num, norm_mul, norm_pow, norm_pow, norm_neg]
  norm_num [magnitude]

open Filter in
/-- Uniform conjugate bounds force the maximal surviving exponent pair to dominate. -/
private theorem eventually_three_sum_ne_zero (s : Finset (ℕ × ℕ)) (M : ℝ) :
    ∀ᶠ n in atTop, ∀ C : ℕ × ℕ → D, (∀ j ∈ s, IsIntegral ℤ (C j)) →
      (∀ j ∈ s, ∀ e : D →+* ℂ, ‖e (C j)‖ ≤ M) → (∃ j ∈ s, C j ≠ 0) →
      (∑ j ∈ s, C j * ((3 : D) ^ j.1 * (1 - (3 : D)) ^ j.2) ^ n) ≠ 0 := by
  classical
  let lower (j : ℕ × ℕ) := s.filter (fun i ↦ magnitude i < magnitude j)
  have hdom (j : ℕ × ℕ) :
      ∀ᶠ n in atTop, ∑ i ∈ lower j, M * ((magnitude i : ℝ) / (magnitude j : ℝ)) ^ n < 1 := by
    have hz (i : ℕ × ℕ) (hi : i ∈ lower j) :
        Tendsto (fun n : ℕ ↦ M * ((magnitude i : ℝ) / (magnitude j : ℝ)) ^ n) atTop (𝓝 0) := by
      have hp (d : ℕ × ℕ) : (0 : ℝ) < magnitude d := by exact_mod_cast magnitude_pos d
      have hlt : (magnitude i : ℝ) < magnitude j := by
        exact_mod_cast (Finset.mem_filter.1 hi).2
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hp i).le (hp j).le)
          ((div_lt_one (hp j)).2 hlt)).const_mul M
    have hsum := tendsto_finsetSum (lower j) hz
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.eventually_lt_const zero_lt_one
  filter_upwards [s.eventually_all.2 fun j _ ↦ hdom j] with n hn C hint hbound hnonzero
  intro hzero
  let active := s.filter (fun j ↦ C j ≠ 0)
  have hactive : active.Nonempty := by simpa only [active, Finset.Nonempty, Finset.mem_filter]
    using hnonzero
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image active magnitude hactive
  obtain ⟨hjs, hj0⟩ := Finset.mem_filter.1 hj
  obtain ⟨e, he⟩ := exists_large_embedding (hint j hjs) hj0
  let t (i : ℕ × ℕ) : ℂ := e (C i) * ((3 : ℂ) ^ i.1 * (1 - (3 : ℂ)) ^ i.2) ^ n
  have ht : ∑ i ∈ s, t i = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_sub, map_one, map_ofNat, map_zero, t]
      using congrArg e hzero
  have hrest : ∑ i ∈ lower j, t i = -t j := by
    rw [← add_eq_zero_iff_eq_neg, ← ht, ← Finset.sum_erase_add _ _ hjs]
    congr 1
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      obtain ⟨hi, hlt⟩ := Finset.mem_filter.1 hi
      exact Finset.mem_erase.2 ⟨fun h ↦ hlt.ne (congrArg magnitude h), hi⟩
    · intro i hi hlow
      obtain ⟨hne, his⟩ := Finset.mem_erase.1 hi
      have hi0 : C i = 0 := by
        by_contra h
        have hle := hmax i (Finset.mem_filter.2 ⟨his, h⟩)
        exact hlow (Finset.mem_filter.2 ⟨his, hle.lt_of_ne (magnitude_injective.ne hne)⟩)
      simp [t, hi0]
  have hnorm (i : ℕ × ℕ) : ‖t i‖ = ‖e (C i)‖ * (magnitude i : ℝ) ^ n := by
    dsimp only [t]
    rw [norm_mul, norm_pow, norm_three_weight]
  have hwj : (0 : ℝ) < (magnitude j : ℝ) ^ n := by
    have hjpos : 0 < (magnitude j : ℝ) := by exact_mod_cast magnitude_pos j
    positivity
  have hle : (magnitude j : ℝ) ^ n ≤ ∑ i ∈ lower j, ‖t i‖ := by
    calc
      _ ≤ ‖t j‖ := by rw [hnorm]; exact le_mul_of_one_le_left hwj.le he
      _ = ‖∑ i ∈ lower j, t i‖ := by rw [hrest, norm_neg]
      _ ≤ _ := norm_sum_le _ _
  have hupper : (∑ i ∈ lower j, ‖t i‖) / (magnitude j : ℝ) ^ n ≤
      ∑ i ∈ lower j, M * ((magnitude i : ℝ) / (magnitude j : ℝ)) ^ n := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [hnorm, div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hbound i (Finset.mem_filter.1 hi).1 e) (by positivity)) hwj.le
  exact (not_lt_of_ge ((one_le_div hwj).2 hle)) (hupper.trans_lt (hn j hjs))

open Filter in
/-- The torsion sparse test for the bases three and minus two and integral coefficients. -/
private theorem sparse_three_integral (m : ℕ) (c : Fin m → D) (e : Fin m → ℕ × ℕ)
    (hc : ∀ j, IsIntegral ℤ (c j)) :
    {n : ℕ | ∃ u : Fin m → CommGroup.torsion Dˣ,
      (∑ j, c j * ((u j).val : D) * ((3 : D) ^ (e j).1 * (1 - (3 : D)) ^ (e j).2) ^ n) = 0 ∧
      ∃ h : Fin m, (∑ j ∈ Finset.univ.filter (fun j ↦ e j = e h),
        c j * ((u j).val : D)) ≠ 0}.Finite := by
  classical
  choose A hA using fun j ↦ exists_embedding_bound (c j)
  let M := ∑ j, max (A j) 0
  let s := Finset.univ.image e
  have hfin := eventually_three_sum_ne_zero (D := D) s M
  rw [← Nat.cofinite_eq_atTop] at hfin
  refine (mem_cofinite.1 hfin).subset ?_
  rintro n ⟨u, hz, h, hh⟩ hn
  let C (i : ℕ × ℕ) := ∑ j ∈ Finset.univ.filter (fun j ↦ e j = i), c j * ((u j).val : D)
  have htor (j : Fin m) : IsOfFinOrder ((u j).val : D) :=
    (Units.coeHom D).isOfFinOrder (u j).property
  have hint (i : ℕ × ℕ) : IsIntegral ℤ (C i) := by
    refine IsIntegral.sum _ fun j _ ↦ (hc j).mul ?_
    obtain ⟨n, hn, hpow⟩ := (htor j).exists_pow_eq_one
    exact IsIntegral.of_pow hn (hpow.symm ▸ isIntegral_one)
  have hbound (i : ℕ × ℕ) (f : D →+* ℂ) : ‖f (C i)‖ ≤ M := by
    dsimp only [C]
    rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ ↦ le_max_right _ _))
    have hn : ‖f ((u j).val : D)‖ = 1 :=
      (f.toMonoidHom.isOfFinOrder (htor j)).norm_eq_one
    rw [map_mul, norm_mul, hn, mul_one]
    exact (hA j f).trans (le_max_left _ _)
  let w (i : ℕ × ℕ) := ((3 : D) ^ i.1 * (1 - (3 : D)) ^ i.2) ^ n
  have hgroup := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := s) (g := e)
    (fun _ hj ↦ Finset.mem_image_of_mem e hj)
    (fun j ↦ c j * ((u j).val : D) * w (e j))
  have hzero : ∑ i ∈ s, C i * w i = 0 := by
    refine Eq.trans ?_ (hgroup.trans hz)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [C]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.1 hj).2]
  exact hn C (fun j _ ↦ hint j) (fun j _ ↦ hbound j)
    ⟨e h, Finset.mem_image_of_mem _ (Finset.mem_univ h), hh⟩ hzero

/-- The torsion sparse test over an algebraic extension of the rationals. -/
private theorem sparse_three_algebraic : Sparse (CommGroup.torsion Dˣ) 3 := by
  classical
  intro m c e
  let : Algebra.IsAlgebraic ℤ D :=
    ⟨fun a ↦ (IsFractionRing.isAlgebraic_iff ℤ ℚ D).2 (Algebra.IsAlgebraic.isAlgebraic a)⟩
  obtain ⟨d, hd, hint⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ (Finset.univ.image c)
  let c' (j : Fin m) := (d : D) * c j
  have hc' (j : Fin m) : IsIntegral ℤ (c' j) := by
    change IsIntegral ℤ ((d : D) * c j)
    rw [← zsmul_eq_mul]
    exact hint _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  refine (sparse_three_integral m c' e hc').subset ?_
  rintro n ⟨u, hz, h, hh⟩
  refine ⟨u, ?_, h, ?_⟩
  · simp only [c', mul_assoc, ← Finset.mul_sum]
    rw [show (∑ j, c j * (((u j).val : D) *
      ((3 : D) ^ (e j).1 * (1 - (3 : D)) ^ (e j).2) ^ n)) = 0 by
        simpa only [mul_assoc, Nat.cast_ofNat] using hz, mul_zero]
  · simpa only [c', mul_assoc, ← Finset.mul_sum] using
      mul_ne_zero (Int.cast_ne_zero.2 hd) hh

end Algebraic

/-- A basis over the algebraic numbers reduces the torsion estimate to finitely many
coefficient lists, even when the original coefficients are transcendental. -/
private theorem sparse_torsion : Sparse (CommGroup.torsion Dˣ) 3 := by
  classical
  intro m c e
  let F := algebraicClosure ℚ D
  let v := Module.Basis.ofVectorSpace F D
  let s := Finset.univ.biUnion (fun j ↦ (v.repr (c j)).support)
  let A (i : Module.Basis.ofVectorSpaceIndex F D) :=
    {n : ℕ | ∃ u : Fin m → CommGroup.torsion Fˣ,
      (∑ j, v.coord i (c j) * ((u j).val : F) *
        ((3 : F) ^ (e j).1 * (1 - (3 : F)) ^ (e j).2) ^ n) = 0 ∧
      ∃ h : Fin m, (∑ j ∈ Finset.univ.filter (fun j ↦ e j = e h),
        v.coord i (c j) * ((u j).val : F)) ≠ 0}
  have hA (i : Module.Basis.ofVectorSpaceIndex F D) : (A i).Finite :=
    sparse_three_algebraic m (fun j ↦ v.coord i (c j)) e
  refine (s.finite_toSet.biUnion fun i _ ↦ hA i).subset ?_
  rintro n ⟨u, hz, h, hh⟩
  have htor (j : Fin m) : IsOfFinOrder ((u j).val : D) :=
    (Units.coeHom D).isOfFinOrder (u j).property
  have hF (j : Fin m) : ((u j).val : D) ∈ F := by
    obtain ⟨r, hr, hpow⟩ := (htor j).exists_pow_eq_one
    exact mem_algebraicClosure_iff.2 (IsAlgebraic.of_pow hr (hpow.symm ▸ isAlgebraic_one))
  let a (j : Fin m) : F := ⟨((u j).val : D), hF j⟩
  have ha (j : Fin m) : a j ≠ 0 := fun h ↦ (u j).val.ne_zero (congrArg Subtype.val h)
  let u' (j : Fin m) : CommGroup.torsion Fˣ := ⟨Units.mk0 (a j) (ha j), by
    obtain ⟨r, hr, hpow⟩ := (htor j).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨r, hr, Units.ext (Subtype.ext hpow)⟩⟩
  let w (j : Fin m) : F := ((3 : F) ^ (e j).1 * (1 - (3 : F)) ^ (e j).2) ^ n
  have hw (j : Fin m) : (w j : D) = ((3 : D) ^ (e j).1 * (1 - (3 : D)) ^ (e j).2) ^ n := by
    change algebraMap F D (w j) = _
    simp only [w, map_pow, map_mul, map_sub, map_one, map_ofNat]
  let C := ∑ j ∈ Finset.univ.filter (fun j ↦ e j = e h), c j * ((u j).val : D)
  obtain ⟨i, hi⟩ : ∃ i, v.coord i C ≠ 0 := by
    by_contra! hz
    exact hh (v.forall_coord_eq_zero_iff.1 hz)
  have himul (j : Fin m) : v.coord i (c j * ((u j).val : D)) =
      v.coord i (c j) * a j := by
    rw [mul_comm (c j)]
    change v.coord i (a j • c j) = _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hiC : (∑ j ∈ Finset.univ.filter (fun j ↦ e j = e h), v.coord i (c j) * a j) ≠ 0 := by
    simpa only [C, map_sum, himul] using hi
  have his : i ∈ s := by
    by_contra his
    apply hiC
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hi' : v.coord i (c j) = 0 := by
      apply Finsupp.notMem_support_iff.1
      exact fun h ↦ his (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, h⟩)
    rw [hi', zero_mul]
  refine Set.mem_biUnion his ⟨u', ?_, h, hiC⟩
  have hterm (j : Fin m) :
      v.coord i (c j * ((u j).val : D) * (w j : D)) = v.coord i (c j) * a j * w j := by
    rw [mul_comm _ (w j : D)]
    change v.coord i (w j • (c j * ((u j).val : D))) = _
    rw [map_smul, himul, smul_eq_mul, mul_comm]
  have hzD : ∑ j, c j * ((u j).val : D) * (w j : D) = 0 := by
    simpa only [hw, Nat.cast_ofNat] using hz
  have hz' := congrArg (v.coord i) hzD
  change ∑ j, v.coord i (c j) * a j * w j = 0
  simpa only [map_sum, hterm, map_zero] using hz'

/-- For a torsion denominator, its saturation in the algebraic closure is the full torsion
subgroup. -/
private theorem rad_eq_torsion (J : Subgroup kˣ) (h : J ≤ CommGroup.torsion kˣ) :
    Rad k J = CommGroup.torsion (AlgebraicClosure k)ˣ := by
  refine le_antisymm ?_ ?_
  · rintro x ⟨n, hn, y, hy, hyx⟩
    have hfin := (Units.map (algebraMap k (AlgebraicClosure k) : k →* AlgebraicClosure k))
      |>.isOfFinOrder (h hy)
    exact (hyx ▸ hfin).of_pow hn.ne'
  · intro x hx
    obtain ⟨n, hn, hpow⟩ := hx.exists_pow_eq_one
    exact ⟨n, hn, hpow.symm ▸ (inField (AlgebraicClosure k) J).one_mem⟩

end UnitEquations

/-- Torsion denominators satisfy both unit-equation tests in characteristic zero.
See Part B (Arithmetic inputs for UnitEquationFiniteness) of `notes/relative-general.md`. Proof
package E. -/
theorem unitEquationFiniteness_of_torsion [CharZero k] (J : Subgroup kˣ)
    (h : J ≤ CommGroup.torsion kˣ) : UnitEquationFiniteness J := by
  unfold UnitEquationFiniteness
  rw [UnitEquations.rad_eq_torsion J h]
  exact ⟨UnitEquations.binary_torsion, 3, by decide, UnitEquations.sparse_torsion⟩

-- The trivial denominator still gives the entire root-of-unity group in the tests.
example : Rad k (⊥ : Subgroup kˣ) = CommGroup.torsion (AlgebraicClosure k)ˣ := by
  ext u
  simp only [Rad, inField, Subgroup.map_bot, Subgroup.mem_sat, Subgroup.mem_bot,
    CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]

-- In particular, the finiteness hypothesis admits the trivial denominator.
example [CharZero k] : UnitEquationFiniteness (⊥ : Subgroup kˣ) :=
  unitEquationFiniteness_of_torsion ⊥ bot_le

end MilnorAlgDep.Kronecker.RationalRelative
