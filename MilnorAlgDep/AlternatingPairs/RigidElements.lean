module

public import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Rigid elements and valuations (Arason–Elman–Jacob)

This file belongs to the port of the alternating pair theorem (A. Topaz, *Algebraic dependence
and Milnor K-theory*, arXiv:2211.14665, Theorem 3.1), **not** to the blueprint. It formalizes
layer (A) of the proof: the theory of rigid elements of J. Kr. Arason, R. Elman, B. Jacob,
*Rigid elements, valuations, and realization of Witt rings*, J. Algebra 110 (1987), as
summarized in A. Topaz, *Commuting-liftable subgroups of Galois groups II*, arXiv:1208.0583,
Theorem 4. No coefficients occur.

Subgroups of `Kˣ` are handled as subsets of `K` (`IsMulSubgroup`). A *rigid pair*
(`RigidPair T H`) consists of subgroups `T ⊆ H` of `Kˣ` with `-1 ∈ T` such that every `x ∉ H` is
`T`-rigid: `1 + x ∈ T` or `1 + x⁻¹ ∈ T`. Put (AEJ §2)

* `𝒪⁻ = {x ∉ H | 1 + x ∈ T}` (`Om T H`),
* `𝒪⁺ = {x ∈ H | x 𝒪⁻ ⊆ 𝒪⁻}` (`Op T H`),
* `𝒪 = 𝒪⁻ ∪ 𝒪⁺` (`O T H`).

The pair is *preadditive* if `1 + 𝒪⁻ ⊆ 𝒪⁺`. Then `𝒪` is a valuation ring whose units lie in `H`
and whose principal units lie in `T` (AEJ Theorem 2.10; `Preadditive.valuationSubring`). If `H`
is *2-saturated* (`x² ∈ H → x ∈ H`), every rigid pair is preadditive
(`RigidPair.preadditive_of_saturated`); this is the first half of the proof of AEJ
Theorem 2.16 (Lean 3: `rigid_pair.exists_preadditive`), which in the 2-saturated case already
ends in a contradiction.

## Main results

* `MilnorAlgDep.AlternatingPairs.RigidPair.preadditive_of_saturated`
* `MilnorAlgDep.AlternatingPairs.Preadditive.valuationSubring`, with
  `Preadditive.mem_H_of_mem_unitGroup` and `Preadditive.mem_T_of_mem_principalUnitGroup`
* `MilnorAlgDep.AlternatingPairs.RigidPair.exists_valuationSubring`: a rigid pair `(T, H)` with
  `H` 2-saturated has a valuation ring `R` with `Rˣ ⊆ H` and `1 + 𝔪_R ⊆ T`.

## Implementation notes

The Lean 3 source is `src/rigid_elements/{basic,rigid_pair,valuation_subring_of_preadditive}.lean`
of `adamtopaz/lean-acl-pairs`; the names of the AEJ statements (Observation 2.3, Lemmas 2.6, 2.9)
are those of the Lean 3 comments. The general case (`H` not 2-saturated, AEJ Theorem 2.16 with
the index-2 alternative) is in `RigidElementsGeneral.lean`
(`RigidPair.exists_valuationSubring_of_sq`).
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K : Type*} [Field K]

/-- A subset of `K` which is a subgroup of `Kˣ`. -/
structure IsMulSubgroup (S : Set K) : Prop where
  zero_notMem : (0 : K) ∉ S
  one_mem : (1 : K) ∈ S
  mul_mem {x y : K} : x ∈ S → y ∈ S → x * y ∈ S
  inv_mem {x : K} : x ∈ S → x⁻¹ ∈ S

namespace IsMulSubgroup

variable {S : Set K} (hS : IsMulSubgroup S) {x y z : K}
include hS

lemma ne_zero (hx : x ∈ S) : x ≠ 0 := fun h ↦ hS.zero_notMem (h ▸ hx)

lemma inv_mem_iff : x⁻¹ ∈ S ↔ x ∈ S :=
  ⟨fun h ↦ inv_inv x ▸ hS.inv_mem h, hS.inv_mem⟩

lemma div_mem (hx : x ∈ S) (hy : y ∈ S) : x / y ∈ S := by
  rw [div_eq_mul_inv]
  exact hS.mul_mem hx (hS.inv_mem hy)

lemma mem_of_eq_mul (h : x = y * z) (hy : y ∈ S) (hz : z ∈ S) : x ∈ S :=
  h ▸ hS.mul_mem hy hz

lemma mul_mem_iff_left (hx : x ∈ S) : x * y ∈ S ↔ y ∈ S := by
  refine ⟨fun h ↦ hS.mem_of_eq_mul ?_ (hS.inv_mem hx) h, hS.mul_mem hx⟩
  rw [← mul_assoc, inv_mul_cancel₀ (hS.ne_zero hx), one_mul]

lemma mul_mem_iff_right (hy : y ∈ S) : x * y ∈ S ↔ x ∈ S := by
  rw [mul_comm]
  exact hS.mul_mem_iff_left hy

end IsMulSubgroup

/-- Arason–Elman–Jacob: a *rigid pair* consists of subgroups `T ⊆ H` of `Kˣ` (as subsets of `K`)
with `-1 ∈ T` such that every `x ∉ H` is `T`-rigid: `1 + x ∈ T` or `1 + x⁻¹ ∈ T`. -/
structure RigidPair (T H : Set K) : Prop where
  isMulSubgroup_T : IsMulSubgroup T
  isMulSubgroup_H : IsMulSubgroup H
  subset : T ⊆ H
  neg_one_mem : (-1 : K) ∈ T
  rigid : ∀ x, x ≠ 0 → x ∉ H → 1 + x ∈ T ∨ 1 + x⁻¹ ∈ T

/-- AEJ §2: `𝒪⁻ = {x ∉ H | 1 + x ∈ T}`. -/
def Om (T H : Set K) : Set K := {x | x ∉ H ∧ 1 + x ∈ T}

/-- AEJ §2: `𝒪⁺ = {x ∈ H | x 𝒪⁻ ⊆ 𝒪⁻}`. -/
def Op (T H : Set K) : Set K := {x | x ∈ H ∧ ∀ y ∈ Om T H, x * y ∈ Om T H}

/-- AEJ §2: `𝒪 = 𝒪⁻ ∪ 𝒪⁺`, the candidate valuation ring. -/
def O (T H : Set K) : Set K := Om T H ∪ Op T H

/-- AEJ Definition 2.5: the rigid pair is *preadditive* if `1 + 𝒪⁻ ⊆ 𝒪⁺`. -/
def Preadditive (T H : Set K) : Prop := ∀ x ∈ Om T H, 1 + x ∈ Op T H

namespace RigidPair

variable {T H : Set K} (rp : RigidPair T H) {a b x y z : K}
include rp

lemma mem_H_of_mem_T (hx : x ∈ T) : x ∈ H := rp.subset hx

lemma neg_one_mem_H : (-1 : K) ∈ H := rp.subset rp.neg_one_mem

lemma neg_mem_H_iff : -x ∈ H ↔ x ∈ H := by
  rw [neg_eq_neg_one_mul]
  exact rp.isMulSubgroup_H.mul_mem_iff_left rp.neg_one_mem_H

lemma ne_zero_of_mem_T (hx : x ∈ T) : x ≠ 0 := rp.isMulSubgroup_T.ne_zero hx

lemma ne_zero_of_mem_H (hx : x ∈ H) : x ≠ 0 := rp.isMulSubgroup_H.ne_zero hx

lemma one_add_ne_zero_of_mem_Om (hx : x ∈ Om T H) : 1 + x ≠ 0 := rp.ne_zero_of_mem_T hx.2

/-- Observation 2.3 (2): `0 ∈ 𝒪⁻`. -/
lemma zero_mem_Om : (0 : K) ∈ Om T H :=
  ⟨rp.isMulSubgroup_H.zero_notMem, by rw [add_zero]; exact rp.isMulSubgroup_T.one_mem⟩

/-- Observation 2.3 (1): `1 ∈ 𝒪⁺`. -/
lemma one_mem_Op : (1 : K) ∈ Op T H :=
  ⟨rp.isMulSubgroup_H.one_mem, fun y hy ↦ by rwa [one_mul]⟩

/-- Observation 2.3 (1): `𝒪⁺` is closed under multiplication. -/
lemma mul_mem_Op (hx : x ∈ Op T H) (hy : y ∈ Op T H) : x * y ∈ Op T H :=
  ⟨rp.isMulSubgroup_H.mul_mem hx.1 hy.1, fun z hz ↦ by
    rw [mul_assoc]
    exact hx.2 _ (hy.2 z hz)⟩

omit rp in
lemma notMem_Op_of_mem_Om (hx : x ∈ Om T H) : x ∉ Op T H := fun h ↦ hx.1 h.1

/-- Observation 2.3 (3), first half: if `x ≠ 0` and `x ∈ 𝒪⁻` then `x⁻¹ ∉ 𝒪⁻`. -/
lemma inv_notMem_Om (hx0 : x ≠ 0) (hx : x ∈ Om T H) : x⁻¹ ∉ Om T H := by
  intro h
  apply hx.1
  have h1 := rp.ne_zero_of_mem_T h.2
  have h2 := rp.one_add_ne_zero_of_mem_Om hx
  refine rp.mem_H_of_mem_T (rp.isMulSubgroup_T.mem_of_eq_mul ?_ hx.2
    (rp.isMulSubgroup_T.inv_mem h.2))
  rw [add_comm 1 x] at h2 ⊢
  field_simp

/-- Observation 2.3 (3), second half: if `x ≠ 0`, `x ∉ H` and `x⁻¹ ∉ 𝒪⁻` then `x ∈ 𝒪⁻`. -/
lemma mem_Om_of_inv_notMem (hx0 : x ≠ 0) (hxH : x ∉ H) (h : x⁻¹ ∉ Om T H) : x ∈ Om T H := by
  refine ⟨hxH, ?_⟩
  rcases rp.rigid x hx0 hxH with h' | h'
  · exact h'
  · exact absurd ⟨fun c ↦ hxH (rp.isMulSubgroup_H.inv_mem_iff.1 c), h'⟩ h

/-- Observation 2.3 (4): if `x ∈ H ∖ 𝒪⁺` then `x⁻¹` is a product of two elements of `𝒪⁻`. -/
lemma exists_inv_eq_mul (hx : x ∈ H) (hx' : x ∉ Op T H) :
    ∃ y ∈ Om T H, ∃ z ∈ Om T H, x⁻¹ = y * z := by
  have hx0 := rp.ne_zero_of_mem_H hx
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ Om T H, x * y ∉ Om T H := by
    by_contra! h
    exact hx' ⟨hx, h⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hxy
    exact hxy rp.zero_mem_Om
  have hxyH : x * y ∉ H := fun c ↦ hy.1 ((rp.isMulSubgroup_H.mul_mem_iff_left hx).1 c)
  refine ⟨y, hy, (x * y)⁻¹, ?_, ?_⟩
  · refine rp.mem_Om_of_inv_notMem (inv_ne_zero (mul_ne_zero hx0 hy0))
      (fun c ↦ hxyH (rp.isMulSubgroup_H.inv_mem_iff.1 c)) ?_
    rwa [inv_inv]
  · field_simp

/-- Observation 2.3 (5): `x ∈ 𝒪⁻ → -x / (1 + x) ∈ 𝒪⁻`. -/
lemma neg_div_one_add_mem_Om (hx : x ∈ Om T H) : -x / (1 + x) ∈ Om T H := by
  have h1 := rp.one_add_ne_zero_of_mem_Om hx
  refine ⟨fun c ↦ hx.1 ?_, ?_⟩
  · have : x = -1 * (-x / (1 + x)) * (1 + x) := by field_simp
    rw [this]
    exact rp.isMulSubgroup_H.mul_mem (rp.isMulSubgroup_H.mul_mem rp.neg_one_mem_H c)
      (rp.mem_H_of_mem_T hx.2)
  · have : 1 + -x / (1 + x) = (1 + x)⁻¹ := by field_simp; ring
    rw [this]
    exact rp.isMulSubgroup_T.inv_mem hx.2

/-- AEJ Lemma 2.6 (2) ⟹ (1): if `1 - x y ∈ T` for all `x, y ∈ 𝒪⁻`, the pair is preadditive. -/
lemma preadditive_of_one_sub_mul_mem (h : ∀ x ∈ Om T H, ∀ y ∈ Om T H, 1 - x * y ∈ T) :
    Preadditive T H := by
  intro x hx
  refine ⟨rp.mem_H_of_mem_T hx.2, fun y hy ↦ ⟨fun c ↦ hy.1 ?_, ?_⟩⟩
  · exact (rp.isMulSubgroup_H.mul_mem_iff_left (rp.mem_H_of_mem_T hx.2)).1 c
  · have h1 := rp.one_add_ne_zero_of_mem_Om hy
    have : 1 + (1 + x) * y = (1 + y) * (1 - x * (-y / (1 + y))) := by field_simp; ring
    rw [this]
    exact rp.isMulSubgroup_T.mul_mem hy.2 (h x hx _ (rp.neg_div_one_add_mem_Om hy))

/-- The auxiliary claim `(*)` on page 458 of AEJ: if `a, b ∈ 𝒪⁻` and `1 - a b ∉ T`, then
`(-a)⁻¹ (1 - a b) ∈ T`. -/
lemma neg_inv_mul_one_sub_mem (ha : a ∈ Om T H) (hb : b ∈ Om T H) (hab : 1 - a * b ∉ T) :
    (-a)⁻¹ * (1 - a * b) ∈ T := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, sub_zero] at hab
    exact hab rp.isMulSubgroup_T.one_mem
  have h1a := rp.one_add_ne_zero_of_mem_Om ha
  have h1b := rp.one_add_ne_zero_of_mem_Om hb
  set y := -a * (1 + b) / (1 + a) with hy
  have hy0 : y ≠ 0 := by
    rw [hy]
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.2 ha0) h1b) h1a
  have hyH : y ∉ H := by
    intro c
    apply ha.1
    have : a = -1 * y * (1 + a) * (1 + b)⁻¹ := by rw [hy]; field_simp
    rw [this]
    exact rp.isMulSubgroup_H.mul_mem (rp.isMulSubgroup_H.mul_mem
      (rp.isMulSubgroup_H.mul_mem rp.neg_one_mem_H c) (rp.mem_H_of_mem_T ha.2))
      (rp.isMulSubgroup_H.inv_mem (rp.mem_H_of_mem_T hb.2))
  rcases rp.rigid y hy0 hyH with h | h
  · refine absurd (rp.isMulSubgroup_T.mem_of_eq_mul ?_ h ha.2) hab
    rw [hy]
    field_simp
    ring
  · refine rp.isMulSubgroup_T.mem_of_eq_mul ?_ h hb.2
    rw [hy]
    field_simp
    ring

/-- Corollary of the auxiliary claim: if `a, b ∈ 𝒪⁻` and `1 - a b ∉ T` then `a b⁻¹ ∈ T`. -/
lemma mul_inv_mem_of_one_sub_notMem (ha : a ∈ Om T H) (hb : b ∈ Om T H) (hab : 1 - a * b ∉ T) :
    a * b⁻¹ ∈ T := by
  have h1 := rp.neg_inv_mul_one_sub_mem ha hb hab
  have h2 := rp.neg_inv_mul_one_sub_mem hb ha (by rwa [mul_comm])
  have hab0 : 1 - a * b ≠ 0 := by
    intro c
    rw [c, mul_zero] at h1
    exact rp.isMulSubgroup_T.zero_notMem h1
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp only [neg_zero, inv_zero, zero_mul] at h1
    exact rp.isMulSubgroup_T.zero_notMem h1
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp only [neg_zero, inv_zero, zero_mul] at h2
    exact rp.isMulSubgroup_T.zero_notMem h2
  refine rp.isMulSubgroup_T.mem_of_eq_mul ?_ (rp.isMulSubgroup_T.inv_mem h1) h2
  rw [mul_comm b a]
  field_simp

/-- If `H` is 2-saturated, every rigid pair `(T, H)` is preadditive. This is the first part of the
proof of AEJ Theorem 2.16 (Lean 3 `rigid_pair.exists_preadditive`): for `a, b ∈ 𝒪⁻` with
`1 - a b ∉ T` one gets `a² ∈ T ⊆ H`, hence `a ∈ H`, which contradicts `a ∈ 𝒪⁻`. -/
theorem preadditive_of_saturated (hsat : ∀ x : K, x * x ∈ H → x ∈ H) : Preadditive T H := by
  refine rp.preadditive_of_one_sub_mul_mem fun a ha b hb ↦ ?_
  by_contra hab
  have ht := rp.neg_inv_mul_one_sub_mem ha hb hab
  have hab' := rp.mul_inv_mem_of_one_sub_notMem ha hb hab
  set t := (-a)⁻¹ * (1 - a * b) with htdef
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_mul, sub_zero] at hab
    exact hab rp.isMulSubgroup_T.one_mem
  have hb0 : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, sub_zero] at hab
    exact hab rp.isMulSubgroup_T.one_mem
  have ht0 := rp.ne_zero_of_mem_T ht
  have hatH : a * t ∉ H := fun c ↦
    ha.1 ((rp.isMulSubgroup_H.mul_mem_iff_right (rp.mem_H_of_mem_T ht)).1 c)
  have hat : 1 + a * t = a * b := by rw [htdef]; field_simp; ring
  rcases rp.rigid (a * t) (mul_ne_zero ha0 ht0) hatH with h | h
  · rw [hat] at h
    apply ha.1
    refine hsat a (rp.mem_H_of_mem_T (rp.isMulSubgroup_T.mem_of_eq_mul ?_ h hab'))
    field_simp
  · apply hb.1
    refine rp.mem_H_of_mem_T (rp.isMulSubgroup_T.mem_of_eq_mul ?_ h ht)
    have : 1 + (a * t)⁻¹ = (1 + a * t) / (a * t) := by field_simp; ring
    rw [this, hat]
    field_simp

end RigidPair

namespace Preadditive

variable {T H : Set K} (rp : RigidPair T H) {a b x y z : K}
include rp

/-- AEJ Lemma 2.6 (3): if `1 + x ∈ 𝒪⁺` and `y ∈ 𝒪⁻` then `1 - x y ∈ T ∩ 𝒪⁺`. -/
lemma one_sub_mul_mem (hp : Preadditive T H) (hx : 1 + x ∈ Op T H) (hy : y ∈ Om T H) :
    1 - x * y ∈ T ∧ 1 - x * y ∈ Op T H := by
  have h1 := rp.one_add_ne_zero_of_mem_Om hy
  have hy' := rp.neg_div_one_add_mem_Om hy
  have hxy := hx.2 _ hy'
  have : 1 - x * y = (1 + y) * (1 + (1 + x) * (-y / (1 + y))) := by field_simp; ring
  rw [this]
  exact ⟨rp.isMulSubgroup_T.mul_mem hy.2 hxy.2, rp.mul_mem_Op (hp y hy) (hp _ hxy)⟩

/-- AEJ Lemma 2.6 (1) ⟹ (2): `1 - x y ∈ T` for `x, y ∈ 𝒪⁻`. -/
lemma one_sub_mul_mem_T (hp : Preadditive T H) (hx : x ∈ Om T H) (hy : y ∈ Om T H) :
    1 - x * y ∈ T :=
  (one_sub_mul_mem rp hp (hp x hx) hy).1

/-- AEJ Lemma 2.9 (1): if `x, y ∈ 𝒪⁻` and `x y ∈ H` then `x y ∈ 𝒪⁺`. -/
lemma mul_mem_Op_of_mem_H (hp : Preadditive T H) (hx : x ∈ Om T H) (hy : y ∈ Om T H)
    (hxy : x * y ∈ H) : x * y ∈ Op T H := by
  refine ⟨hxy, fun z hz ↦ ⟨fun c ↦ hz.1 ((rp.isMulSubgroup_H.mul_mem_iff_left hxy).1 c), ?_⟩⟩
  have h1 := (one_sub_mul_mem rp hp (hp x hx) hy).2
  have h2 := (one_sub_mul_mem rp hp (x := -(x * y)) (by rwa [← sub_eq_add_neg]) hz).1
  rwa [neg_mul, sub_neg_eq_add] at h2

/-- AEJ Lemma 2.9 (2): if `x ∉ 𝒪` then `x⁻¹ ∈ 𝒪`. -/
lemma inv_mem_O_of_notMem (hp : Preadditive T H) (hx : x ∉ O T H) : x⁻¹ ∈ O T H := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx (Or.inl rp.zero_mem_Om)
  by_cases hxH : x ∈ H
  · obtain ⟨y, hy, z, hz, hyz⟩ := rp.exists_inv_eq_mul hxH (fun c ↦ hx (Or.inr c))
    right
    rw [hyz]
    exact mul_mem_Op_of_mem_H rp hp hy hz (hyz ▸ rp.isMulSubgroup_H.inv_mem hxH)
  · left
    refine rp.mem_Om_of_inv_notMem (inv_ne_zero hx0)
      (fun c ↦ hxH (rp.isMulSubgroup_H.inv_mem_iff.1 c)) ?_
    rw [inv_inv]
    exact fun c ↦ hx (Or.inl c)

/-- AEJ Lemma 2.9 (3): `-1 ∈ 𝒪⁺`. -/
lemma neg_one_mem_Op (hp : Preadditive T H) : (-1 : K) ∈ Op T H := by
  have hO : (-1 : K) ∈ O T H := by
    by_contra h
    have := inv_mem_O_of_notMem rp hp h
    rw [inv_neg, inv_one] at this
    exact h this
  rcases hO with h | h
  · exact absurd rp.neg_one_mem_H h.1
  · exact h

lemma neg_mem_Om (hp : Preadditive T H) (hx : x ∈ Om T H) : -x ∈ Om T H := by
  rw [neg_eq_neg_one_mul]
  exact (neg_one_mem_Op rp hp).2 x hx

/-- `𝒪` is closed under multiplication. -/
lemma mul_mem_O (hp : Preadditive T H) (hx : x ∈ O T H) (hy : y ∈ O T H) : x * y ∈ O T H := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · by_cases hxy : x * y ∈ H
    · exact Or.inr (mul_mem_Op_of_mem_H rp hp hx hy hxy)
    · refine Or.inl ⟨hxy, ?_⟩
      have := one_sub_mul_mem_T rp hp (neg_mem_Om rp hp hx) hy
      rwa [neg_mul, sub_neg_eq_add] at this
  · rw [mul_comm]
    exact Or.inl (hy.2 x hx)
  · exact Or.inl (hx.2 y hy)
  · exact Or.inr (rp.mul_mem_Op hx hy)

lemma zero_mem_O : (0 : K) ∈ O T H := Or.inl rp.zero_mem_Om

lemma one_mem_O : (1 : K) ∈ O T H := Or.inr rp.one_mem_Op

lemma neg_mem_O (hp : Preadditive T H) (hx : x ∈ O T H) : -x ∈ O T H := by
  rw [neg_eq_neg_one_mul]
  exact mul_mem_O rp hp (Or.inr (neg_one_mem_Op rp hp)) hx

lemma mem_or_inv_mem_O (hp : Preadditive T H) (x : K) : x ∈ O T H ∨ x⁻¹ ∈ O T H := by
  by_cases hx : x ∈ O T H
  · exact Or.inl hx
  · exact Or.inr (inv_mem_O_of_notMem rp hp hx)

/-- `1 + 𝒪 ⊆ 𝒪` (Lean 3 `rigid_pair.preadditive.one_plus_mem`). -/
lemma one_add_mem_O (hp : Preadditive T H) (hz : z ∈ O T H) : 1 + z ∈ O T H := by
  by_cases hz1 : z = -1
  · rw [hz1, add_neg_cancel]
    exact zero_mem_O rp
  rcases hz with hz | hz
  · exact Or.inr (hp z hz)
  have hz1' : 1 + z ≠ 0 := fun c ↦ hz1 (by linear_combination c)
  -- for `y ∈ 𝒪⁻`, `1 + (1 + z) y ∈ T`
  have key : ∀ y ∈ Om T H, 1 + (1 + z) * y ∈ T := by
    intro y hy
    have hnz : -z ∈ Op T H := by
      rw [neg_eq_neg_one_mul]
      exact rp.mul_mem_Op (neg_one_mem_Op rp hp) hz
    have := (one_sub_mul_mem rp hp (x := -(1 + z)) (by rwa [neg_add, add_neg_cancel_left]) hy).1
    rwa [neg_mul, sub_neg_eq_add] at this
  by_cases hzH : 1 + z ∈ H
  · exact Or.inr ⟨hzH, fun y hy ↦
      ⟨fun c ↦ hy.1 ((rp.isMulSubgroup_H.mul_mem_iff_left hzH).1 c), key y hy⟩⟩
  · -- `w = -(1 + z) ∈ 𝒪⁻`
    have hwH : -(1 + z) ∉ H := fun c ↦ hzH (rp.neg_mem_H_iff.1 c)
    have hw : -(1 + z) ∈ Om T H := by
      refine rp.mem_Om_of_inv_notMem (neg_ne_zero.2 hz1') hwH fun c ↦ ?_
      have := key _ c
      rw [inv_neg, mul_neg, mul_inv_cancel₀ hz1', add_neg_cancel] at this
      exact rp.isMulSubgroup_T.zero_notMem this
    left
    have := (neg_one_mem_Op rp hp).2 _ hw
    rwa [neg_one_mul, neg_neg] at this

lemma add_mem_O (hp : Preadditive T H) (hx : x ∈ O T H) (hy : y ∈ O T H) : x + y ∈ O T H := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rwa [zero_add]
  rcases eq_or_ne y 0 with rfl | hy0
  · rwa [add_zero]
  rcases mem_or_inv_mem_O rp hp (y / x) with h | h
  · have : x + y = x * (1 + y / x) := by field_simp
    rw [this]
    exact mul_mem_O rp hp hx (one_add_mem_O rp hp h)
  · rw [inv_div] at h
    have : x + y = y * (1 + x / y) := by field_simp; ring
    rw [this]
    exact mul_mem_O rp hp hy (one_add_mem_O rp hp h)

/-- AEJ Theorem 2.10: if the rigid pair `(T, H)` is preadditive, `𝒪 = 𝒪⁻ ∪ 𝒪⁺` is a valuation
ring of `K` (Lean 3 `rigid_pair.preadditive.valuation_subring`). -/
def valuationSubring (hp : Preadditive T H) : ValuationSubring K where
  carrier := O T H
  mul_mem' := mul_mem_O rp hp
  one_mem' := one_mem_O rp
  add_mem' := add_mem_O rp hp
  zero_mem' := zero_mem_O rp
  neg_mem' := neg_mem_O rp hp
  mem_or_inv_mem' := mem_or_inv_mem_O rp hp

lemma mem_valuationSubring (hp : Preadditive T H) :
    x ∈ valuationSubring rp hp ↔ x ∈ O T H := Iff.rfl

/-- The units of `𝒪` lie in `H` (Lean 3 `rigid_pair.preadditive.mem_of_mem_units`). -/
theorem mem_H_of_mem_unitGroup (hp : Preadditive T H) {u : Kˣ}
    (hu : u ∈ (valuationSubring rp hp).unitGroup) : (u : K) ∈ H := by
  set R := valuationSubring rp hp
  have hv : R.valuation (u : K) = 1 := hu
  have h1 : (u : K) ∈ O T H := R.mem_of_valuation_le_one _ hv.le
  have h2 : (u : K)⁻¹ ∈ O T H :=
    R.mem_of_valuation_le_one _ (by rw [map_inv₀, hv, inv_one])
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd h2 (rp.inv_notMem_Om u.ne_zero h1)
    · exact absurd (rp.isMulSubgroup_H.inv_mem_iff.1 h2.1) h1.1
  · exact h1.1

/-- The principal units of `𝒪` lie in `T` (Lean 3
`rigid_pair.preadditive.mem_of_mem_principal_units`). -/
theorem mem_T_of_mem_principalUnitGroup (hp : Preadditive T H) {u : Kˣ}
    (hu : u ∈ (valuationSubring rp hp).principalUnitGroup) : (u : K) ∈ T := by
  set R := valuationSubring rp hp
  have hv : R.valuation ((u : K) - 1) < 1 := hu
  set d := (u : K) - 1 with hd
  have hu' : (u : K) = 1 + d := by rw [hd]; ring
  rcases eq_or_ne d 0 with h0 | h0
  · rw [hu', h0, add_zero]
    exact rp.isMulSubgroup_T.one_mem
  have hdO : d ∈ O T H := R.mem_of_valuation_le_one _ hv.le
  have hdinv : d⁻¹ ∉ O T H := by
    intro c
    have : R.valuation d⁻¹ ≤ 1 := (R.valuation_le_one_iff _).2 c
    rw [map_inv₀] at this
    have hpos : 0 < R.valuation d := by
      rw [pos_iff_ne_zero]
      exact (Valuation.ne_zero_iff _).2 h0
    exact absurd hv (not_lt.2 ((inv_le_one₀ hpos).1 this))
  rcases hdO with hdO | hdO
  · rw [hu']
    exact hdO.2
  · have hdinvH : d⁻¹ ∈ H := rp.isMulSubgroup_H.inv_mem hdO.1
    obtain ⟨y, hy, z, hz, hyz⟩ := rp.exists_inv_eq_mul hdinvH (fun c ↦ hdinv (Or.inr c))
    rw [inv_inv] at hyz
    have := one_sub_mul_mem_T rp hp (neg_mem_Om rp hp hy) hz
    rwa [neg_mul, sub_neg_eq_add, ← hyz, ← hu'] at this

end Preadditive

namespace RigidPair

variable {T H : Set K}

/-- **Rigid elements give a valuation** (Arason–Elman–Jacob, AEJ Theorems 2.10 and 2.16, in the
2-saturated case; cf. 1208.0583, Theorem 4): if `(T, H)` is a rigid pair and `H` is 2-saturated,
there is a valuation ring `R` of `K` with `Rˣ ⊆ H` and `1 + 𝔪_R ⊆ T`. -/
theorem exists_valuationSubring (rp : RigidPair T H) (hsat : ∀ x : K, x * x ∈ H → x ∈ H) :
    ∃ R : ValuationSubring K, (∀ u ∈ R.unitGroup, (u : K) ∈ H) ∧
      ∀ u ∈ R.principalUnitGroup, (u : K) ∈ T := by
  have hp := rp.preadditive_of_saturated hsat
  exact ⟨Preadditive.valuationSubring rp hp,
    fun _ hu ↦ Preadditive.mem_H_of_mem_unitGroup rp hp hu,
    fun _ hu ↦ Preadditive.mem_T_of_mem_principalUnitGroup rp hp hu⟩

end RigidPair

end MilnorAlgDep.AlternatingPairs
