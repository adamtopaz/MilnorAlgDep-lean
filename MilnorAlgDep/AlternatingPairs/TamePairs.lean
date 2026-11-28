module

public import MilnorAlgDep.AlternatingPairs.Centre
public import MilnorAlgDep.Kronecker.Places
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Tame pairs without constants

This file belongs to the port of the alternating pair theorem, **not** to the blueprint. It is
the bridge to `MilnorAlgDep/Kronecker/TameValues.lean` and `Places.lean`, which formalize the tame
pairs of Blueprint Section 9 (Definition 9.8 (tame pair), Lemma 9.10 (rational values),
Corollary 9.11, Theorem 9.12 (places)).

**Tame pairs without constants** (`exists_valuationSubring_of_tame`). Let `m : Kˣ → Λ` and
`u : Kˣ → A` (`A` a `Λ`-vector space, `Λ` with `2 ≠ 0` satisfying the Key Claim, e.g. `Λ = ℚ`) be
homomorphisms with `m(x) u(y) = m(y) u(x)` whenever `x + y = 1` (hypothesis (ii) of `TamePair`).
No subfield of constants and no characteristic assumption are needed. Then there is a valuation
ring `R` of `K` such that `m` and `u` kill `1 + 𝔪_R`, and either `m` kills `Rˣ`, or `u = m · c` on
`Rˣ` for a constant `c ∈ A`. Proof: in `D = Λ m + {λ ∘ u | λ ∈ A^*}` the homomorphism `m` lies in
the centre `Z(D)`. If `Z(D) ≠ D`, Proposition 3.7 gives `m(Rˣ) = 0`; otherwise `D` is alternating
and Theorem 3.1 gives rank `≤ 1` on `Rˣ`.

**Comparison with `TamePair.valuationSubring`.** For a `TamePair P` (with constants `k` and
`CharZero K`), `(N, N)` with `N = ker m` is a rigid pair with `N` 2-saturated
(`TamePair.rigidPair_N`), and the valuation ring `𝒪⁻ ∪ 𝒪⁺` of Arason–Elman–Jacob is exactly
`P.valuationSubring = S ∪ U ∪ {0}` (`TamePair.valuationSubring_eq_preadditive`): `Places.lean`
is the special case `T = H = ker m` of `RigidElements.lean`.

What each gives that the other does not:

* `TamePair.valuationSubring` (Blueprint Theorem 9.12 (a); constants `k`, `u` injective modulo
  torsion on `kˣ`): an explicit ring, which contains `k`, on whose units `m` vanishes (always the
  first alternative), and the further results of `Places.lean` (`TamePair.m_pos_iff_of_mem_S`,
  `TamePair.exists_sign`, `TamePair.HasValue.add`, ...: sign consistency, the place, additivity of
  values in transcendence degree one). Its rigidity input, property (R)
  (`TamePair.m_one_add_eq_zero_or_eq`, Blueprint Corollary 9.11), comes from the rational values
  lemma (`TamePair.rationalValues`, Blueprint Lemma 9.10), which uses `k`.
* `exists_valuationSubring_of_tame`: no `k`, any characteristic, `m` with values in any `Λ` as
  above; but `R` need not contain any given subfield, the second alternative (`u = m · c` on
  units, the case where `(m, u)` is alternating of rank one) can occur, and `R` is obtained
  non-constructively from Theorem 3.1 / Proposition 3.7. Applied to a `TamePair`
  (`TamePair.exists_valuationSubring_of_rel`) it ignores hypothesis (i).

## Main results

* `MilnorAlgDep.AlternatingPairs.exists_valuationSubring_of_tame`, `..._rat`
* `MilnorAlgDep.TamePair.exists_valuationSubring_of_rel`
* `MilnorAlgDep.TamePair.rigidPair_N`, `MilnorAlgDep.TamePair.valuationSubring_eq_preadditive`
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K Λ A : Type*} [Field K] [Field Λ] [AddCommGroup A] [Module Λ A]

/-- The subspace `Λ m + {λ ∘ u | λ ∈ A^*}` of `Hom(Kˣ, Λ)`. -/
def tameSpan (m : Additive Kˣ →+ Λ) (u : Additive Kˣ →+ A) : Submodule Λ (Additive Kˣ →+ Λ) :=
  Submodule.span Λ (insert m (Set.range fun l : Module.Dual Λ A ↦ l.toAddMonoidHom.comp u))

lemma mem_tameSpan_left (m : Additive Kˣ →+ Λ) (u : Additive Kˣ →+ A) : m ∈ tameSpan m u :=
  Submodule.subset_span (Set.mem_insert _ _)

lemma mem_tameSpan_right (m : Additive Kˣ →+ Λ) (u : Additive Kˣ →+ A) (l : Module.Dual Λ A) :
    l.toAddMonoidHom.comp u ∈ tameSpan m u :=
  Submodule.subset_span (Set.mem_insert_of_mem _ ⟨l, rfl⟩)

/-- Under hypothesis (ii), `m` lies in the centre of `tameSpan m u`. -/
lemma mem_centre_tameSpan {m : Additive Kˣ →+ Λ} {u : Additive Kˣ →+ A}
    (h : ∀ x y : Kˣ, (x : K) + y = 1 → m (.ofMul x) • u (.ofMul y) = m (.ofMul y) • u (.ofMul x)) :
    m ∈ centre (tameSpan m u) := by
  refine ⟨mem_tameSpan_left m u, fun g hg ↦ ?_⟩
  induction hg using Submodule.span_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨l, rfl⟩
    · exact IsAlternatingPair.refl _
    · intro x y hxy
      have := congrArg l (h x y hxy)
      simp only [map_smul, smul_eq_mul] at this
      simpa using this
  | zero => exact (IsAlternatingPair.zero_left m).symm
  | add g g' _ _ hg hg' => exact hg.add_right hg'
  | smul c g _ hg => exact hg.smul_right c

/-- In a vector space, a vector killed by all linear forms is zero. -/
lemma eq_of_forall_dual {a b : A} (h : ∀ l : Module.Dual Λ A, l a = l b) : a = b := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff Λ]
  intro l
  rw [map_sub, h l, sub_self]

/-- **Tame pairs without constants**: if `m(x) u(y) = m(y) u(x)` whenever
`x + y = 1`, there is a valuation ring `R` of `K` such that `m` and `u` kill `1 + 𝔪_R`, and either
`m` kills `Rˣ`, or `u = m · c` on `Rˣ` for some `c ∈ A`. -/
theorem exists_valuationSubring_of_tame (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    (m : Additive Kˣ →+ Λ) (u : Additive Kˣ →+ A)
    (h : ∀ x y : Kˣ, (x : K) + y = 1 → m (.ofMul x) • u (.ofMul y) = m (.ofMul y) • u (.ofMul x)) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, m (.ofMul x) = 0 ∧ u (.ofMul x) = 0) ∧
      ((∀ x ∈ R.unitGroup, m (.ofMul x) = 0) ∨
        ∃ c : A, ∀ x ∈ R.unitGroup, u (.ofMul x) = m (.ofMul x) • c) := by
  set D := tameSpan m u
  have hmZ := mem_centre_tameSpan h
  -- `D` kills an element iff `m` and `u` do
  have hkill : ∀ x : Kˣ, (∀ f ∈ D, f (.ofMul x) = 0) → m (.ofMul x) = 0 ∧ u (.ofMul x) = 0 := by
    intro x hx
    refine ⟨hx m (mem_tameSpan_left m u), eq_of_forall_dual (Λ := Λ) fun l ↦ ?_⟩
    simpa using hx _ (mem_tameSpan_right m u l)
  by_cases hD : centre D = D
  · have hDalt : ∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g := fun f hf g hg ↦
      (hD.symm ▸ hf : f ∈ centre D).2 g hg
    obtain ⟨R, x₀, -, hP, hU⟩ := exists_valuationSubring_of_forall_isAlternatingPair h2 hkey hDalt
    refine ⟨R, fun x hx ↦ hkill x fun f hf ↦ hP f hf x hx, ?_⟩
    by_cases hm0 : m (.ofMul x₀) = 0
    · exact Or.inl (hU m (mem_tameSpan_left m u) hm0)
    · refine Or.inr ⟨(m (.ofMul x₀))⁻¹ • u (.ofMul x₀), fun x hx ↦
        eq_of_forall_dual (Λ := Λ) fun l ↦ ?_⟩
      have hφ : l.toAddMonoidHom.comp u - (l (u (.ofMul x₀)) / m (.ofMul x₀)) • m ∈ D :=
        D.sub_mem (mem_tameSpan_right m u l) (D.smul_mem _ (mem_tameSpan_left m u))
      have := hU _ hφ (by simp [div_mul_cancel₀ _ hm0]) x hx
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, AddMonoidHom.smul_apply, smul_eq_mul, sub_eq_zero] at this
      rw [this, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
  · obtain ⟨R, hP, hU⟩ := proposition_3_7 h2 hkey hD
    exact ⟨R, fun x hx ↦ hkill x fun f hf ↦ hP f hf x hx, Or.inl fun x hx ↦ hU m hmZ x hx⟩

/-- Tame pairs without constants, for `Λ = ℚ`. -/
theorem exists_valuationSubring_of_tame_rat {A : Type*} [AddCommGroup A] [Module ℚ A]
    (m : Additive Kˣ →+ ℚ) (u : Additive Kˣ →+ A)
    (h : ∀ x y : Kˣ, (x : K) + y = 1 → m (.ofMul x) • u (.ofMul y) = m (.ofMul y) • u (.ofMul x)) :
    ∃ R : ValuationSubring K,
      (∀ x ∈ R.principalUnitGroup, m (.ofMul x) = 0 ∧ u (.ofMul x) = 0) ∧
      ((∀ x ∈ R.unitGroup, m (.ofMul x) = 0) ∨
        ∃ c : A, ∀ x ∈ R.unitGroup, u (.ofMul x) = m (.ofMul x) • c) :=
  exists_valuationSubring_of_tame (by norm_num) keyClaim_of_isPrimeField m u h

end MilnorAlgDep.AlternatingPairs

namespace MilnorAlgDep.TamePair

open AlternatingPairs

variable {K : Type*} [Field K] {k : Subfield K} {A : Type*} [AddCommGroup A] [Module ℚ A]
variable (P : TamePair K k A)

/-- `m` as a bundled homomorphism `Kˣ → ℚ`. -/
def mHom : Additive Kˣ →+ ℚ :=
  AddMonoidHom.mk' (fun x ↦ P.m (x.toMul : K)) fun x y ↦ by
    simp only [toMul_add, Units.val_mul]
    exact P.m_mul _ _ x.toMul.ne_zero y.toMul.ne_zero

/-- `u` as a bundled homomorphism `Kˣ → A`. -/
def uHom : Additive Kˣ →+ A :=
  AddMonoidHom.mk' (fun x ↦ P.u (x.toMul : K)) fun x y ↦ by
    simp only [toMul_add, Units.val_mul]
    exact P.u_mul _ _ x.toMul.ne_zero y.toMul.ne_zero

@[simp] lemma mHom_apply (x : Kˣ) : P.mHom (.ofMul x) = P.m x := rfl

@[simp] lemma uHom_apply (x : Kˣ) : P.uHom (.ofMul x) = P.u x := rfl

/-- **A tame pair has a valuation ring without using its constants**: hypothesis (ii) alone gives
a valuation ring `R` with `m, u` trivial on `1 + 𝔪_R`, and `m = 0` on `Rˣ` or `u = m · c` on
`Rˣ` (`exists_valuationSubring_of_tame_rat`). -/
theorem exists_valuationSubring_of_rel :
    ∃ R : ValuationSubring K,
      (∀ z : K, z ≠ 0 → R.valuation (z - 1) < 1 → P.m z = 0 ∧ P.u z = 0) ∧
      ((∀ z : K, z ≠ 0 → R.valuation z = 1 → P.m z = 0) ∨
        ∃ c : A, ∀ z : K, z ≠ 0 → R.valuation z = 1 → P.u z = P.m z • c) := by
  obtain ⟨R, hP, hU⟩ := exists_valuationSubring_of_tame_rat P.mHom P.uHom fun x y hxy ↦ by
    have hx1 : (x : K) ≠ 1 := fun h ↦ y.ne_zero (by linear_combination hxy - h)
    have hy : (y : K) = 1 - x := by linear_combination hxy
    have := P.m_one_sub_smul_u x x.ne_zero hx1
    simp only [mHom_apply, uHom_apply, hy]
    exact this.symm
  refine ⟨R, fun z hz hv ↦ ?_, ?_⟩
  · exact hP (Units.mk0 z hz) hv
  · rcases hU with hU | ⟨c, hc⟩
    · exact Or.inl fun z hz hv ↦ hU (Units.mk0 z hz) hv
    · exact Or.inr ⟨c, fun z hz hv ↦ hc (Units.mk0 z hz) hv⟩

variable [CharZero K]

/-- For a tame pair, `(N, N)` with `N = ker m` is a rigid pair (by property (R),
`m_one_add_eq_zero_or_eq`, Blueprint Corollary 9.11). -/
theorem rigidPair_N : RigidPair P.N P.N := by
  have hN : IsMulSubgroup P.N :=
    { zero_notMem := fun h ↦ h.1 rfl
      one_mem := ⟨one_ne_zero, P.m_one⟩
      mul_mem := fun hx hy ↦ ⟨mul_ne_zero hx.1 hy.1, by
        rw [P.m_mul _ _ hx.1 hy.1, hx.2, hy.2, add_zero]⟩
      inv_mem := fun hx ↦ ⟨inv_ne_zero hx.1, by rw [P.m_inv hx.1, hx.2, neg_zero]⟩ }
  refine ⟨hN, hN, subset_rfl, ⟨neg_ne_zero.2 one_ne_zero, P.m_neg_one⟩, fun x hx0 hxN ↦ ?_⟩
  have hm : P.m x ≠ 0 := fun h ↦ hxN ⟨hx0, h⟩
  have h1x : 1 + x ≠ 0 := by
    intro h
    apply hm
    rw [show x = -1 by linear_combination h, P.m_neg_one]
  rcases m_one_add_eq_zero_or_eq hm with h | h
  · exact Or.inl ⟨h1x, h⟩
  · right
    have e : 1 + x⁻¹ = (1 + x) / x := by field_simp; ring
    refine ⟨by rw [e]; exact div_ne_zero h1x hx0, ?_⟩
    rw [e, P.m_div h1x hx0, h, sub_self]

omit [CharZero K] in
/-- `N = ker m` is 2-saturated. -/
lemma saturated_N : ∀ x : K, x * x ∈ P.N → x ∈ P.N := by
  intro x hx
  have hx0 : x ≠ 0 := fun h ↦ hx.1 (by rw [h, mul_zero])
  refine ⟨hx0, ?_⟩
  have := hx.2
  rw [P.m_mul _ _ hx0 hx0] at this
  linarith

/-- The rigid pair `(N, N)` is preadditive. -/
theorem preadditive_N : Preadditive P.N P.N :=
  P.rigidPair_N.preadditive_of_saturated P.saturated_N

/-- **`Places.lean` is the special case `T = H = ker m` of the theorem of Arason–Elman–Jacob**:
the valuation ring `𝒪⁻ ∪ 𝒪⁺` of the rigid pair `(N, N)` is `P.valuationSubring = S ∪ U ∪ {0}`
(Blueprint Theorem 9.12 (a)). -/
theorem valuationSubring_eq_preadditive :
    Preadditive.valuationSubring P.rigidPair_N P.preadditive_N = P.valuationSubring := by
  have hOm : ∀ x : K, x ∈ Om P.N P.N ↔ x ∈ P.S ∨ x = 0 := by
    intro x
    constructor
    · rintro ⟨hxN, h1x⟩
      rcases eq_or_ne x 0 with h | hx0
      · exact Or.inr h
      · exact Or.inl ⟨hx0, fun h ↦ hxN ⟨hx0, h⟩, h1x.2⟩
    · rintro (hS | rfl)
      · refine ⟨fun h ↦ hS.2.1 h.2, ⟨fun h ↦ hS.2.1 ?_, hS.2.2⟩⟩
        rw [show x = -1 by linear_combination h, P.m_neg_one]
      · exact ⟨fun h ↦ h.1 rfl, by rw [add_zero]; exact ⟨one_ne_zero, P.m_one⟩⟩
  have hOp : ∀ x : K, x ∈ Op P.N P.N ↔ x ∈ P.U := by
    intro x
    constructor
    · rintro ⟨hxN, hx⟩
      refine ⟨hxN, fun s hs ↦ ?_⟩
      rcases (hOm _).1 (hx s ((hOm s).2 (Or.inl hs))) with h | h
      · exact h
      · exact absurd h (mul_ne_zero hxN.1 hs.1)
    · rintro ⟨hxN, hx⟩
      refine ⟨hxN, fun y hy ↦ ?_⟩
      rcases (hOm y).1 hy with hy | rfl
      · exact (hOm _).2 (Or.inl (hx y hy))
      · rw [mul_zero]
        exact (hOm 0).2 (Or.inr rfl)
  ext x
  rw [Preadditive.mem_valuationSubring, mem_valuationSubring]
  change x ∈ Om P.N P.N ∨ x ∈ Op P.N P.N ↔ _
  rw [hOm, hOp]
  tauto

end MilnorAlgDep.TamePair
