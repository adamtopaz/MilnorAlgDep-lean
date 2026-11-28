module

public import MilnorAlgDep.AlternatingPairs.Main
public import Mathlib.Topology.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The alternating pair theorem for subspaces (Theorem 3.1)

This file belongs to the port of the alternating pair theorem, **not** to the blueprint. It
proves A. Topaz, *Algebraic dependence and Milnor K-theory*, arXiv:2211.14665, **Theorem 3.1** in
its subspace form: for a subspace `D` of `𝒢_K = Hom(Kˣ, Λ)`, all pairs in `D` are alternating iff
there are a valuation `v` and a subspace `I ⊆ D` of codimension `≤ 1` with `D ⊆ D_v` and
`I ⊆ I_v` (`theorem_3_1`). Here `Λ` is any field with `2 ≠ 0` satisfying the Key Claim (a prime
field, for instance; the paper has `Λ = ℚ`, `theorem_3_1_rat`).

The paper assumes `D` closed in the weak topology. The proof below needs no topology: it applies
the map form (`exists_valuationSubring_of_isAlternating`) to `Ψ x = (f ↦ f x) : Kˣ → (D → Λ)`,
and `I` is `D ∩ {f | f x₀ = 0}` for a unit `x₀`. In particular `I` is closed whenever `D` is
(`theorem_3_1_closed`, for the weak topology `weakTopology` of pointwise convergence with `Λ`
discrete, as in the Lean 3 file `src/main_theorem.lean`).

## Main results

* `MilnorAlgDep.AlternatingPairs.exists_valuationSubring_of_forall_isAlternatingPair`
* `MilnorAlgDep.AlternatingPairs.isAlternatingPair_of_valuationSubring`: the converse for one
  pair (2211.14665, the "easy" direction, from the ultrametric inequality).
* `MilnorAlgDep.AlternatingPairs.theorem_3_1`, `theorem_3_1_rat`, `theorem_3_1_closed`
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

open Topology

variable {K Λ : Type*} [Field K] [Field Λ]

/-! ### Bilinearity of the alternating relation -/

namespace IsAlternatingPair

variable {f f' g g' : Additive Kˣ →+ Λ}

lemma symm (h : IsAlternatingPair f g) : IsAlternatingPair g f := fun x y hxy ↦ by
  linear_combination -h x y hxy

lemma refl (f : Additive Kˣ →+ Λ) : IsAlternatingPair f f := fun _ _ _ ↦ mul_comm _ _

lemma zero_left (g : Additive Kˣ →+ Λ) : IsAlternatingPair 0 g := fun _ _ _ ↦ by simp

lemma add_left (h : IsAlternatingPair f g) (h' : IsAlternatingPair f' g) :
    IsAlternatingPair (f + f') g := fun x y hxy ↦ by
  simp only [AddMonoidHom.add_apply]
  linear_combination h x y hxy + h' x y hxy

lemma smul_left (c : Λ) (h : IsAlternatingPair f g) : IsAlternatingPair (c • f) g :=
  fun x y hxy ↦ by
  simp only [AddMonoidHom.smul_apply, smul_eq_mul]
  linear_combination c * h x y hxy

lemma add_right (h : IsAlternatingPair f g) (h' : IsAlternatingPair f g') :
    IsAlternatingPair f (g + g') :=
  (h.symm.add_left h'.symm).symm

lemma smul_right (c : Λ) (h : IsAlternatingPair f g) : IsAlternatingPair f (c • g) :=
  (h.symm.smul_left c).symm

end IsAlternatingPair

/-! ### Evaluation -/

/-- Evaluation at `a ∈ Kˣ` as a linear form on `Hom(Kˣ, Λ)`. -/
def evalₗ (a : Additive Kˣ) : (Additive Kˣ →+ Λ) →ₗ[Λ] Λ where
  toFun f := f a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma evalₗ_apply (a : Additive Kˣ) (f : Additive Kˣ →+ Λ) : evalₗ a f = f a := rfl

/-- The evaluation map `Kˣ → (D → Λ)`, `x ↦ (f ↦ f x)`. -/
def evalHom (D : Submodule Λ (Additive Kˣ →+ Λ)) : Additive Kˣ →+ (D → Λ) where
  toFun x f := (f : Additive Kˣ →+ Λ) x
  map_zero' := by funext f; simp
  map_add' x y := by funext f; simp

@[simp] lemma evalHom_apply (D : Submodule Λ (Additive Kˣ →+ Λ)) (x : Additive Kˣ) (f : D) :
    evalHom D x f = (f : Additive Kˣ →+ Λ) x := rfl

/-- The evaluation map of `D` is alternating iff all pairs in `D` are alternating. -/
theorem isAlternating_evalHom_iff (D : Submodule Λ (Additive Kˣ →+ Λ)) :
    IsAlternating Λ (evalHom D) ↔ ∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g := by
  constructor
  · intro h f hf g hg x y hxy
    have hdep := h x y hxy
    rw [LinearIndependent.pair_iff] at hdep
    push Not at hdep
    obtain ⟨s, t, hst, hne⟩ := hdep
    have hf' : s * f (.ofMul x) + t * f (.ofMul y) = 0 := by
      simpa using congrFun hst ⟨f, hf⟩
    have hg' : s * g (.ofMul x) + t * g (.ofMul y) = 0 := by
      simpa using congrFun hst ⟨g, hg⟩
    by_cases hs : s = 0
    · have ht := hne hs
      have : t * (f (.ofMul x) * g (.ofMul y) - f (.ofMul y) * g (.ofMul x)) = 0 := by
        linear_combination f (.ofMul x) * hg' - g (.ofMul x) * hf'
      linear_combination (mul_eq_zero.1 this).resolve_left ht
    · have : s * (f (.ofMul x) * g (.ofMul y) - f (.ofMul y) * g (.ofMul x)) = 0 := by
        linear_combination g (.ofMul y) * hf' - f (.ofMul y) * hg'
      linear_combination (mul_eq_zero.1 this).resolve_left hs
  · intro h x y hxy hlin
    by_cases h0 : evalHom D (.ofMul x) = 0
    · exact hlin.ne_zero 0 (by simpa using h0)
    obtain ⟨⟨f₀, hf₀⟩, hfx⟩ : ∃ f : D, (f : Additive Kˣ →+ Λ) (.ofMul x) ≠ 0 := by
      by_contra! hc
      exact h0 (funext hc)
    have := (LinearIndependent.pair_iff.1 hlin (f₀ (.ofMul y)) (-f₀ (.ofMul x)) (by
      funext ⟨g, hg⟩
      simp only [Pi.add_apply, Pi.smul_apply, evalHom_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -h f₀ hf₀ g hg x y hxy)).2
    exact hfx (neg_eq_zero.1 this)

/-! ### The converse for one pair -/

/-- **The converse** (2211.14665, Theorem 3.1, (2) ⟹ (1), for one pair): if `f(-1) = g(-1) = 0`,
`f, g` kill `1 + 𝔪_R`, and on `Rˣ` both are multiples of one homomorphism `h`, then `f, g` are an
alternating pair. -/
theorem isAlternatingPair_of_valuationSubring {f g : Additive Kˣ →+ Λ} (R : ValuationSubring K)
    (hf : f (.ofMul (-1)) = 0) (hg : g (.ofMul (-1)) = 0)
    (hf1 : ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0)
    (hg1 : ∀ x ∈ R.principalUnitGroup, g (.ofMul x) = 0) (h : Additive Kˣ →+ Λ) (a b : Λ)
    (hfU : ∀ x ∈ R.unitGroup, f (.ofMul x) = a * h (.ofMul x))
    (hgU : ∀ x ∈ R.unitGroup, g (.ofMul x) = b * h (.ofMul x)) : IsAlternatingPair f g := by
  rw [← isAlternating_prod_iff]
  refine isAlternating_of_valuationSubring (by simp [hf, hg]) R (fun x hx ↦ by
    simp [hf1 x hx, hg1 x hx]) (a, b) fun x hx ↦ ?_
  refine Submodule.mem_span_singleton.2 ⟨h (.ofMul x), ?_⟩
  simp only [AddMonoidHom.prod_apply, Prod.smul_mk, smul_eq_mul, hfU x hx, hgU x hx]
  ring_nf

/-! ### Theorem 3.1 -/

/-- **Theorem 3.1, (1) ⟹ (2)**, for an arbitrary subspace `D` (2211.14665): if all pairs in `D`
are alternating, there are a valuation ring `R` and a unit `x₀ ∈ Rˣ` such that every `f ∈ D`
kills `1 + 𝔪_R`, and every `f ∈ D` with `f x₀ = 0` kills `Rˣ`. -/
theorem exists_valuationSubring_of_forall_isAlternatingPair (h2 : (2 : Λ) ≠ 0)
    (hkey : KeyClaim K Λ) {D : Submodule Λ (Additive Kˣ →+ Λ)}
    (hD : ∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g) :
    ∃ R : ValuationSubring K, ∃ x₀ ∈ R.unitGroup,
      (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
      ∀ f ∈ D, f (.ofMul x₀) = 0 → ∀ x ∈ R.unitGroup, f (.ofMul x) = 0 := by
  obtain ⟨R, h1, w, hU⟩ :=
    exists_valuationSubring_of_isAlternating h2 hkey ((isAlternating_evalHom_iff D).2 hD)
  have hP : ∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0 := fun f hf x hx ↦ by
    simpa using congrFun (h1 x hx) ⟨f, hf⟩
  by_cases hex : ∃ x₀ ∈ R.unitGroup, evalHom D (.ofMul x₀) ≠ 0
  · obtain ⟨x₀, hx₀, hne⟩ := hex
    refine ⟨R, x₀, hx₀, hP, fun f hf hfx x hx ↦ ?_⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hU x₀ hx₀)
    obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 (hU x hx)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact hne hc.symm
    have e1 := congrFun hc ⟨f, hf⟩
    have e2 := congrFun hc' ⟨f, hf⟩
    simp only [Pi.smul_apply, evalHom_apply, smul_eq_mul] at e1 e2
    rw [hfx] at e1
    have hw : w ⟨f, hf⟩ = 0 := (mul_eq_zero.1 e1).resolve_left hc0
    rw [← e2, hw, mul_zero]
  · push Not at hex
    refine ⟨R, 1, one_mem _, hP, fun f hf _ x hx ↦ ?_⟩
    simpa using congrFun (hex x hx) ⟨f, hf⟩

/-- **Theorem 3.1** of 2211.14665, for an arbitrary subspace `D ⊆ Hom(Kˣ, Λ)` and coefficients
`Λ` with `2 ≠ 0` satisfying the Key Claim: all pairs in `D` are alternating iff there are a
valuation ring `R` and a subspace `I ⊆ D` of codimension `≤ 1` (`D ≤ I ⊔ Λ ∙ h`) such that `D`
kills `1 + 𝔪_R` (`D ⊆ D_v`) and `I` kills `Rˣ` (`I ⊆ I_v`).

Here `D` need not be closed and `I` is not required to be closed. The statement printed in the
paper (closed `D`, closed `I`) is this theorem together with `theorem_3_1_closed`, which shows
that `I` can be taken closed in the weak topology when `D` is closed. -/
theorem theorem_3_1 (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    (D : Submodule Λ (Additive Kˣ →+ Λ)) :
    (∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g) ↔
      ∃ (R : ValuationSubring K) (I : Submodule Λ (Additive Kˣ →+ Λ)), I ≤ D ∧
        (∃ h : Additive Kˣ →+ Λ, D ≤ I ⊔ Λ ∙ h) ∧
        (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
        ∀ f ∈ I, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0 := by
  constructor
  · intro hD
    obtain ⟨R, x₀, -, hP, hU⟩ := exists_valuationSubring_of_forall_isAlternatingPair h2 hkey hD
    refine ⟨R, D ⊓ LinearMap.ker (evalₗ (.ofMul x₀)), inf_le_left, ?_, hP,
      fun f hf ↦ hU f hf.1 hf.2⟩
    by_cases hex : ∃ h ∈ D, h (.ofMul x₀) ≠ 0
    · obtain ⟨h, hhD, hh⟩ := hex
      refine ⟨h, fun f hf ↦ ?_⟩
      have hdec : f = (f - (f (.ofMul x₀) / h (.ofMul x₀)) • h) +
          (f (.ofMul x₀) / h (.ofMul x₀)) • h := by abel
      rw [hdec]
      refine Submodule.add_mem_sup ⟨D.sub_mem hf (D.smul_mem _ hhD), ?_⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h))
      change (f - _ • h) (.ofMul x₀) = 0
      rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hh,
        sub_self]
    · push Not at hex
      exact ⟨0, fun f hf ↦ Submodule.mem_sup_left ⟨hf, hex f hf⟩⟩
  · rintro ⟨R, I, hID, ⟨h, hDI⟩, hP, hU⟩ f hf g hg
    have hdec : ∀ φ ∈ D, ∃ c : Λ, ∀ x ∈ R.unitGroup, φ (.ofMul x) = c * h (.ofMul x) := by
      intro φ hφ
      obtain ⟨i, hi, j, hj, rfl⟩ := Submodule.mem_sup.1 (hDI hφ)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hj
      exact ⟨c, fun x hx ↦ by simp [hU i hi x hx]⟩
    obtain ⟨a, ha⟩ := hdec f hf
    obtain ⟨b, hb⟩ := hdec g hg
    exact isAlternatingPair_of_valuationSubring R (map_neg_one_eq_zero h2 f)
      (map_neg_one_eq_zero h2 g) (hP f hf) (hP g hg) h a b ha hb

/-- **Theorem 3.1** of 2211.14665 for `Λ = ℚ`, for an arbitrary subspace `D` of
`𝒢_K = Hom(Kˣ, ℚ)`. -/
theorem theorem_3_1_rat (D : Submodule ℚ (Additive Kˣ →+ ℚ)) :
    (∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g) ↔
      ∃ (R : ValuationSubring K) (I : Submodule ℚ (Additive Kˣ →+ ℚ)), I ≤ D ∧
        (∃ h : Additive Kˣ →+ ℚ, D ≤ I ⊔ ℚ ∙ h) ∧
        (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
        ∀ f ∈ I, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0 :=
  theorem_3_1 (by norm_num) keyClaim_of_isPrimeField D

/-! ### The weak topology -/

/-- The weak topology on `𝒢_K = Hom(Kˣ, Λ)`: pointwise convergence, `Λ` discrete (2211.14665
§2.2; Lean 3 `module.dual.weak_topology`). Not an instance. -/
abbrev weakTopology (K Λ : Type*) [Field K] [Field Λ] : TopologicalSpace (Additive Kˣ →+ Λ) :=
  TopologicalSpace.induced (fun f a ↦ f a)
    (@Pi.topologicalSpace (Additive Kˣ) (fun _ ↦ Λ) fun _ ↦ ⊥)

/-- `{f | f a = 0}` is closed in the weak topology. -/
theorem isClosed_setOf_apply_eq_zero (a : Additive Kˣ) :
    IsClosed[weakTopology K Λ] {f : Additive Kˣ →+ Λ | f a = 0} := by
  let _ : TopologicalSpace Λ := ⊥
  have _ : DiscreteTopology Λ := ⟨rfl⟩
  rw [weakTopology, isClosed_induced_iff]
  refine ⟨(fun φ : Additive Kˣ → Λ ↦ φ a) ⁻¹' {0}, ?_, rfl⟩
  exact (isClosed_discrete _).preimage (continuous_apply a)

/-- **Theorem 3.1, (1) ⟹ (2), closed version** (2211.14665): if `D` is closed in the weak
topology and all pairs in `D` are alternating, the subspace `I` can be taken closed. -/
theorem theorem_3_1_closed (h2 : (2 : Λ) ≠ 0) (hkey : KeyClaim K Λ)
    {D : Submodule Λ (Additive Kˣ →+ Λ)} (hDc : IsClosed[weakTopology K Λ] (D : Set _))
    (hD : ∀ f ∈ D, ∀ g ∈ D, IsAlternatingPair f g) :
    ∃ (R : ValuationSubring K) (I : Submodule Λ (Additive Kˣ →+ Λ)),
      IsClosed[weakTopology K Λ] (I : Set _) ∧ I ≤ D ∧
        (∃ h : Additive Kˣ →+ Λ, D ≤ I ⊔ Λ ∙ h) ∧
        (∀ f ∈ D, ∀ x ∈ R.principalUnitGroup, f (.ofMul x) = 0) ∧
        ∀ f ∈ I, ∀ x ∈ R.unitGroup, f (.ofMul x) = 0 := by
  obtain ⟨R, x₀, -, hP, hU⟩ := exists_valuationSubring_of_forall_isAlternatingPair h2 hkey hD
  refine ⟨R, D ⊓ LinearMap.ker (evalₗ (.ofMul x₀)), ?_, inf_le_left, ?_, hP,
    fun f hf ↦ hU f hf.1 hf.2⟩
  · let _ := weakTopology K Λ
    exact hDc.inter (isClosed_setOf_apply_eq_zero (.ofMul x₀))
  · by_cases hex : ∃ h ∈ D, h (.ofMul x₀) ≠ 0
    · obtain ⟨h, hhD, hh⟩ := hex
      refine ⟨h, fun f hf ↦ ?_⟩
      have hdec : f = (f - (f (.ofMul x₀) / h (.ofMul x₀)) • h) +
          (f (.ofMul x₀) / h (.ofMul x₀)) • h := by abel
      rw [hdec]
      refine Submodule.add_mem_sup ⟨D.sub_mem hf (D.smul_mem _ hhD), ?_⟩
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self h))
      change (f - _ • h) (.ofMul x₀) = 0
      rw [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hh,
        sub_self]
    · push Not at hex
      exact ⟨0, fun f hf ↦ Submodule.mem_sup_left ⟨hf, hex f hf⟩⟩

end MilnorAlgDep.AlternatingPairs
