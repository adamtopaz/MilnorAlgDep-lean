module

public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import MilnorAlgDep.Heights.FunctionField.Counts

/-!
# Lifting projective collineations

Stage II, Lemmas 11–12 of `notes/heights-function-fields.md`. The lift uses
projective incidence and multiplication on classes of field units.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The field-valued map induces the given action on all nonzero projective classes.
Stage II, Lemma 12 of `notes/heights-function-fields.md`. -/
def Represents (u : PG k K ≃* PG l L) (f : K → L) : Prop :=
  ∀ x : Kˣ, ∃ y : Lˣ, (y : L) = f (x : K) ∧ u (x : PG k K) = (y : PG l L)

attribute [local instance] RingHomInvPair.of_ringEquiv
  RingHomInvPair.of_ringEquiv_symm

namespace ProjectiveLift

section Affine

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module l W]

private theorem exists_independent_right (hd : ∃ a b : V, LinearIndependent k ![a, b])
    {x : V} (hx : x ≠ 0) : ∃ w : V, LinearIndependent k ![x, w] := by
  obtain ⟨a, b, hab⟩ := hd
  by_contra! h
  obtain ⟨r, hr⟩ := not_forall.mp (mt (LinearIndependent.pair_iff' hx).mpr (h a))
  obtain ⟨s, hs⟩ := not_forall.mp (mt (LinearIndependent.pair_iff' hx).mpr (h b))
  have ha : a ≠ 0 := by simpa using hab.ne_zero (0 : Fin 2)
  push Not at hr hs
  have hr₀ : r ≠ 0 := fun h0 ↦ ha (by simpa [h0] using hr.symm)
  exact (LinearIndependent.pair_iff' ha).mp hab (s / r) (by
    rw [← hr, smul_smul, div_mul_cancel₀ _ hr₀, hs])

private theorem independent_smul_left {x y : V} {t : k} (ht : t ≠ 0)
    (h : LinearIndependent k ![x, y]) : LinearIndependent k ![t • x, y] := by
  apply (LinearIndependent.pair_iff' (smul_ne_zero ht (by simpa using h.ne_zero (0 : Fin 2)))).mpr
  intro r
  rw [smul_smul]
  exact (LinearIndependent.pair_iff' (by simpa using h.ne_zero (0 : Fin 2))).mp h _

variable (f : V ≃ W) (h0 : f 0 = 0)
variable (hp : ∀ a v : V, f '' (Set.range fun t : k ↦ a + t • v) =
  Set.range fun t : l ↦ f a + t • f v)

include hp in
private theorem affine_map_line {a v x : V} :
    (∃ t : k, a + t • v = x) ↔ ∃ t : l, f a + t • f v = f x := by
  change x ∈ Set.range _ ↔ f x ∈ Set.range _
  rw [← hp]
  exact ⟨Set.mem_image_of_mem f, fun ⟨y, hy, heq⟩ ↦ (f.injective heq) ▸ hy⟩

include h0 hp

private theorem affine_map_independent {x y : V} (h : LinearIndependent k ![x, y]) :
    LinearIndependent l ![f x, f y] := by
  have hx : x ≠ 0 := by simpa using h.ne_zero (0 : Fin 2)
  refine (LinearIndependent.pair_iff' ((f.injective.ne hx).trans_eq h0)).mpr ?_
  intro t ht
  obtain ⟨s, hs⟩ := (affine_map_line f hp (a := 0) (v := x) (x := y)).mpr
    ⟨t, by simpa [h0] using ht⟩
  exact (LinearIndependent.pair_iff' hx).mp h s (by simpa using hs)

private theorem affine_map_add_independent {x y : V} (h : LinearIndependent k ![x, y]) :
    f (x + y) = f x + f y := by
  obtain ⟨s, hs⟩ := (affine_map_line f hp (a := x) (v := y) (x := x + y)).mp
    ⟨1, by simp⟩
  obtain ⟨t, ht⟩ := (affine_map_line f hp (a := y) (v := x) (x := x + y)).mp
    ⟨1, by simp [add_comm]⟩
  have heq : (1 : l) • f x + s • f y = t • f x + (1 : l) • f y := by
    simpa [one_smul, add_comm] using hs.trans ht.symm
  have hs1 := ((affine_map_independent f h0 hp h).eq_of_pair heq).2
  simpa [hs1] using hs.symm

private theorem affine_map_add (hd : ∃ a b : V, LinearIndependent k ![a, b]) (x y : V) :
    f (x + y) = f x + f y := by
  by_cases hx : x = 0
  · simp [hx, h0]
  by_cases hy : y = 0
  · simp [hy, h0]
  by_cases hxy : LinearIndependent k ![x, y]
  · exact affine_map_add_independent f h0 hp hxy
  obtain ⟨w, hw⟩ := exists_independent_right hd hx
  obtain ⟨r, hr⟩ := not_forall.mp (mt (LinearIndependent.pair_iff' hx).mpr hxy)
  push Not at hr
  have hr₀ : r ≠ 0 := fun h ↦ hy (by simpa [h] using hr.symm)
  have hyw : LinearIndependent k ![y, w] := hr ▸ independent_smul_left hr₀ hw
  have hxyw : LinearIndependent k ![x, y + w] := by
    rw [← hr, LinearIndependent.pair_add_smul_right_iff]
    exact hw
  have hsum_eq : x + y = (1 + r) • x := by rw [add_smul, one_smul, hr]
  have hsum : f (x + y + w) = f (x + y) + f w := by
    by_cases h : 1 + r = 0
    · simp [hsum_eq, h, h0]
    · exact affine_map_add_independent f h0 hp
        (by simpa only [hsum_eq] using independent_smul_left h hw)
  apply add_right_cancel (b := f w)
  rw [← hsum, add_assoc, affine_map_add_independent f h0 hp hxyw,
    affine_map_add_independent f h0 hp hyw, add_assoc]

private theorem affine_exists_scalar {x : V} (t : k) : ∃ s : l, s • f x = f (t • x) := by
  obtain ⟨s, hs⟩ := (affine_map_line f hp (a := 0) (v := x) (x := t • x)).mp
    ⟨t, by simp⟩
  exact ⟨s, by simpa [h0] using hs⟩

private theorem affine_compare_scalars (hd : ∃ a b : V, LinearIndependent k ![a, b])
    {x y : V} (hxy : LinearIndependent k ![x, y]) (t : k) {r s : l}
    (hr : r • f x = f (t • x)) (hs : s • f y = f (t • y)) : r = s := by
  obtain ⟨c, hc⟩ := affine_exists_scalar f h0 hp (x := x + y) t
  have heq : r • f x + s • f y = c • f x + c • f y := by
    rw [hr, hs, ← affine_map_add f h0 hp hd, ← smul_add, ← hc,
      affine_map_add f h0 hp hd, smul_add]
  obtain ⟨hrc, hsc⟩ := (affine_map_independent f h0 hp hxy).eq_of_pair heq
  exact hrc.trans hsc.symm

end Affine

end ProjectiveLift

open ProjectiveLift

/-- A bijection fixing zero and carrying affine lines with their directions is semilinear.
Stage II, Lemma 12 of `notes/heights-function-fields.md` (FF6). -/
theorem affine_chart_lift {V W : Type*} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module l W] (hd : ∃ a b : V, LinearIndependent k ![a, b])
    (f : V ≃ W) (h0 : f 0 = 0)
    (hp : ∀ a v : V, f '' (Set.range fun t : k ↦ a + t • v) =
      Set.range fun t : l ↦ f a + t • f v) :
    ∃ (θ : k ≃+* l) (S : V ≃ₛₗ[(θ : k →+* l)] W), ∀ x, S x = f x := by
  classical
  obtain ⟨a, b, hab⟩ := hd
  have hd : ∃ a b : V, LinearIndependent k ![a, b] := ⟨a, b, hab⟩
  have ha : a ≠ 0 := by simpa using hab.ne_zero (0 : Fin 2)
  have hfa : f a ≠ 0 := (f.injective.ne ha).trans_eq h0
  choose θ hθ using fun t : k ↦ affine_exists_scalar f h0 hp (x := a) t
  have hadd := affine_map_add f h0 hp hd
  have hsmul (t : k) (x : V) : f (t • x) = θ t • f x := by
    by_cases hx : x = 0
    · simp [hx, h0]
    obtain ⟨r, hr⟩ := affine_exists_scalar f h0 hp (x := x) t
    suffices θ t = r by rw [this, hr]
    by_cases hax : LinearIndependent k ![a, x]
    · exact affine_compare_scalars f h0 hp hd hax t (hθ t) hr
    obtain ⟨c, hc⟩ := not_forall.mp (mt (LinearIndependent.pair_iff' ha).mpr hax)
    push Not at hc
    have hcb : LinearIndependent k ![x, b] :=
      hc ▸ independent_smul_left (fun h ↦ hx (by simpa [h] using hc.symm)) hab
    obtain ⟨s, hs⟩ := affine_exists_scalar f h0 hp (x := b) t
    exact (affine_compare_scalars f h0 hp hd hab t (hθ t) hs).trans
      (affine_compare_scalars f h0 hp hd hcb t hr hs).symm
  have scalar_injective {r s : l} (h : r • f a = s • f a) : r = s :=
    smul_left_injective l hfa h
  have hbij : Function.Bijective θ := by
    refine ⟨fun r s h ↦ smul_left_injective k ha (f.injective ?_), fun r ↦ ?_⟩
    · rw [hsmul r a, hsmul s a, h]
    · obtain ⟨s, hs⟩ := (affine_map_line f hp (a := 0) (v := a) (x := f.symm (r • f a))).mpr
        ⟨r, by simp [h0]⟩
      refine ⟨s, scalar_injective ?_⟩
      have hs' : s • a = f.symm (r • f a) := by simpa using hs
      rw [hθ, hs', Equiv.apply_symm_apply]
  let θh : k →+* l :=
    { toFun := θ
      map_zero' := scalar_injective (by rw [hθ, zero_smul, zero_smul, h0])
      map_one' := scalar_injective (by rw [hθ, one_smul, one_smul])
      map_add' := fun r s ↦ scalar_injective (by
        rw [hθ, add_smul, hadd, add_smul, hθ, hθ])
      map_mul' := fun r s ↦ scalar_injective (by
        rw [hθ, mul_smul, mul_smul, hsmul r (s • a), hθ]) }
  let θe := RingEquiv.ofBijective θh hbij
  exact ⟨θe, { __ := f, map_add' := hadd, map_smul' := hsmul }, fun _ ↦ rfl⟩

/-- A multiplicative collineation has a semilinear lift over a constant-field isomorphism,
fixing one.
Stage II, Lemma 12 of `notes/heights-function-fields.md` (FF6). -/
theorem semilinear_lift (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃ (θ : k ≃+* l) (S : K ≃ₛₗ[(θ : k →+* l)] L), S 1 = 1 ∧ Represents u S := by sorry

/-- A multiplicative collineation is induced by a unique field isomorphism.
Stage II, Lemma 12 of `notes/heights-function-fields.md` (FF6). -/
theorem field_of_lines (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃! σ : K ≃+* L, Represents u σ := by sorry

end MilnorAlgDep.Heights.FunctionField
