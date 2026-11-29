module

public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import MilnorAlgDep.Heights.FunctionField.Counts

/-!
# Lifting projective collineations

Stage II, Lemmas 11–12 of `notes/heights-function-fields.md`. The lift uses
projective incidence and multiplication on classes of field units.
-/

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

@[expose] public section

/-- The field-valued map sends each source unit to a representative of the prescribed target
unit class.
Stage II, Lemma 12 of `notes/heights-function-fields.md`. -/
def Represents (u : PG k K ≃* PG l L) (f : K → L) : Prop :=
  ∀ x : Kˣ, ∃ y : Lˣ, (y : L) = f (x : K) ∧ u (x : PG k K) = (y : PG l L)

end

attribute [local instance] RingHomInvPair.of_ringEquiv
  RingHomInvPair.of_ringEquiv_symm

namespace ProjectiveLift

section Affine

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module l W]

/-- Any nonzero vector extends to an independent pair in dimension at least two. -/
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

/-- Rescaling the first vector by a nonzero scalar preserves independence. -/
private theorem independent_smul_left {x y : V} {t : k} (ht : t ≠ 0)
    (h : LinearIndependent k ![x, y]) : LinearIndependent k ![t • x, y] := by
  simpa only [one_smul] using
    (LinearIndependent.pair_smul_smul_iff (x := x) (y := y)
      (isUnit_iff_ne_zero.mpr ht) (isUnit_one (M := k))).mpr h

variable (f : V ≃ W) (h0 : f 0 = 0)
variable (hp : ∀ a v : V, f '' (Set.range fun t : k ↦ a + t • v) =
  Set.range fun t : l ↦ f a + t • f v)

include hp in
/-- A bijection sending each line through `a` in direction `v` onto the line through `f a`
in direction `f v` identifies membership in these lines. -/
private theorem affine_map_line {a v x : V} :
    (∃ t : k, a + t • v = x) ↔ ∃ t : l, f a + t • f v = f x := by
  change x ∈ Set.range _ ↔ f x ∈ Set.range _
  rw [← hp]
  exact ⟨Set.mem_image_of_mem f, fun ⟨y, hy, heq⟩ ↦ (f.injective heq) ▸ hy⟩

include h0 hp

/-- A bijection fixing zero and sending each line onto the line with the prescribed image
base point and direction sends independent pairs to independent pairs. -/
private theorem affine_map_independent {x y : V} (h : LinearIndependent k ![x, y]) :
    LinearIndependent l ![f x, f y] := by
  have hx : x ≠ 0 := by simpa using h.ne_zero (0 : Fin 2)
  refine (LinearIndependent.pair_iff' ((f.injective.ne hx).trans_eq h0)).mpr ?_
  intro t ht
  obtain ⟨s, hs⟩ := (affine_map_line f hp (a := 0) (v := x) (x := y)).mpr
    ⟨t, by simpa [h0] using ht⟩
  exact (LinearIndependent.pair_iff' hx).mp h s (by simpa using hs)

/-- For a bijection fixing zero and transporting lines with their prescribed image base points
and directions, the parallelogram construction gives additivity on independent pairs. -/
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

/-- With two independent source vectors, comparing with an independent direction proves
additivity of a bijection fixing zero and transporting lines with their prescribed image
base points and directions. -/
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
  -- The sum can vanish even when both vectors are nonzero, including when x = y in char. two.
  have hsum : f (x + y + w) = f (x + y) + f w := by
    by_cases h : 1 + r = 0
    · simp [hsum_eq, h, h0]
    · exact affine_map_add_independent f h0 hp
        (by simpa only [hsum_eq] using independent_smul_left h hw)
  apply add_right_cancel (b := f w)
  rw [← hsum, add_assoc, affine_map_add_independent f h0 hp hxyw,
    affine_map_add_independent f h0 hp hyw, add_assoc]

/-- A bijection fixing zero and transporting lines with their prescribed image base points and
directions sends any scalar multiple of a vector to a scalar multiple of its image. -/
private theorem affine_exists_scalar {x : V} (t : k) : ∃ s : l, s • f x = f (t • x) := by
  obtain ⟨s, hs⟩ := (affine_map_line f hp (a := 0) (v := x) (x := t • x)).mp
    ⟨t, by simp⟩
  exact ⟨s, by simpa [h0] using hs⟩

/-- A bijection fixing zero and transporting lines with their prescribed image base points
and directions sends a common scalar multiple of two independent vectors to the same
target scalar multiple of their images. -/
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

@[expose] public section

/-- If the source contains two linearly independent vectors, a bijection fixing zero and
carrying every affine line onto the line through the image base point with the image direction
is semilinear.
Stage II, Lemma 12 of `notes/heights-function-fields.md`. -/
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

end

namespace ProjectiveLift

section Incidence

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module l W]

/-- The third projective point lies in the span of the first two, allowing coincidence. -/
private def Collinear (a b z : Projectivization k V) : Prop :=
  z.submodule ≤ a.submodule ⊔ b.submodule

/-- Projective incidence is span membership on nonzero representatives. -/
private theorem collinear_mk {a b z : V} (ha : a ≠ 0) (hb : b ≠ 0) (hz : z ≠ 0) :
    Collinear (Projectivization.mk k a ha) (Projectivization.mk k b hb)
      (Projectivization.mk k z hz) ↔ z ∈ Submodule.span k ({a, b} : Set V) := by
  simp only [Collinear, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem,
    Submodule.span_insert]

/-- A projective bijection preserving incidence in both directions pulls projective subspaces
back to subspaces. -/
private def preimageSubspace (α : Projectivization k V ≃ Projectivization l W)
    (h : ∀ a b z, Collinear a b z ↔ Collinear (α a) (α b) (α z))
    (P : Projectivization.Subspace l W) : Projectivization.Subspace k V where
  carrier := α ⁻¹' P
  mem_add' x y hx hy hxy hpx hpy := by
    have hj := (collinear_mk (k := k) hx hy hxy).mpr
      (Submodule.mem_span_pair.mpr ⟨1, 1, by simp⟩)
    have hjoin := (h _ _ _).mp hj
    have hp (p : Projectivization l W) : p ∈ P ↔ p.submodule ≤ P.submodule := by
      simpa only [Submodule.projectivization, OrderIso.symm_apply_apply] using
        Submodule.mem_projectivization_iff_submodule_le P.submodule p
    exact (hp _).mpr (hjoin.trans (sup_le ((hp _).mp hpx) ((hp _).mp hpy)))

/-- A projective bijection preserving incidence in both directions induces an order isomorphism
of projective subspaces. -/
private def subspaceEquiv (α : Projectivization k V ≃ Projectivization l W)
    (h : ∀ a b z, Collinear a b z ↔ Collinear (α a) (α b) (α z)) :
    Projectivization.Subspace k V ≃o Projectivization.Subspace l W where
  toFun := preimageSubspace α.symm (fun a b z ↦ by
    simpa using (h (α.symm a) (α.symm b) (α.symm z)).symm)
  invFun := preimageSubspace α h
  left_inv P := by
    ext p
    change α.symm (α p) ∈ P ↔ p ∈ P
    rw [Equiv.symm_apply_apply]
  right_inv P := by
    ext p
    change α (α.symm p) ∈ P ↔ p ∈ P
    rw [Equiv.apply_symm_apply]
  map_rel_iff' := by
    intro P Q
    change (∀ p, α.symm p ∈ P → α.symm p ∈ Q) ↔ P ≤ Q
    exact ⟨fun h p hp ↦ by simpa using h (α p) (by simpa using hp), fun h _ hp ↦ h hp⟩

/-- A linear functional and an origin of value one determine an affine chart. -/
private structure Chart (k V : Type*) [Field k] [AddCommGroup V] [Module k V] where
  coord : V →ₗ[k] k
  origin : V
  normalized : coord origin = 1

namespace Chart

variable (A : Chart k V) (B : Chart l W)

/-- Adding a vector in the hyperplane to the origin preserves the normalized coordinate. -/
private theorem coord_add (v : A.coord.ker) : A.coord (A.origin + (v : V)) = 1 := by
  rw [map_add, A.normalized, LinearMap.mem_ker.mp v.property, add_zero]

/-- A normalized chart representative is nonzero. -/
private theorem origin_add_ne_zero (v : A.coord.ker) : A.origin + (v : V) ≠ 0 := by
  intro h
  simpa [h] using A.coord_add v

/-- A hyperplane vector gives a chart point by adding the origin. -/
private def point (v : A.coord.ker) :
    {p : Projectivization k V // p ∉ A.coord.ker.projectivization} :=
  ⟨Projectivization.mk k (A.origin + (v : V)) (A.origin_add_ne_zero v), by
    simp [LinearMap.mem_ker, A.coord_add]⟩

/-- The complement of the projective hyperplane has unique affine coordinates. -/
private def affineEquiv :
    A.coord.ker ≃ {p : Projectivization k V // p ∉ A.coord.ker.projectivization} := by
  refine Equiv.ofBijective A.point ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' k _ _ _ _).mp (congrArg Subtype.val h)
    have h1 := congrArg A.coord ha
    rw [map_smul, A.coord_add, A.coord_add, smul_eq_mul, mul_one] at h1
    exact Subtype.ext (add_left_cancel (a := A.origin) (by simpa [h1] using ha.symm))
  · rintro ⟨p, hp⟩
    induction p using Projectivization.ind with
    | h v hv =>
      have hcv : A.coord v ≠ 0 := by simpa [LinearMap.mem_ker] using hp
      let w := (A.coord v)⁻¹ • v
      have hw : A.coord w = 1 := by simp [w, hcv]
      let x : A.coord.ker := ⟨w - A.origin, by rw [LinearMap.mem_ker, map_sub, hw,
        A.normalized, sub_self]⟩
      refine ⟨x, Subtype.ext ((Projectivization.mk_eq_mk_iff' k
        (A.origin + (x : V)) v (A.origin_add_ne_zero x) hv).mpr ⟨(A.coord v)⁻¹, ?_⟩)⟩
      change w = A.origin + (w - A.origin)
      abel

/-- A normalized origin and a hyperplane vector give linear coordinates on the space. -/
private def coordinates : (k × A.coord.ker) ≃ₗ[k] V := by
  refine LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton k V A.origin).coprod A.coord.ker.subtype) ⟨?_, ?_⟩
  · rintro ⟨a, v⟩ ⟨b, w⟩ (h : a • A.origin + (v : V) = b • A.origin + (w : V))
    have hab := congrArg A.coord h
    simp only [map_add, map_smul, A.normalized, LinearMap.mem_ker.mp v.property,
      LinearMap.mem_ker.mp w.property, add_zero, smul_eq_mul, mul_one] at hab
    subst b
    exact congrArg (Prod.mk a) (Subtype.ext (add_left_cancel h))
  · intro v
    refine ⟨(A.coord v, ⟨v - A.coord v • A.origin, ?_⟩), ?_⟩
    · simp [LinearMap.mem_ker, A.normalized]
    · change A.coord v • A.origin + (v - A.coord v • A.origin) = v
      abel

/-- The linear coordinates express a vector as an origin multiple plus a kernel vector. -/
private theorem coordinates_apply (t : k) (v : A.coord.ker) :
    A.coordinates (t, v) = t • A.origin + (v : V) := rfl

/-- Incidence with a point at infinity describes an affine line of that direction. -/
private theorem collinear_direction (a x : A.coord.ker) {v : V} (hv : v ≠ 0)
    (hvker : v ∈ A.coord.ker) :
    Collinear (A.point a).val (Projectivization.mk k v hv) (A.point x).val ↔
      ∃ t : k, (a : V) + t • v = x := by
  rw [show (A.point a).val = Projectivization.mk k _ (A.origin_add_ne_zero a) from rfl,
    show (A.point x).val = Projectivization.mk k _ (A.origin_add_ne_zero x) from rfl,
    collinear_mk, Submodule.mem_span_pair]
  constructor
  · rintro ⟨r, t, heq⟩
    have hr := congrArg A.coord heq
    rw [map_add, map_smul, map_smul, A.coord_add, A.coord_add, LinearMap.mem_ker.mp hvker,
      smul_zero, add_zero, smul_eq_mul, mul_one] at hr
    exact ⟨t, add_left_cancel (a := A.origin) (by simpa [hr, add_assoc] using heq)⟩
  · rintro ⟨t, ht⟩
    exact ⟨1, t, by rw [one_smul, add_assoc, ht]⟩

variable (α : Projectivization k V ≃ Projectivization l W)
variable (hα : ∀ a b z, Collinear a b z ↔ Collinear (α a) (α b) (α z))
variable (hchart : ∀ p,
  p ∈ A.coord.ker.projectivization ↔ α p ∈ B.coord.ker.projectivization)

/-- A projective bijection identifying the two hyperplanes gives a bijection of the affine
charts. -/
private def mapAffine : A.coord.ker ≃ B.coord.ker :=
  A.affineEquiv.trans ((α.subtypeEquiv fun p ↦ (hchart p).not).trans B.affineEquiv.symm)

/-- The affine and projective maps agree on chart points. -/
private theorem mapAffine_point (x : A.coord.ker) :
    α (A.point x).val = (B.point (A.mapAffine B α hchart x)).val := by
  change _ = ((B.affineEquiv) (A.mapAffine B α hchart x)).val
  simp only [mapAffine, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

include hα in
/-- For a projective bijection preserving incidence in both directions and matching the chart
hyperplanes and origins, a nonzero chart vector gives a direction at infinity that maps to
the direction of its affine image. -/
private theorem mapAffine_direction {v : A.coord.ker} (hv : v ≠ 0)
    (h0 : A.mapAffine B α hchart 0 = 0) :
    α (Projectivization.mk k (v : V) (by simpa using hv)) =
      Projectivization.mk l (A.mapAffine B α hchart v : W)
        (by simpa [← h0] using (A.mapAffine B α hchart).injective.ne hv) := by
  let f := A.mapAffine B α hchart
  have hv' : (v : V) ≠ 0 := by simpa using hv
  have hfv : (f v : W) ≠ 0 := by simpa [f, ← h0] using f.injective.ne hv
  let p := α (Projectivization.mk k (v : V) hv')
  have hp : p.rep ∈ B.coord.ker := by
    rw [← Submodule.mk_mem_projectivization_iff _ p.rep_ne_zero, Projectivization.mk_rep]
    exact (hchart _).mp ((Submodule.mk_mem_projectivization_iff _ hv').mpr v.property)
  -- The image direction lies in the target hyperplane and joins the two chart points.
  have hline := (hα _ _ _).mp ((A.collinear_direction 0 v hv' v.property).mpr ⟨1, by simp⟩)
  rw [A.mapAffine_point B α hchart 0, A.mapAffine_point B α hchart v, h0] at hline
  change Collinear (B.point 0).val p (B.point (f v)).val at hline
  rw [← p.mk_rep, B.collinear_direction 0 (f v) _ hp] at hline
  obtain ⟨r, hr⟩ := hline
  exact p.mk_rep.symm.trans ((Projectivization.mk_eq_mk_iff' l _ _ hfv p.rep_ne_zero).mpr
    ⟨r, by simpa using hr⟩).symm

include hα in
/-- A projective bijection preserving incidence in both directions and matching the chart
hyperplanes and origins induces a chart bijection that transports each whole affine line
with its direction. -/
private theorem mapAffine_line (h0 : A.mapAffine B α hchart 0 = 0) (a v : A.coord.ker) :
    A.mapAffine B α hchart '' (Set.range fun t : k ↦ a + t • v) =
      Set.range fun t : l ↦ A.mapAffine B α hchart a + t • A.mapAffine B α hchart v := by
  let f := A.mapAffine B α hchart
  by_cases hv : v = 0
  · subst v
    simp [h0]
  have hv' : (v : V) ≠ 0 := by simpa using hv
  have hfv : (f v : W) ≠ 0 := by simpa [f, ← h0] using f.injective.ne hv
  have hline (x : A.coord.ker) : (∃ t : k, a + t • v = x) ↔
      ∃ t : l, f a + t • f v = f x := by
    have hh := hα (A.point a).val (Projectivization.mk k (v : V) hv') (A.point x).val
    rw [A.mapAffine_point B α hchart a, A.mapAffine_point B α hchart x,
      A.mapAffine_direction B α hα hchart hv h0, A.collinear_direction a x hv' v.property,
      B.collinear_direction (f a) (f x) hfv (f v).property] at hh
    simpa only [← Submodule.coe_add, ← Submodule.coe_smul, Subtype.coe_inj] using hh
  ext y
  obtain ⟨x, rfl⟩ := f.surjective y
  exact ⟨fun ⟨z, hz, heq⟩ ↦ (hline x).mp (f.injective heq ▸ hz),
    fun hy ↦ ⟨x, (hline x).mpr hy, rfl⟩⟩

/-- A nonzero origin and a complement to its span determine a normalized chart. -/
private def ofComplement {e : V} (he : e ≠ 0) {U : Submodule k V}
    (hc : IsCompl (Submodule.span k {e}) U) : Chart k V where
  coord := (LinearEquiv.toSpanNonzeroSingleton k V e he).symm.toLinearMap.comp
    ((Submodule.span k {e}).projectionOnto U hc)
  origin := e
  normalized := by
    rw [LinearMap.comp_apply, Submodule.projectionOnto_apply_of_mem_left hc
      (Submodule.mem_span_singleton_self e)]
    change (LinearEquiv.toSpanNonzeroSingleton k V e he).symm _ = 1
    apply (LinearEquiv.toSpanNonzeroSingleton k V e he).symm_apply_eq.mpr
    exact Subtype.ext (one_smul k e).symm

/-- The chart constructed from a complement has that complement as its hyperplane. -/
private theorem ker_ofComplement {e : V} (he : e ≠ 0) {U : Submodule k V}
    (hc : IsCompl (Submodule.span k {e}) U) : (ofComplement he hc).coord.ker = U := by
  ext x
  change (LinearEquiv.toSpanNonzeroSingleton k V e he).symm
    ((Submodule.span k {e}).projectionOnto U hc x) = 0 ↔ x ∈ U
  rw [LinearEquiv.map_eq_zero_iff, Submodule.projectionOnto_apply_eq_zero_iff]

/-- Matching the two projective origins makes the affine map fix zero. -/
private theorem mapAffine_zero (horigin : α (A.point 0).val = (B.point 0).val) :
    A.mapAffine B α hchart 0 = 0 := by
  apply B.affineEquiv.injective
  exact Subtype.ext ((A.mapAffine_point B α hchart 0).symm.trans horigin)

/-- A vector outside the hyperplane is a scalar multiple of its chart representative. -/
private theorem origin_smul_normalize (a : k) (ha : a ≠ 0) (v : A.coord.ker) :
    A.coordinates (a, v) = a • (A.origin + (↑(a⁻¹ • v) : V)) := by
  rw [coordinates_apply, smul_add, Submodule.coe_smul, smul_inv_smul₀ ha]

include hα hchart in
/-- With two independent source chart directions, a projective bijection preserving incidence
in both directions and matching the chart hyperplanes and origins lifts to a semilinear
equivalence sending one origin to the other. -/
private theorem homogenize (hd : ∃ a b : A.coord.ker, LinearIndependent k ![a, b])
    (horigin : α (A.point 0).val = (B.point 0).val) :
    ∃ (θ : k ≃+* l) (T : V ≃ₛₗ[(θ : k →+* l)] W),
      T A.origin = B.origin ∧ ∀ (x : V) (hx : x ≠ 0),
        α (Projectivization.mk k x hx) =
          Projectivization.mk l (T x) (by simpa using T.injective.ne hx) := by
  let f := A.mapAffine B α hchart
  have h0 : f 0 = 0 := A.mapAffine_zero B α hchart horigin
  obtain ⟨θ, S, hS⟩ := affine_chart_lift hd f h0 (A.mapAffine_line B α hα hchart h0)
  let M : (k × A.coord.ker) ≃ₛₗ[(θ : k →+* l)] (l × B.coord.ker) :=
    { __ := θ.toEquiv.prodCongr S.toEquiv
      map_add' := fun x y ↦ Prod.ext (θ.map_add x.1 y.1) (S.map_add x.2 y.2)
      map_smul' := fun c x ↦ Prod.ext (θ.map_mul c x.1) (S.map_smulₛₗ c x.2) }
  let N : (k × A.coord.ker) ≃ₛₗ[(θ : k →+* l)] W := M.trans B.coordinates
  let T : V ≃ₛₗ[(θ : k →+* l)] W := A.coordinates.symm.trans N
  have hT (a : k) (v : A.coord.ker) :
      T (A.coordinates (a, v)) = B.coordinates (θ a, f v) := by
    change N (A.coordinates.symm (A.coordinates (a, v))) = _
    rw [LinearEquiv.symm_apply_apply]
    change B.coordinates (θ a, S v) = _
    rw [hS]
  have hTaffine (v : A.coord.ker) :
      T (A.origin + (v : V)) = B.origin + (f v : W) := by
    simpa only [coordinates_apply, map_one, one_smul] using hT 1 v
  refine ⟨θ, T, by simpa only [Submodule.coe_zero, add_zero, h0] using hTaffine 0, ?_⟩
  intro x hx
  obtain ⟨⟨a, v⟩, rfl⟩ := A.coordinates.surjective x
  by_cases ha : a = 0
  · subst a
    have hq : A.coordinates (0, v) = (v : V) := by simp [coordinates_apply]
    have hv : v ≠ 0 := by simpa [hq] using hx
    have hq' : T (A.coordinates (0, v)) = (f v : W) := by
      rw [hT, coordinates_apply, θ.map_zero, zero_smul, zero_add]
    have hsource := congrArg α (show Projectivization.mk k _ hx =
      Projectivization.mk k (v : V) (by simpa using hv) from by
        exact (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨1, by simp [hq]⟩)
    rw [hsource, A.mapAffine_direction B α hα hchart hv h0]
    exact (Projectivization.mk_eq_mk_iff' l _ _ _ _).mpr ⟨1, (one_smul l _).trans hq'⟩
  · let w := a⁻¹ • v
    have hsource : Projectivization.mk k _ hx = (A.point w).val :=
      (Projectivization.mk_eq_mk_iff' k _ _ _ _).mpr ⟨a, (A.origin_smul_normalize a ha v).symm⟩
    rw [hsource, A.mapAffine_point B α hchart w]
    apply (Projectivization.mk_eq_mk_iff' l _ _ _ _).mpr
    refine ⟨(θ a)⁻¹, ?_⟩
    change (θ a)⁻¹ • T (A.coordinates (a, v)) = B.origin + (f w : W)
    rw [A.origin_smul_normalize a ha v, T.map_smulₛₗ]
    change (θ a)⁻¹ • θ a • T (A.origin + (w : V)) = _
    rw [inv_smul_smul₀ ((θ.injective.ne ha).trans_eq θ.map_zero), hTaffine]

end Chart

end Incidence

/-- Line incidence in the unit quotient agrees with projective collinearity. -/
private theorem onLine_iff_collinear (x y z : PG k K) :
    OnLine x y z ↔ Collinear (projectivePoints x) (projectivePoints y) (projectivePoints z) :=
  (collinear_mk x.out.ne_zero y.out.ne_zero z.out.ne_zero).symm

/-- A transcendental element prevents the field from being finite-dimensional over its base. -/
private theorem functionField_not_finite (hK : IsFunctionField k K) : ¬ Module.Finite k K := by
  obtain ⟨x, hx⟩ := hK.exists_transcendental
  intro h
  exact hx (Algebra.IsAlgebraic.isAlgebraic x)

/-- An infinite-dimensional vector space contains an independent pair. -/
private theorem exists_independent_pair {V : Type*} [AddCommGroup V] [Module k V]
    (h : ¬ Module.Finite k V) : ∃ a b : V, LinearIndependent k ![a, b] := by
  have hr : Cardinal.aleph0 ≤ Module.rank k V :=
    le_of_not_gt (mt Module.rank_lt_aleph0_iff.mp h)
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank (n := 2)
    ((Cardinal.natCast_lt_aleph0 (n := 2)).le.trans hr)
  refine ⟨v 0, v 1, ?_⟩
  convert hv using 1
  funext i
  fin_cases i <;> rfl


end ProjectiveLift

@[expose] public section

/-- If the source is a one-variable function field, a multiplicative equivalence of the
unit quotients by the respective base-field units that preserves projective line incidence
in both directions lifts to a semilinear equivalence over an isomorphism of the base fields.
The lift sends one to one and induces the given action on unit classes.
Stage II, Lemma 12 of `notes/heights-function-fields.md`. -/
theorem semilinear_lift (hK : IsFunctionField k K)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃ (θ : k ≃+* l) (S : K ≃ₛₗ[(θ : k →+* l)] L), S 1 = 1 ∧ Represents u S := by
  let α : Projectivization k K ≃ Projectivization l L :=
    projectivePoints.symm.trans (u.toEquiv.trans projectivePoints)
  have hα (a b z : Projectivization k K) :
      Collinear a b z ↔ Collinear (α a) (α b) (α z) := by
    obtain ⟨x, rfl⟩ := projectivePoints.surjective a
    obtain ⟨y, rfl⟩ := projectivePoints.surjective b
    obtain ⟨w, rfl⟩ := projectivePoints.surjective z
    simp only [α, Equiv.trans_apply, Equiv.symm_apply_apply]
    exact (onLine_iff_collinear x y w).symm.trans ((h x y w).trans
      (onLine_iff_collinear (u x) (u y) (u w)))
  let E := subspaceEquiv α hα
  obtain ⟨U, hU⟩ := (Submodule.span k {(1 : K)}).exists_isCompl
  have h1 : (1 : K) ∉ U := (Submodule.disjoint_span_singleton' one_ne_zero).mp hU.symm.disjoint
  have hUcoat : IsCoatom U :=
    Submodule.isCoatom_iff_exists_notMem_isCompl_span_singleton.mpr ⟨1, h1, hU.symm⟩
  let U' := (E U.projectivization).submodule
  let submodules := (Submodule.projectivization.trans E).trans
    Projectivization.Subspace.submodule
  have hU'coat : IsCoatom U' := (submodules.isCoatom_iff U).mpr hUcoat
  have hmem (p : Projectivization k K) : p ∈ U.projectivization ↔ α p ∈ U'.projectivization := by
    rw [show U'.projectivization = E U.projectivization from
      OrderIso.symm_apply_apply Projectivization.Subspace.submodule _]
    change _ ↔ α.symm (α p) ∈ U.projectivization
    rw [Equiv.symm_apply_apply]
  have hone : α (Projectivization.mk k (1 : K) one_ne_zero) =
      Projectivization.mk l (1 : L) one_ne_zero := by
    have hKone : projectivePoints (1 : PG k K) =
        Projectivization.mk k (1 : K) one_ne_zero := by
      simpa only [Units.val_one, QuotientGroup.mk_one] using projectivePoints_mk (k := k) (1 : Kˣ)
    have hLone : projectivePoints (1 : PG l L) =
        Projectivization.mk l (1 : L) one_ne_zero := by
      simpa only [Units.val_one, QuotientGroup.mk_one] using projectivePoints_mk (k := l) (1 : Lˣ)
    rw [← hKone, ← hLone]
    simp only [α, Equiv.trans_apply, Equiv.symm_apply_apply]
    change projectivePoints (u 1) = projectivePoints (1 : PG l L)
    rw [map_one]
  have h1' : (1 : L) ∉ U' := by
    rwa [← Submodule.mk_mem_projectivization_iff _ one_ne_zero, ← hone, ← hmem,
      Submodule.mk_mem_projectivization_iff]
  let A := Chart.ofComplement one_ne_zero hU
  let B := Chart.ofComplement one_ne_zero
    (Submodule.isCompl_span_singleton_of_isCoatom_of_notMem hU'coat h1').symm
  have hchart (p : Projectivization k K) :
      p ∈ A.coord.ker.projectivization ↔ α p ∈ B.coord.ker.projectivization := by
    simpa only [A, B, Chart.ker_ofComplement] using hmem p
  have horigin : α (A.point 0).val = (B.point 0).val := by
    simpa only [Chart.point, A, B, Chart.ofComplement, Submodule.coe_zero, add_zero] using hone
  have hn : ¬ Module.Finite k A.coord.ker := fun hn ↦
    functionField_not_finite hK (Module.Finite.equiv A.coordinates)
  obtain ⟨θ, S, hS, hSp⟩ := A.homogenize B α hα hchart (exists_independent_pair hn) horigin
  refine ⟨θ, S, hS, fun x ↦ ?_⟩
  have hsx : S (x : K) ≠ 0 := (S.injective.ne x.ne_zero).trans_eq S.map_zero
  let y := Units.mk0 (S (x : K)) hsx
  refine ⟨y, rfl, projectivePoints.injective ?_⟩
  rw [projectivePoints_mk y]
  have hpx := hSp (x : K) x.ne_zero
  rw [← projectivePoints_mk x] at hpx
  simp only [α, Equiv.trans_apply, Equiv.symm_apply_apply] at hpx
  exact hpx

end

namespace ProjectiveLift

/-- If the source contains two independent vectors, pointwise proportional additive maps
agreeing at one coincide when the first map sends independent pairs to independent pairs. -/
private theorem additive_eq_of_projective_eq (hd : ∃ a b : K, LinearIndependent k ![a, b])
    (F G : K →+ L)
    (hind : ∀ x y : K, LinearIndependent k ![x, y] → LinearIndependent l ![F x, F y])
    (hscalar : ∀ x : K, x ≠ 0 → ∃ c : l, c • F x = G x)
    (hone : F 1 = G 1) : F = G := by
  have compare {x y : K} (hxy : LinearIndependent k ![x, y]) {r s : l}
      (hr : r • F x = G x) (hs : s • F y = G y) : r = s := by
    have hsum : x + y ≠ 0 := by
      intro h
      exact one_ne_zero ((hxy.eq_zero_of_pair (s := 1) (t := 1) (by simpa using h)).1)
    obtain ⟨t, ht⟩ := hscalar (x + y) hsum
    have heq : r • F x + s • F y = t • F x + t • F y := by
      rw [hr, hs, ← G.map_add, ← ht, F.map_add, smul_add]
    obtain ⟨hrt, hst⟩ := (hind x y hxy).eq_of_pair heq
    exact hrt.trans hst.symm
  ext x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨r, hr⟩ := hscalar x hx
  suffices r = 1 by simpa only [this, one_smul] using hr
  have h1 : (1 : l) • F 1 = G 1 := by simpa only [one_smul] using hone
  by_cases hi : LinearIndependent k ![x, 1]
  · exact compare hi hr h1
  obtain ⟨w, hw⟩ := exists_independent_right hd (one_ne_zero : (1 : K) ≠ 0)
  have hix : ¬ LinearIndependent k ![1, x] :=
    fun h ↦ hi (LinearIndependent.pair_symm_iff.mp h)
  obtain ⟨c, hc⟩ := not_forall.mp (mt (LinearIndependent.pair_iff' one_ne_zero).mpr hix)
  push Not at hc
  have hxw : LinearIndependent k ![x, w] :=
    hc ▸ independent_smul_left (fun he ↦ hx (by simpa [he] using hc.symm)) hw
  obtain ⟨s, hs⟩ := hscalar w (by simpa using hw.ne_zero (1 : Fin 2))
  exact (compare hxw hr hs).trans (compare hw h1 hs).symm

/-- Equal unit classes have representatives proportional over the target base field. -/
private theorem scalar_of_class_eq {x y : Lˣ} (h : (x : PG l L) = y) :
    ∃ c : l, c • (y : L) = (x : L) :=
  (Projectivization.mk_eq_mk_iff' l _ _ x.ne_zero y.ne_zero).mp
    ((projective_mk_eq_iff x y).mpr h)

/-- A semilinear equivalence preserves linear independence of pairs. -/
private theorem semilinear_independent (θ : k ≃+* l) (S : K ≃ₛₗ[(θ : k →+* l)] L)
    {x y : K} (h : LinearIndependent k ![x, y]) : LinearIndependent l ![S x, S y] := by
  have hmap := h.map_of_surjective_injective θ S.toAddEquiv.toAddMonoidHom θ.surjective
    (fun a ha ↦ S.injective (ha.trans S.map_zero.symm)) S.map_smulₛₗ
  convert hmap using 1
  funext i
  fin_cases i <;> rfl

/-- In source dimension at least two, a semilinear lift fixing one and representing a
multiplicative equivalence of unit classes is multiplicative. -/
private theorem lift_map_mul (hd : ∃ a b : K, LinearIndependent k ![a, b])
    (u : PG k K ≃* PG l L) (θ : k ≃+* l) (S : K ≃ₛₗ[(θ : k →+* l)] L)
    (h1 : S 1 = 1) (hS : Represents u S) (b x : K) :
    S (b * x) = S b * S x := by
  by_cases hb : b = 0
  · simp [hb]
  let F := S.toAddEquiv.toAddMonoidHom.comp (AddMonoidHom.mulLeft b)
  let G := (AddMonoidHom.mulLeft (S b)).comp S.toAddEquiv.toAddMonoidHom
  have heq : F = G := by
    refine additive_eq_of_projective_eq (l := l) hd F G ?_ ?_ ?_
    · intro z w hzw
      have hi := hzw.map' (LinearMap.mulLeft k b)
        (LinearMap.ker_eq_bot.mpr (mul_right_injective₀ hb))
      have hmul : LinearIndependent k ![b * z, b * w] := by
        convert hi using 1
        funext i
        fin_cases i <;> rfl
      exact semilinear_independent θ S hmul
    · intro z hz
      let v := Units.mk0 b hb
      let w := Units.mk0 z hz
      obtain ⟨p, hp, hpc⟩ := hS v
      obtain ⟨q, hq, hqc⟩ := hS w
      obtain ⟨r, hr, hrc⟩ := hS (v * w)
      have hclass : ((p * q : Lˣ) : PG l L) = (r : PG l L) := by
        rw [QuotientGroup.mk_mul, ← hpc, ← hqc, ← map_mul, ← QuotientGroup.mk_mul, hrc]
      obtain ⟨c, hc⟩ := scalar_of_class_eq hclass
      refine ⟨c, ?_⟩
      change c • S (b * z) = S b * S z
      simpa only [Units.val_mul, hp, hq, hr, Units.val_mk0, v, w] using hc
    · change S (b * 1) = S b * S 1
      rw [mul_one, h1, mul_one]
  exact DFunLike.congr_fun heq x

/-- In source dimension at least two, a field isomorphism inducing the same action on
unit classes as a semilinear lift fixing one agrees with that lift. -/
private theorem lift_unique (hd : ∃ a b : K, LinearIndependent k ![a, b])
    (u : PG k K ≃* PG l L) (θ : k ≃+* l) (S : K ≃ₛₗ[(θ : k →+* l)] L)
    (h1 : S 1 = 1) (hS : Represents u S) (τ : K ≃+* L) (hτ : Represents u τ) :
    ∀ x, S x = τ x := by
  have heq : S.toAddEquiv.toAddMonoidHom = τ.toAddMonoidHom := by
    refine additive_eq_of_projective_eq hd _ _ (fun _ _ h ↦ semilinear_independent θ S h) ?_ ?_
    · intro x hx
      let v := Units.mk0 x hx
      obtain ⟨y, hy, hyc⟩ := hS v
      obtain ⟨z, hz, hzc⟩ := hτ v
      obtain ⟨c, hc⟩ := scalar_of_class_eq (hzc.symm.trans hyc)
      refine ⟨c, ?_⟩
      change c • S x = τ x
      simpa only [hy, hz, v, Units.val_mk0] using hc
    · exact h1.trans τ.map_one.symm
  exact DFunLike.congr_fun heq

end ProjectiveLift

@[expose] public section

/-- If the source is a one-variable function field, a multiplicative equivalence of the
unit quotients by the respective base-field units preserving line incidence in both directions
is induced on those unit classes by exactly one field isomorphism.
Stage II, Lemma 12 of `notes/heights-function-fields.md`. -/
theorem field_of_lines (hK : IsFunctionField k K)
    (u : PG k K ≃* PG l L) (h : Lines u) :
    ∃! σ : K ≃+* L, Represents u σ := by
  obtain ⟨θ, S, h1, hS⟩ := semilinear_lift hK u h
  have hd := exists_independent_pair (functionField_not_finite hK)
  let σ : K ≃+* L :=
    { __ := S.toAddEquiv
      map_mul' := lift_map_mul hd u θ S h1 hS }
  refine ⟨σ, hS, fun τ hτ ↦ ?_⟩
  ext x
  exact (lift_unique hd u θ S h1 hS τ hτ x).symm

end

end MilnorAlgDep.Heights.FunctionField
