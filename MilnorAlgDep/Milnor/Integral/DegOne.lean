module

public import MilnorAlgDep.Milnor.Comparison.Integral
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The integral Milnor ring in degree one

Blueprint, Section 1.2 (the Milnor ring `K^M_*(K)`); used for the integral corollaries of
Blueprint Theorem D (`MilnorAlgDep.Milnor.Integral.TheoremD`).

`K^M_1(L) = L^×`: the map `ι : Additive Lˣ →+ MilnorK L` is injective (`MilnorK.ι_injective`)
with image the degree one part `grade L 1` (`MilnorK.grade_one`). The relations of `K^M_*(L)` live
in degree two, so they are seen by the trivial square-zero extension `ℤ ⊕ L^×`: the map
`a ↦ (0, a)` extends to a ring homomorphism `MilnorK.toSqZero : K^M_*(L) → ℤ ⊕ L^×`, whose
second component `MilnorK.π₁` is a retraction of `ι`.

For a graded ring homomorphism `φ : K^M_*(K) → K^M_*(L)` (`MilnorK.IsGraded`), the degree one
part `MilnorK.degOne φ = π₁ ∘ φ ∘ ι : K^× → L^×` satisfies `φ (ι a) = ι (degOne φ a)`, and it is
bijective if `φ` is (`MilnorK.IsGraded.degOne_bijective`; the inverse of `φ` is not assumed to be
graded).

## Main definitions

* `MilnorK.toSqZero L : MilnorK L →+* TrivSqZeroExt ℤ (Additive Lˣ)`, `MilnorK.π₁`.
* `MilnorK.IsGraded φ`: `φ` maps `K^M_n(K)` into `K^M_n(L)` for every `n`.
* `MilnorK.degOne φ : Additive Kˣ →+ Additive Lˣ`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace MilnorK

variable {K L : Type*} [Field K] [Field L]

section SqZero

/-- The opposite `ℤ`-module structure on `Additive Lˣ` (auxiliary, for the trivial square-zero
extension `ℤ ⊕ L^×`). -/
noncomputable local instance instModuleIntMop : Module ℤᵐᵒᵖ (Additive Lˣ) :=
  Module.compHom _ ((RingHom.id ℤ).fromOpposite fun _ _ ↦ Commute.all _ _)

local instance instIsCentralScalar : IsCentralScalar ℤ (Additive Lˣ) := ⟨fun _ _ ↦ rfl⟩

variable (L) in
/-- The ring homomorphism `K^M_*(L) → ℤ ⊕ L^×` (trivial square-zero extension) sending `ι a`
to `(0, a)`. It exists because `(0, a) (0, b) = 0`, in particular on Steinberg pairs. -/
noncomputable def toSqZero : MilnorK L →+* TrivSqZeroExt ℤ (Additive Lˣ) :=
  lift (TrivSqZeroExt.inrHom ℤ (Additive Lˣ)).toAddMonoidHom fun _ _ _ ↦
    TrivSqZeroExt.inr_mul_inr ℤ _ _

@[simp]
theorem toSqZero_ι (a : Additive Lˣ) : toSqZero L (ι L a) = TrivSqZeroExt.inr a :=
  lift_ι _ _ a

variable (L) in
/-- The projection `K^M_*(L) → L^×` onto degree one: the second component of `toSqZero`. It is
a retraction of `ι` (`π₁_ι`) and vanishes in all degrees `≠ 1`. -/
noncomputable def π₁ : MilnorK L →+ Additive Lˣ :=
  (TrivSqZeroExt.sndHom ℤ (Additive Lˣ)).toAddMonoidHom.comp (toSqZero L).toAddMonoidHom

theorem π₁_apply (x : MilnorK L) : π₁ L x = (toSqZero L x).snd :=
  rfl

@[simp]
theorem π₁_ι (a : Additive Lˣ) : π₁ L (ι L a) = a := by
  rw [π₁_apply, toSqZero_ι, TrivSqZeroExt.snd_inr]

variable (L) in
/-- `K^M_1(L) = L^×`: the map `ι : L^× → K^M_*(L)` is injective. -/
theorem ι_injective : Function.Injective (ι L) :=
  Function.LeftInverse.injective (g := π₁ L) π₁_ι

theorem ι_inj {a b : Additive Lˣ} : ι L a = ι L b ↔ a = b :=
  (ι_injective L).eq_iff

variable (L) in
/-- The degree one part of `K^M_*(L)` is the image of `ι`. -/
theorem grade_one : grade L 1 = LinearMap.range (ι L).toIntLinearMap := by
  rw [grade, pow_one]

theorem mem_grade_one_iff {x : MilnorK L} : x ∈ grade L 1 ↔ ∃ a, ι L a = x := by
  rw [grade_one]
  rfl

variable (L) in
/-- `K^M_1(L) = L^×`: `ι` is an isomorphism of `L^×` onto the degree one part `grade L 1`. -/
noncomputable def gradeOneEquiv : Additive Lˣ ≃ₗ[ℤ] grade L 1 :=
  (LinearEquiv.ofInjective (ι L).toIntLinearMap (ι_injective L)).trans
    (LinearEquiv.ofEq _ _ (grade_one L).symm)

@[simp]
theorem coe_gradeOneEquiv (a : Additive Lˣ) : (gradeOneEquiv L a : MilnorK L) = ι L a :=
  rfl

/-! ### Graded homomorphisms and their degree one part -/

/-- A ring homomorphism `φ : K^M_*(K) → K^M_*(L)` is *graded* if it maps the degree `n` part
`K^M_n(K)` into `K^M_n(L)`, for every `n`. -/
def IsGraded (φ : MilnorK K →+* MilnorK L) : Prop :=
  ∀ n, ∀ x ∈ grade K n, φ x ∈ grade L n

/-- The degree one part `φ₁ = π₁ ∘ φ ∘ ι : K^× → L^×` of a ring homomorphism
`φ : K^M_*(K) → K^M_*(L)`. If `φ` is graded, `φ (ι a) = ι (φ₁ a)` (`IsGraded.apply_ι`). -/
noncomputable def degOne (φ : MilnorK K →+* MilnorK L) : Additive Kˣ →+ Additive Lˣ :=
  (π₁ L).comp (φ.toAddMonoidHom.comp (ι K))

theorem degOne_apply (φ : MilnorK K →+* MilnorK L) (a : Additive Kˣ) :
    degOne φ a = π₁ L (φ (ι K a)) :=
  rfl

namespace IsGraded

variable {φ : MilnorK K →+* MilnorK L}

theorem apply_ι (hφ : IsGraded φ) (a : Additive Kˣ) : φ (ι K a) = ι L (degOne φ a) := by
  obtain ⟨b, hb⟩ := mem_grade_one_iff.1 (hφ 1 _ (ι_mem_grade_one a))
  rw [degOne_apply, ← hb, π₁_ι]

/-- For graded `φ`, `toSqZero ∘ φ = (id ⊕ φ₁) ∘ toSqZero`. -/
theorem toSqZero_comp (hφ : IsGraded φ) :
    (toSqZero L).comp φ =
      (TrivSqZeroExt.map (degOne φ).toIntLinearMap).toRingHom.comp (toSqZero K) :=
  ringHom_ext fun a ↦ by
    simp only [RingHom.comp_apply, hφ.apply_ι, toSqZero_ι, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, TrivSqZeroExt.map_inr, AddMonoidHom.coe_toIntLinearMap]

/-- For graded `φ`, `π₁ ∘ φ = φ₁ ∘ π₁`. -/
theorem π₁_apply (hφ : IsGraded φ) (x : MilnorK K) : π₁ L (φ x) = degOne φ (π₁ K x) := by
  have h := congrArg TrivSqZeroExt.snd (RingHom.congr_fun hφ.toSqZero_comp x)
  rw [RingHom.comp_apply, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    TrivSqZeroExt.snd_map] at h
  exact h

/-- The degree one part of a graded ring isomorphism `K^M_*(K) → K^M_*(L)` is an isomorphism
`K^× → L^×`. (The inverse of `φ` is not assumed to be graded: surjectivity of `φ₁` comes from
`π₁ ∘ φ = φ₁ ∘ π₁`.) -/
theorem degOne_bijective (hφ : IsGraded φ) (hb : Function.Bijective φ) :
    Function.Bijective (degOne φ) := by
  refine ⟨fun a b hab ↦ ?_, fun b ↦ ?_⟩
  · have h : φ (ι K a) = φ (ι K b) := by rw [hφ.apply_ι, hφ.apply_ι, hab]
    exact ι_injective K (hb.1 h)
  · obtain ⟨x, hx⟩ := hb.2 (ι L b)
    refine ⟨π₁ K x, ?_⟩
    rw [← hφ.π₁_apply, hx, π₁_ι]

end IsGraded

end SqZero

end MilnorK

end MilnorAlgDep
