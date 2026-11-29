module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import MilnorAlgDep.Heights.Coordinates
public import MilnorAlgDep.Heights.Space

/-!
# Realification of the logarithmic embedding

Logarithmic embedding and realification of the number-field multiplicative group modulo roots of
unity (Lemmas 1–2 of `notes/heights.md`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField
open scoped TensorProduct NumberField

variable {K : Type*} [Field K] [NumberField K]

open Classical in
/-- One positive exponent principalizes every finite prime ideal. The corresponding generators
have the indicated orders. Part of Lemma 2 of `notes/heights.md` (package W2). -/
theorem principal_powers : ∃ C : ℕ, 0 < C ∧ ∀ v : FinitePlace K, ∃ t : Kˣ,
    ∀ w : FinitePlace K, ordAt w t = if w = v then (C : ℤ) else 0 := by sorry

/-- Vanishing of all finite orders characterizes the image of the integral unit group. Part of
Lemma 2 of `notes/heights.md` (package W2). -/
theorem unit_kernel (x : Kˣ) : (∀ v, ordAt v x = 0) ↔
    ∃ t : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K).toMonoidHom t = x := by sorry

variable (K)

/-- The common kernel of the normalized logarithmic coordinates consists of the roots of unity.
Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem coord_kernel (x : Kˣ) : (∀ v, coord K x v = 0) ↔ x ∈ Mu K := by sorry

/-- The additive logarithmic homomorphism on `G K`. The product formula puts its finitely
supported coordinates in the zero-sum space, and the roots of unity map to zero. Used in “The
logarithmic embedding” in `notes/heights.md`. -/
def logVector : Additive (G K) →+ X (Places K) := by
  let logs (x : Kˣ) : X (Places K) := by
    have hs := (coord_support_sum K x).1
    have hz := (coord_support_sum K x).2
    refine ⟨Finsupp.ofSupportFinite (coord K x) hs, ?_⟩
    rw [LinearMap.mem_ker, Finsupp.linearCombination_apply]
    simpa only [smul_eq_mul, mul_one, Finsupp.sum, Finsupp.ofSupportFinite_support,
      Finsupp.ofSupportFinite_coe, ← finsum_eq_sum _ hs] using hz
  have coord_mul (x y : Kˣ) (v : Places K) : coord K (x * y) v = coord K x v + coord K y v := by
    cases v with
    | inl v =>
      simp only [coord, Units.val_mul, map_mul, Real.log_mul ((map_ne_zero v).mpr x.ne_zero)
        ((map_ne_zero v).mpr y.ne_zero), add_div]
    | inr v =>
      simp only [coord, Units.val_mul, map_mul, Real.log_mul ((map_ne_zero v).mpr x.ne_zero)
        ((map_ne_zero v).mpr y.ne_zero), mul_add, add_div]
  let f : Kˣ →* Multiplicative (X (Places K)) :=
    MonoidHom.mk' (fun x ↦ Multiplicative.ofAdd (logs x)) fun x y ↦ by
      apply Subtype.ext
      ext v
      exact coord_mul x y v
  refine (QuotientGroup.lift (Mu K) f ?_).toAdditiveLeft
  intro x hx
  change logs x = 0
  apply Subtype.ext
  ext v
  exact (coord_kernel K x).mpr hx v

/-- The logarithm of the quotient class of a field unit evaluates to its normalized local
coordinate. Part of Lemma 1 of `notes/heights.md` (package W2). W0 proves this by reduction of
the definition. -/
theorem logVector_mk (x : Kˣ) (v : Places K) :
    (logVector K (.ofMul (x : G K))).val v = coord K x v := rfl

/-- The mass of a logarithmic vector is the absolute logarithmic height of the corresponding
quotient class. Part of Lemma 1 of `notes/heights.md` (package W2). -/
theorem log_mass (x : G K) :
    mass (logVector K (.ofMul x)) = height K le_rfl x := by sorry

/-- There is a unique real-linear equivalence extending the logarithm from pure tensors with
scalar one. Part of Lemma 2 of `notes/heights.md` (package W2). -/
theorem log_realification :
    ∃! E : RealGroup K ≃ₗ[ℝ] X (Places K),
      ∀ x : Additive (G K), E (1 ⊗ₜ[ℤ] x) = logVector K x := by sorry

end MilnorAlgDep.Heights
