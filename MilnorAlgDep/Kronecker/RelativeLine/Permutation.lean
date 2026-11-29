module

public import MilnorAlgDep.Kronecker.RelativeLine.DegreeTwo
public import Mathlib.Data.Finsupp.Ext

/-!
# Permuting the factors of the relative line

The product compatibility construction in Part A of `notes/relative-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RelativeLine

variable {k : Type*} [Field k]

namespace Permutation

open MilnorKRel

noncomputable section

/-- The additive group of rational-function units modulo the denominator. -/
private abbrev D₁ (J : Subgroup kˣ) := Additive ((RatFunc k)ˣ ⧸ lineGroup J)

/-- The constant unit in the rational function field. -/
private abbrev constant (c : kˣ) : (RatFunc k)ˣ :=
  Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c

/-- The degree-one class of an actual rational-function unit. -/
private abbrev cl (J : Subgroup kˣ) (a : (RatFunc k)ˣ) : D₁ J := .ofMul (a : _ ⧸ _)

/-- Given the split-line coordinate equivalence with the stated values on constants and linear
factors, additive homomorphisms out of degree one are determined by those classes. -/
private theorem hom_ext (J : Subgroup kˣ)
    (d : D₁ J ≃+ Additive (kˣ ⧸ J) × (k →₀ ℤ))
    (hf : ∀ a, d (cl J (factor a)) = (0, Finsupp.single a 1))
    (hc : ∀ c : kˣ, d (cl J (constant c)) = (.ofMul (c : kˣ ⧸ J), 0))
    {A : Type*} [AddCommGroup A] {f g : D₁ J →+ A}
    (hfactor : ∀ a, f (cl J (factor a)) = g (cl J (factor a)))
    (hconst : ∀ c, f (cl J (constant c)) = g (cl J (constant c))) : f = g := by
  have hconst' (c : Additive (kˣ ⧸ J)) : f (d.symm (c, 0)) = g (d.symm (c, 0)) := by
    induction c using Additive.rec with
    | ofMul c =>
      induction c using QuotientGroup.induction_on with
      | H c =>
        rw [← hc c, d.symm_apply_apply, hconst c]
  have hfactor' : (f.comp d.symm.toAddMonoidHom).comp (AddMonoidHom.inr _ _) =
      (g.comp d.symm.toAddMonoidHom).comp (AddMonoidHom.inr _ _) := by
    apply Finsupp.addHom_ext'
    intro a
    apply AddMonoidHom.ext_int
    simpa only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, AddMonoidHom.inr_apply,
      AddEquiv.coe_toAddMonoidHom, ← hf a, d.symm_apply_apply] using hfactor a
  apply AddMonoidHom.ext
  intro x
  obtain ⟨⟨c, m⟩, rfl⟩ := d.symm.surjective x
  have hadd : (c, m) = (c, 0) + (0, m) := by simp
  rw [hadd, map_add, map_add, map_add, hconst']
  exact congrArg (g (d.symm (c, 0)) + ·) (DFunLike.congr_fun hfactor' m)

/-- The product of two degree-one classes as a bilinear map into degree two. -/
private def product (J : Subgroup kˣ) : D₁ J →+ D₁ J →+ M₂ (lineGroup J) where
  toFun x :=
    { toFun y := ⟨ι (lineGroup J) x * ι (lineGroup J) y, by
        rw [grade_eq_pow, pow_two]
        exact Submodule.mul_mem_mul (ι_mem_grade_one _) (ι_mem_grade_one _)⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' y z := by apply Subtype.ext; simp [mul_add] }
  map_zero' := by ext y; simp
  map_add' x x' := by ext y; simp [add_mul]

/-- The degree-two product coerces to multiplication of generators in the ring. -/
private theorem coe_product (J : Subgroup kˣ) (x y : D₁ J) :
    (product J x y : MilnorKRel (lineGroup J)) = ι (lineGroup J) x * ι (lineGroup J) y := rfl

/-- The product of two unit classes changes sign when their order is reversed. -/
private theorem product_comm (J : Subgroup kˣ) (a b : (RatFunc k)ˣ) :
    product J (cl J a) (cl J b) = -product J (cl J b) (cl J a) := by
  apply Subtype.ext
  simpa only [coe_product, Submodule.coe_neg, map_neg, map_mul, toRel_ι]
    using congrArg (toRel (lineGroup J)) (MilnorK.ι_mul_ι_comm a b)

/-- Negation preserves a unit class if minus one belongs to the denominator. -/
private theorem cl_neg (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) (x : (RatFunc k)ˣ) :
    cl J (-x) = cl J x := by
  have hm : (-1 : (RatFunc k)ˣ) ∈ lineGroup J := by
    change (-1 : (RatFunc k)ˣ) ∈ J.map _
    exact ⟨-1, hsign, Units.ext (by simp)⟩
  change Additive.ofMul ((-x : (RatFunc k)ˣ) : (RatFunc k)ˣ ⧸ lineGroup J) = _
  apply congrArg Additive.ofMul
  rw [← neg_one_mul x, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hm, one_mul]

/-- Products of a unit class with itself vanish when minus one belongs to the denominator. -/
private theorem product_self (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) (x : (RatFunc k)ˣ) :
    product J (cl J x) (cl J x) = 0 := by
  apply Subtype.ext
  simpa only [coe_product, Submodule.coe_zero, map_zero, map_mul, toRel_ι, cl_neg J hsign]
    using congrArg (toRel (lineGroup J)) (MilnorK.ι_mul_ι_neg x)

/-- If `−1 ∈ J`, the product of the factors at distinct `a,b` is the sum of their two mixed products
with the secant difference `b−a`, in the indicated order. -/
private theorem product_factors (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J)
    {a b : k} (hab : a ≠ b) :
    let c := Units.mk0 (b - a) (sub_ne_zero.2 hab.symm)
    product J (cl J (factor a)) (cl J (factor b)) =
      product J (cl J (factor a)) (cl J (constant c)) +
        product J (cl J (constant c)) (cl J (factor b)) := by
  intro c
  have hsum : ((factor a / constant c : (RatFunc k)ˣ) : RatFunc k) +
      ((-(factor b / constant c) : (RatFunc k)ˣ) : RatFunc k) = 1 := by
    have hc : ((constant c : (RatFunc k)ˣ) : RatFunc k) =
        RatFunc.C b - RatFunc.C a := by
      change RatFunc.C (b - a) = _
      exact map_sub RatFunc.C b a
    simp only [Units.val_div_eq_div_val, Units.val_neg, ← sub_eq_add_neg, ← sub_div,
      factor, Units.val_mk0]
    rw [show RatFunc.X - RatFunc.C a - (RatFunc.X - RatFunc.C b) =
      RatFunc.C b - RatFunc.C a by ring, ← hc, div_self (constant c).ne_zero]
  have hz : product J (cl J (factor a / constant c))
      (cl J (-(factor b / constant c))) = 0 :=
    Subtype.ext (ι_mul_ι_eq_zero (lineGroup J) hsum)
  have hdiv (x y : (RatFunc k)ˣ) : cl J (x / y) = cl J x - cl J y := by
    exact ofMul_div (x : (RatFunc k)ˣ ⧸ lineGroup J) (y : (RatFunc k)ˣ ⧸ lineGroup J)
  rw [cl_neg J hsign, hdiv (factor a) (constant c), hdiv (factor b) (constant c)] at hz
  simp only [map_sub, AddMonoidHom.sub_apply, product_self J hsign, sub_zero, sub_sub,
    sub_eq_zero] at hz
  rwa [add_comm] at hz

/-- Fix the constant coordinate and permute the finitely supported affine coordinates. -/
private def permuteCoordinates {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : k ≃ k) : A × (k →₀ B) ≃+ A × (k →₀ B) :=
  (AddEquiv.refl A).prodCongr (Finsupp.domCongr j)

omit [Field k] in
/-- A singleton coordinate is transported to the permuted index. -/
private theorem permuteCoordinates_single {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : k ≃ k) (a : k) (b : B) :
    permuteCoordinates (A := A) j (0, Finsupp.single a b) = (0, Finsupp.single (j a) b) := by
  change (0, Finsupp.equivMapDomain j (Finsupp.single a b)) = _
  rw [Finsupp.equivMapDomain_single]

omit [Field k] in
/-- The permutation fixes classes supported only in the constant coordinate. -/
private theorem permuteCoordinates_const {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (j : k ≃ k) (a : A) :
    permuteCoordinates j (a, (0 : k →₀ B)) = (a, 0) := by
  change (a, Finsupp.domCongr j (0 : k →₀ B)) = _
  rw [map_zero]

/-- Conjugate an affine-coordinate permutation by the given coordinate equivalence. -/
private def transport {V A B : Type*} [AddCommGroup V] [AddCommGroup A] [AddCommGroup B]
    (d : V ≃+ A × (k →₀ B)) (j : k ≃ k) : V ≃+ V :=
  d.trans ((permuteCoordinates j).trans d.symm)

/-- In degree one, transport sends the class of a factor to the class at its permuted label. -/
private theorem transport_factor (J : Subgroup kˣ)
    (d : D₁ J ≃+ Additive (kˣ ⧸ J) × (k →₀ ℤ))
    (hf : ∀ a, d (cl J (factor a)) = (0, Finsupp.single a 1)) (j : k ≃ k) (a : k) :
    transport d j (cl J (factor a)) = cl J (factor (j a)) := by
  change d.symm (permuteCoordinates j (d _)) = _
  rw [hf, permuteCoordinates_single, ← hf, d.symm_apply_apply]

/-- In degree one, transport fixes the class of each constant. -/
private theorem transport_constant (J : Subgroup kˣ)
    (d : D₁ J ≃+ Additive (kˣ ⧸ J) × (k →₀ ℤ))
    (hc : ∀ c : kˣ, d (cl J (constant c)) = (.ofMul (c : kˣ ⧸ J), 0)) (j : k ≃ k) (c : kˣ) :
    transport d j (cl J (constant c)) = cl J (constant c) := by
  change d.symm (permuteCoordinates j (d _)) = _
  rw [hc, permuteCoordinates_const, ← hc, d.symm_apply_apply]

/-- A secant ratio in the denominator identifies the classes of the two secant differences. -/
private theorem secant_const (J : Subgroup kˣ) (j : k ≃ k)
    (hj : ∀ a b : k, a ≠ b → ∃ u ∈ J, j a - j b = (u : k) * (a - b))
    {a b : k} (hab : a ≠ b) :
    cl J (constant (Units.mk0 (j a - j b) (sub_ne_zero.2 (j.injective.ne hab)))) =
      cl J (constant (Units.mk0 (a - b) (sub_ne_zero.2 hab))) := by
  obtain ⟨u, hu, he⟩ := hj a b hab
  have hmul : Units.mk0 (j a - j b) (sub_ne_zero.2 (j.injective.ne hab)) =
      u * Units.mk0 (a - b) (sub_ne_zero.2 hab) := Units.ext he
  have hm : constant u ∈ lineGroup J := ⟨u, hu, rfl⟩
  apply congrArg Additive.ofMul
  change (↑(Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)
    (Units.mk0 (j a - j b) _)) : (RatFunc k)ˣ ⧸ lineGroup J) = _
  rw [hmul, map_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hm, one_mul]

/-- The degree-one permutation commutes with products after applying the degree-two permutation.
-/
private theorem product_compat (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J)
    (j : k ≃ k) (hj : ∀ a b : k, a ≠ b → ∃ u ∈ J, j a - j b = (u : k) * (a - b))
    (d : D₁ J ≃+ Additive (kˣ ⧸ J) × (k →₀ ℤ))
    (hf : ∀ a, d (cl J (factor a)) = (0, Finsupp.single a 1))
    (hc : ∀ c : kˣ, d (cl J (constant c)) = (.ofMul (c : kˣ ⧸ J), 0))
    (d₂ : M₂ (lineGroup J) ≃+ M₂ J × copies k (Additive (kˣ ⧸ J)))
    (hc₂ : ∀ z : M₂ J, (d₂.symm (z, 0) : MilnorKRel (lineGroup J)) =
      MilnorKRel.map (algebraMap k (RatFunc k)) (H₀ := J) (H := lineGroup J)
        (Subgroup.le_comap_map _ _) z)
    (hm₂ : ∀ (a : k) (c : kˣ), (d₂.symm (0, singleCopy a (.ofMul (c : kˣ ⧸ J))) :
      MilnorKRel (lineGroup J)) = symbol (lineGroup J) (factor a) (constant c))
    (x y : D₁ J) :
    product J (transport d j x) (transport d j y) = transport d₂ j (product J x y) := by
  have hf' := transport_factor J d hf j
  have hc' := transport_constant J d hc j
  let p := product J
  let T := transport d₂ j
  have hmixed (a : k) (c : kˣ) :
      T (p (cl J (factor a)) (cl J (constant c))) =
        p (cl J (factor (j a))) (cl J (constant c)) := by
    have h (b : k) : d₂.symm (0, singleCopy b (.ofMul (c : kˣ ⧸ J))) =
        p (cl J (factor b)) (cl J (constant c)) := Subtype.ext (hm₂ b c)
    rw [← h a, ← h (j a)]
    change d₂.symm (permuteCoordinates j (d₂ (d₂.symm _))) = _
    rw [d₂.apply_symm_apply, singleCopy, permuteCoordinates_single]
    rfl
  have hmixed' (a : k) (c : kˣ) :
      T (p (cl J (constant c)) (cl J (factor a))) =
        p (cl J (constant c)) (cl J (factor (j a))) := by
    change T (product J _ _) = product J _ _
    rw [product_comm J (constant c), map_neg, hmixed, product_comm J (constant c)]
  let lhs : D₁ J →+ D₁ J →+ M₂ (lineGroup J) :=
    ((AddMonoidHom.compHom' (transport d j).toAddMonoidHom).comp p).comp
      (transport d j).toAddMonoidHom
  let rhs : D₁ J →+ D₁ J →+ M₂ (lineGroup J) :=
    (AddMonoidHom.compHom T.toAddMonoidHom).comp p
  have e : lhs = rhs := by
    refine hom_ext J d hf hc (fun a ↦ ?_) (fun c ↦ ?_)
    · refine hom_ext J d hf hc (fun b ↦ ?_) (fun c ↦ ?_)
      · change p (transport d j (cl J (factor a))) (transport d j (cl J (factor b))) =
          T (p (cl J (factor a)) (cl J (factor b)))
        rw [hf', hf']
        by_cases hab : a = b
        · subst b
          simp only [p, product_self J hsign, map_zero]
        · simp only [p, product_factors J hsign hab, product_factors J hsign (j.injective.ne hab),
            secant_const J j hj (Ne.symm hab), map_add, hmixed, hmixed']
      · change p (transport d j (cl J (factor a))) (transport d j (cl J (constant c))) = _
        rw [hf', hc']
        exact (hmixed a c).symm
    · refine hom_ext J d hf hc (fun a ↦ ?_) (fun b ↦ ?_)
      · change p (transport d j (cl J (constant c))) (transport d j (cl J (factor a))) = _
        rw [hc', hf']
        exact (hmixed' a c).symm
      · change p (transport d j (cl J (constant c))) (transport d j (cl J (constant b))) =
          T (p (cl J (constant c)) (cl J (constant b)))
        rw [hc', hc']
        let z : M₂ J := ⟨symbol J c b, symbol_mem_grade_two c b⟩
        have hz : d₂.symm (z, 0) = p (cl J (constant c)) (cl J (constant b)) :=
          Subtype.ext ((hc₂ z).trans (map_symbol _ _ c b))
        rw [← hz]
        change _ = d₂.symm (permuteCoordinates j (d₂ (d₂.symm _)))
        rw [d₂.apply_symm_apply, permuteCoordinates_const]
  exact DFunLike.congr_fun (DFunLike.congr_fun e x) y

end

end Permutation

open Permutation MilnorKRel in
/-- For algebraically closed `k` and `−1 ∈ J`, a permutation preserving each secant difference
modulo `J` induces a graded integral Milnor automorphism fixing constants and permuting linear
factor classes.
See Part A (The product in degree two) of `notes/relative-general.md`. Proof package J. -/
theorem permute_factors [IsAlgClosed k] (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) (j : k ≃ k)
    (hj : ∀ a b : k, a ≠ b → ∃ u ∈ J, j a - j b = (u : k) * (a - b)) :
    ∃ φ : MilnorKRel (lineGroup J) ≃+* MilnorKRel (lineGroup J),
      MilnorKRel.IsGraded φ.toRingHom ∧
      (∀ a, φ (MilnorKRel.ι (lineGroup J) (.ofMul (factor a : (RatFunc k)ˣ ⧸ _))) =
        MilnorKRel.ι (lineGroup J) (.ofMul (factor (j a) : (RatFunc k)ˣ ⧸ _))) ∧
      ∀ c : kˣ, let x := Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c
                let z := MilnorKRel.ι (lineGroup J) (.ofMul (x : (RatFunc k)ˣ ⧸ _))
                φ z = z := by
  classical
  obtain ⟨d, hf, hc⟩ := line_degree_one J
  obtain ⟨d₂, hc₂, hm₂⟩ := line_degree_two J hsign
  have make (e : k ≃ k) (he : ∀ a b : k, a ≠ b → ∃ u ∈ J,
      e a - e b = (u : k) * (a - b)) :
      ∃ f : MilnorKRel (lineGroup J) →+* MilnorKRel (lineGroup J),
        ∀ x, f (ι (lineGroup J) x) = ι (lineGroup J) (transport d e x) := by
    have hstein (a b : (RatFunc k)ˣ) (hab : (a : RatFunc k) + b = 1) :
        ι (lineGroup J) (transport d e (cl J a)) *
          ι (lineGroup J) (transport d e (cl J b)) = 0 := by
      have hz : product J (cl J a) (cl J b) = 0 :=
        Subtype.ext (ι_mul_ι_eq_zero (lineGroup J) hab)
      have hp := product_compat J hsign e he d hf hc d₂ hc₂ hm₂ (cl J a) (cl J b)
      rw [hz, map_zero] at hp
      exact congrArg Subtype.val hp
    exact ⟨lift ((ι (lineGroup J)).comp (transport d e).toAddMonoidHom) hstein,
      lift_ι _ hstein⟩
  have hj' (a b : k) (hab : a ≠ b) : ∃ u ∈ J, j.symm a - j.symm b = (u : k) * (a - b) := by
    obtain ⟨u, hu, h⟩ := hj (j.symm a) (j.symm b) (j.symm.injective.ne hab)
    rw [j.apply_symm_apply, j.apply_symm_apply] at h
    exact ⟨u⁻¹, J.inv_mem hu, by rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul]⟩
  obtain ⟨f, hφ⟩ := make j hj
  obtain ⟨g, hψ⟩ := make j.symm hj'
  have hinv (e : k ≃ k) : (transport d e).symm = transport d e.symm := by
    ext x
    rfl
  have hgf : g.comp f = RingHom.id _ := by
    apply MilnorKRel.ringHom_ext
    intro x
    rw [RingHom.comp_apply, RingHom.id_apply, hφ, hψ, ← hinv, AddEquiv.symm_apply_apply]
  have hfg : f.comp g = RingHom.id _ := by
    apply MilnorKRel.ringHom_ext
    intro x
    rw [RingHom.comp_apply, RingHom.id_apply, hψ, hφ, ← hinv, AddEquiv.apply_symm_apply]
  let φ := RingEquiv.ofRingHom f g hfg hgf
  refine ⟨φ, MilnorKRel.isGraded_of_apply_ι hφ, ?_, ?_⟩
  · intro a
    change f (ι (lineGroup J) (cl J (factor a))) = _
    rw [hφ, transport_factor J d hf j]
  · intro c
    change f (ι (lineGroup J) (cl J (constant c))) = _
    rw [hφ, transport_constant J d hc j]

end MilnorAlgDep.Kronecker.RelativeLine
