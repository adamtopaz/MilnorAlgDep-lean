module

public import MilnorAlgDep.Kronecker.Rational.PhaseScales
public import MilnorAlgDep.Kronecker.PolynomialPair
public import MilnorAlgDep.Kronecker.Kaplansky

/-!
# Reconstructing the constant fields

Lemmas 4 and 5 of `notes/rational-curves.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalCurve

noncomputable section

open Filter MvPolynomial VOf PolynomialPair

variable {k l : Type*} [Field k] [Field l]

private abbrev Ultra (U : Ultrafilter ℕ) (A : Type*) := (U : Filter ℕ).Germ A

private abbrev unitGerm {A : Type*} [Field A] (U : Ultrafilter ℕ) (f : ℕ → Aˣ) :
    (Ultra U A)ˣ :=
  germToUnit U A (f : Ultra U Aˣ)

private theorem unitGerm_surjective {A : Type*} [Field A] (U : Ultrafilter ℕ) :
    Function.Surjective (unitGerm (A := A) U) := by
  intro x
  obtain ⟨g, rfl⟩ := (germToUnit_bijective (k := A) U).2 x
  induction g using Germ.inductionOn with
  | _ f => exact ⟨f, rfl⟩

private def chosenGerm (U : Ultrafilter ℕ) (a : kˣ → Dˣ) (x : (Ultra U k)ˣ) : (Ω U)ˣ :=
  germToUnit U D (Germ.map a ((germUnitEquiv U k).symm x))

private theorem chosenGerm_unitGerm (U : Ultrafilter ℕ) (a : kˣ → Dˣ) (f : ℕ → kˣ) :
    chosenGerm U a (unitGerm U f) = unitGerm U (a ∘ f) := by
  change germToUnit U D (Germ.map a ((germUnitEquiv U k).symm (germUnitEquiv U k f))) = _
  rw [MulEquiv.symm_apply_apply, Germ.map_coe]

/-- Coordinatewise rational classes identify units precisely up to a phase germ. -/
private def phaseClass (U : Ultrafilter ℕ) : Additive (Ω U)ˣ →+ Ultra U (VQ D) where
  toFun x := Germ.map (fun a : Dˣ ↦ ratCls (a : D)) ((germUnitEquiv U D).symm x.toMul)
  map_zero' := by
    change Germ.map _ ((germUnitEquiv U D).symm 1) = 0
    rw [map_one]
    exact Germ.coe_eq.2 (Eventually.of_forall fun _ ↦ ratCls_one)
  map_add' x y := by
    obtain ⟨f, hf⟩ := unitGerm_surjective U x.toMul
    obtain ⟨g, hg⟩ := unitGerm_surjective U y.toMul
    change Germ.map _ ((germUnitEquiv U D).symm (x.toMul * y.toMul)) =
      Germ.map _ ((germUnitEquiv U D).symm x.toMul) +
      Germ.map _ ((germUnitEquiv U D).symm y.toMul)
    rw [← hf, ← hg, map_mul]
    simp only [show ∀ f : ℕ → Dˣ,
      unitGerm U f = germUnitEquiv U D f from fun _ ↦ rfl, MulEquiv.symm_apply_apply]
    exact Germ.coe_eq.2 (Eventually.of_forall fun n ↦ ratCls_mul (f n).ne_zero (g n).ne_zero)

private theorem phaseClass_unitGerm (U : Ultrafilter ℕ) (f : ℕ → Dˣ) :
    phaseClass U (.ofMul (unitGerm U f)) = ((fun n ↦ ratCls (f n : D)) : Ultra U (VQ D)) := by
  change Germ.map _ ((germUnitEquiv U D).symm (germUnitEquiv U D f)) = _
  rw [MulEquiv.symm_apply_apply, Germ.map_coe]
  rfl

private theorem phaseClass_eq_zero_iff (U : Ultrafilter ℕ) (x : (Ω U)ˣ) :
    phaseClass U (.ofMul x) = 0 ↔ IsPhase U (x : Ω U) := by
  classical
  obtain ⟨f, rfl⟩ := unitGerm_surjective U x
  rw [phaseClass_unitGerm, germToUnit_coe, ← Germ.coe_zero, Germ.coe_eq]
  have ht (n : ℕ) : ratCls (f n : D) = 0 ↔ IsOfFinOrder (f n : D) := by
    rw [ratCls_eq_zero_iff (f n).ne_zero, isOfFinOrder_iff_pow_eq_one]
    simp only [Nat.pos_iff_ne_zero]
  constructor
  · intro h
    refine ⟨fun n ↦ if IsOfFinOrder (f n : D) then f n else 1, fun n ↦ ?_, Germ.coe_eq.2 ?_⟩
    · change IsOfFinOrder (if IsOfFinOrder (f n : D) then (f n : D) else 1)
      split_ifs with hn
      · exact hn
      · exact IsOfFinOrder.one
    · filter_upwards [h] with n hn
      exact ite_eq_left ((ht n).1 hn)
  · rintro ⟨g, hg, he⟩
    filter_upwards [Germ.coe_eq.1 he] with n hn
    exact (ht n).2 (hn ▸ hg n)

private theorem relativeClass_eq_of_phaseClass_eq (U : Ultrafilter ℕ) {x y : (Ω U)ˣ}
    (h : phaseClass U (.ofMul x) = phaseClass U (.ofMul y)) :
    (〚x〛 : V (H U) (Ω U)) = 〚y〛 := by
  have he : phaseClass U (.ofMul (x / y)) = 0 := by
    change phaseClass U (Additive.ofMul x - Additive.ofMul y) = 0
    rw [map_sub, h, sub_self]
  have hm := ground_le_H U ((phaseClass_eq_zero_iff U _).1 he).mem_ground
  have hz := cls_eq_zero_of_mem ((mem_constUnits_subfield (l := H U)).2 hm)
  rwa [cls_div, sub_eq_zero] at hz

private theorem chosenGerm_mul_class (U : Ultrafilter ℕ) (a : kˣ → Dˣ)
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k)))) (x y : (Ultra U k)ˣ) :
    phaseClass U (.ofMul (chosenGerm U a (x * y))) =
      phaseClass U (.ofMul (chosenGerm U a x)) + phaseClass U (.ofMul (chosenGerm U a y)) := by
  obtain ⟨f, rfl⟩ := unitGerm_surjective U x
  obtain ⟨g, rfl⟩ := unitGerm_surjective U y
  rw [← map_mul (germToUnit U k)]
  change phaseClass U (.ofMul (chosenGerm U a (unitGerm U (f * g)))) = _
  simp only [chosenGerm_unitGerm, phaseClass_unitGerm]
  refine Germ.coe_eq.2 (Eventually.of_forall fun n ↦ ?_)
  change ratCls (a (f n * g n) : D) = ratCls (a (f n) : D) + ratCls (a (g n) : D)
  rw [ha, ha, ha, Units.val_mul, ratCls_mul (f n).ne_zero (g n).ne_zero, map_add, map_add]

private theorem mem_H_of_isAlgebraic (U : Ultrafilter ℕ) (x : Ω U)
    (hx : IsAlgebraic (H U) x) : x ∈ H U := by
  let : Algebra (ground U) (H U) := Subfield.inclusion (ground_le_H U) |>.toAlgebra
  let : IsScalarTower (ground U) (H U) (Ω U) := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra.IsAlgebraic (ground U) (H U) :=
    ⟨fun z ↦ (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom (ground U) (H U) (Ω U))
      (IsScalarTower.toAlgHom (ground U) (H U) (Ω U)).injective).1
      (mem_H_iff.1 z.property)⟩
  exact mem_H_iff.2 (hx.restrictScalars (ground U))

private def diagonalInH (U : Ultrafilter ℕ) (i : l →+* D) : l →+* H U :=
  ((constHom U D).comp i).codRestrict (H U) (fun c ↦
    ground_le_H U (constants_le_ground U ⟨i c, rfl⟩))

private theorem eval₂_diagonal_pair (U : Ultrafilter ℕ) (i : l →+* D)
    (F : MvPolynomial (Fin 2) l) (f g : ℕ → D) :
    eval₂ ((constHom U D).comp i) ![(f : Ω U), (g : Ω U)] F =
      ((fun n ↦ eval₂ i ![f n, g n] F) : Ω U) := by
  rw [← eval₂_map]
  let v : Fin 2 → ℕ → D := ![f, g]
  have hv : (![(f : Ω U), (g : Ω U)] : Fin 2 → Ω U) =
      fun j ↦ (v j : Ω U) := by
    ext j
    fin_cases j <;> rfl
  rw [hv, eval₂_constHom_germ]
  refine Germ.coe_eq.2 (Eventually.of_forall fun n ↦ ?_)
  have h : (fun j ↦ v j n) = ![f n, g n] := by
    ext j
    fin_cases j <;> rfl
  change eval (fun j ↦ v j n) (MvPolynomial.map i F) = eval₂ i ![f n, g n] F
  rw [h, eval_map]

private theorem lift_phase_relation (U : Ultrafilter ℕ) (a : kˣ → Dˣ)
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k))))
    (F : MvPolynomial (Fin 2) l)
    (hF : ∀ x y : kˣ, (x : k) + y = 1 →
        ∃ u v : Dˣ, ratCls (u : D) = push i (α (ratCls (x : k))) ∧
          ratCls (v : D) = push i (α (ratCls (y : k))) ∧ eval₂ i ![(u : D), (v : D)] F = 0)
    (x y : (Ultra U k)ˣ) (hxy : (x : Ultra U k) + y = 1) :
    ∃ u v : (Ω U)ˣ, phaseClass U (.ofMul u) = phaseClass U (.ofMul (chosenGerm U a x)) ∧
      phaseClass U (.ofMul v) = phaseClass U (.ofMul (chosenGerm U a y)) ∧
      eval₂ ((constHom U D).comp i) ![(u : Ω U), (v : Ω U)] F = 0 := by
  classical
  obtain ⟨f, rfl⟩ := unitGerm_surjective U x
  obtain ⟨g, rfl⟩ := unitGerm_surjective U y
  rw [germToUnit_coe, germToUnit_coe] at hxy
  have he : ∀ᶠ n in (U : Filter ℕ), (f n : k) + g n = 1 := Germ.coe_eq.1 hxy
  have hrep (n : ℕ) : ∃ u v : Dˣ, ratCls (u : D) = ratCls (a (f n) : D) ∧
      ratCls (v : D) = ratCls (a (g n) : D) ∧
      ((f n : k) + g n = 1 → eval₂ i ![(u : D), (v : D)] F = 0) := by
    by_cases hn : (f n : k) + g n = 1
    · obtain ⟨u, v, hu, hv, huv⟩ := hF _ _ hn
      exact ⟨u, v, hu.trans (ha _).symm, hv.trans (ha _).symm, fun _ ↦ huv⟩
    · exact ⟨a (f n), a (g n), rfl, rfl, fun h ↦ (hn h).elim⟩
  choose u v hu hv huv using hrep
  refine ⟨unitGerm U u, unitGerm U v, ?_, ?_, ?_⟩
  · rw [chosenGerm_unitGerm, phaseClass_unitGerm, phaseClass_unitGerm]
    exact Germ.coe_eq.2 (Eventually.of_forall hu)
  · rw [chosenGerm_unitGerm, phaseClass_unitGerm, phaseClass_unitGerm]
    exact Germ.coe_eq.2 (Eventually.of_forall hv)
  · rw [germToUnit_coe, germToUnit_coe, eval₂_diagonal_pair]
    exact Germ.coe_eq.2 (he.mono huv)

private theorem mem_H_of_vertical_relation (U : Ultrafilter ℕ) (i : l →+* D)
    (F : MvPolynomial (Fin 2) l) (hF : ∀ z : D, ∃ w : D, eval₂ i ![z, w] F ≠ 0)
    {z w : Ω U} (hz : z ∈ H U) (hw : eval₂ ((constHom U D).comp i) ![z, w] F = 0) :
    w ∈ H U := by
  have hnonzero : ∃ v : Ω U, eval₂ ((constHom U D).comp i) ![z, v] F ≠ 0 := by
    induction z using Germ.inductionOn with
    | _ f =>
      choose v hv using fun n ↦ hF (f n)
      refine ⟨(v : Ω U), ?_⟩
      rw [eval₂_diagonal_pair]
      exact fun h ↦ (Germ.coe_eq.1 h).exists.elim fun n hn ↦ hv n hn
  let e : MvPolynomial (Fin 2) l →+* Polynomial (H U) :=
    eval₂Hom (Polynomial.C.comp (diagonalInH U i)) ![Polynomial.C ⟨z, hz⟩, Polynomial.X]
  have he (v : Ω U) : Polynomial.aeval v (e F) = eval₂ ((constHom U D).comp i) ![z, v] F := by
    have h : (Polynomial.aeval v).toRingHom.comp e =
        eval₂Hom ((constHom U D).comp i) ![z, v] := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [e, diagonalInH]
        rfl
      · intro j
        fin_cases j <;> simp [e]
        rfl
    exact RingHom.congr_fun h F
  refine mem_H_of_isAlgebraic U w ⟨e F, ?_, (he w).trans hw⟩
  obtain ⟨v, hv⟩ := hnonzero
  exact fun h ↦ hv (by rw [← he, h, map_zero])

private theorem chosenGerm_independence (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ cofinite) (a : kˣ → Dˣ)
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k)))) :
    ∃ x : Fin 2 → (Ultra U k)ˣ,
      VAlgIndep (H U) (fun j ↦ (〚chosenGerm U a (x j)〛 : V (H U) (Ω U))) := by
  obtain ⟨b, u, hb, hu⟩ := exists_nsmul_eq_cls (α.symm (ratCls (2 : l)))
  rw [← ratCls_units] at hu
  have hu' : ratCls (a u : D) = b • ratCls (2 : D) := by
    rw [ha, ← hu, map_nsmul, α.apply_symm_apply, map_nsmul, push_ratCls, map_ofNat]
  let two := Units.mk0 (2 : D) two_ne_zero
  let f : Fin 2 → ℕ → ℕ := ![fun n ↦ n, fun n ↦ n ^ 2]
  let x (j : Fin 2) := unitGerm U (fun n ↦ u ^ f j n)
  let y (j : Fin 2) := unitGerm U (fun n ↦ two ^ (b * f j n))
  have he (j : Fin 2) : phaseClass U (.ofMul (chosenGerm U a (x j))) =
      phaseClass U (.ofMul (y j)) := by
    simp only [x, y, chosenGerm_unitGerm, phaseClass_unitGerm]
    refine Germ.coe_eq.2 (Eventually.of_forall fun n ↦ ?_)
    change ratCls (a (u ^ f j n) : D) = ratCls ((2 : D) ^ (b * f j n))
    rw [ha, Units.val_pow_eq_pow_val, ratCls_pow, map_nsmul, map_nsmul, ← ha, hu',
      smul_smul, Nat.mul_comm (f j n) b, ratCls_pow]
  refine ⟨x, ?_⟩
  simp_rw [relativeClass_eq_of_phaseClass_eq U (he _)]
  apply VAlgIndep.cls_iff.2
  convert independent_scales U hU b hb using 1
  ext j
  fin_cases j <;> rfl

private theorem exists_kernel_subfield {S : Type*} [Field S]
    {A : Type*} [AddCommGroup A] (ψ : Additive Sˣ →+ A)
    (hconst : ∀ x : Sˣ, (x : S) = -1 → ψ (.ofMul x) = 0)
    (hcomplement : ∀ x y : Sˣ, (x : S) + y = 1 → ψ (.ofMul x) = 0 → ψ (.ofMul y) = 0) :
    ∃ E : Subfield S, ∀ z : S, z ∈ E ↔ ∀ x : Sˣ, (x : S) = z → ψ (.ofMul x) = 0 := by
  let P (z : S) : Prop := ∀ x : Sˣ, (x : S) = z → ψ (.ofMul x) = 0
  have hP (x : Sˣ) : P x ↔ ψ (.ofMul x) = 0 :=
    ⟨fun h ↦ h x rfl, fun h y he ↦ Units.ext he ▸ h⟩
  have hzero : P 0 := fun x hx ↦ (x.ne_zero hx).elim
  have hone : P 1 := (hP 1).2 (map_zero ψ)
  have hmul {z w : S} (hz : P z) (hw : P w) : P (z * w) := by
    by_cases hz₀ : z = 0
    · simpa [hz₀] using hzero
    by_cases hw₀ : w = 0
    · simpa [hw₀] using hzero
    change P ((Units.mk0 z hz₀ * Units.mk0 w hw₀ : Sˣ) : S)
    rw [hP]
    let u := Units.mk0 z hz₀
    let v := Units.mk0 w hw₀
    change ψ (Additive.ofMul u + Additive.ofMul v) = 0
    rw [map_add, hz u rfl, hw v rfl, add_zero]
  have hinv {z : S} (hz : P z) : P z⁻¹ := by
    by_cases hz₀ : z = 0
    · simpa [hz₀] using hzero
    change P (((Units.mk0 z hz₀)⁻¹ : Sˣ) : S)
    rw [hP]
    let u := Units.mk0 z hz₀
    change ψ (-Additive.ofMul u) = 0
    rw [map_neg, hz u rfl, neg_zero]
  have hsubone {z : S} (hz : P z) : P (1 - z) := by
    by_cases hz₀ : z = 0
    · simpa [hz₀] using hone
    by_cases hz₁ : 1 - z = 0
    · simpa only [hz₁] using hzero
    let x := Units.mk0 z hz₀
    let y := Units.mk0 (1 - z) hz₁
    change P (y : S)
    exact (hP y).2 (hcomplement x y (add_sub_cancel _ _) (hz x rfl))
  have hnegone : P (-1) := hconst
  have hsub {z w : S} (hz : P z) (hw : P w) : P (z - w) := by
    by_cases h : z = 0
    · simpa only [h, zero_sub, neg_one_mul] using hmul hnegone hw
    have he : z * (1 - w * z⁻¹) = z - w := by
      rw [mul_sub, mul_one, mul_left_comm, mul_inv_cancel₀ h, mul_one]
    exact he ▸ hmul hz (hsubone (hmul hw (hinv hz)))
  let E : Subfield S :=
    { carrier := {z | P z}
      zero_mem' := hzero
      one_mem' := hone
      mul_mem' := hmul
      add_mem' := fun {z w} hz hw ↦ by
        change P (z + w)
        simpa only [sub_neg_eq_add, neg_one_mul] using hsub hz (hmul hnegone hw)
      neg_mem' := fun {z} hz ↦ by
        change P (-z)
        simpa only [neg_one_mul] using hmul hnegone hz
      inv_mem' := fun z hz ↦ hinv (z := z) hz }
  exact ⟨E, fun _ ↦ Iff.rfl⟩

/-- Lemma 4 of `notes/rational-curves.md` (WP3). Applying Theorem A in the
ultrapower gives a field embedding with a signed rational scale and corrections in `H U`. -/
theorem phaseTheoremA [CharZero k] (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (h : PhaseRelation α i) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (a : kˣ → Dˣ) (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k)))) :
    ∃ (E : Subfield ((U : Filter ℕ).Germ k))
      (θ : (U : Filter ℕ).Germ k →+* Ω U) (p : ℤ) (q : ℕ), p ≠ 0 ∧ 0 < q ∧
      (∀ x, θ x ∈ H U ↔ x ∈ E) ∧
      (∃ x, x ∉ E) ∧ (PolynomialPair.constants U k ≤ E) ∧
      ∀ z : ℕ → kˣ,
        (((fun n ↦ (a (z n) : D)) : ℕ → D) : Ω U) ^ q /
          (θ (((fun n ↦ (z n : k)) : ℕ → k) : (U : Filter ℕ).Germ k)) ^ p ∈ H U := by
  classical
  obtain ⟨F, hF, hvert, hrel⟩ := h
  let S := Ultra U k
  let B := chosenGerm U a
  let ψ : Additive Sˣ →+ V (H U) (Ω U) :=
    { toFun := fun x ↦ 〚B x.toMul〛
      map_zero' := by
        change (〚B 1〛 : V (H U) (Ω U)) = 0
        rw [relativeClass_eq_of_phaseClass_eq U (y := 1), cls_one]
        have h := chosenGerm_mul_class U a α i ha 1 1
        rw [one_mul, left_eq_add] at h
        exact h.trans (map_zero (phaseClass U)).symm
      map_add' := fun x y ↦ by
        change (〚B (x.toMul * y.toMul)〛 : V (H U) (Ω U)) = 〚B x.toMul〛 + 〚B y.toMul〛
        rw [← cls_mul]
        apply relativeClass_eq_of_phaseClass_eq
        exact (chosenGerm_mul_class U a α i ha _ _).trans (map_add (phaseClass U) _ _).symm }
  let : IsRelAlgClosed (H U) (Ω U) := IsRelAlgClosed.of_subfield (mem_H_of_isAlgebraic U)
  have hψ (x : Sˣ) : ψ (.ofMul x) = 0 ↔ (B x : Ω U) ∈ H U := by
    change (〚B x〛 : V (H U) (Ω U)) = 0 ↔ _
    rw [V.cls_eq_zero_iff, mem_constUnits_subfield]
  have hconst (z : k) : ∀ x : Sˣ, (x : S) = constHom U k z → ψ (.ofMul x) = 0 := by
    intro x hx
    have hz : z ≠ 0 := fun h ↦ x.ne_zero (by rw [hx, h, map_zero])
    let u := Units.mk0 z hz
    have he : x = unitGerm U (fun _ ↦ u) := Units.ext hx
    rw [he, hψ, show B = chosenGerm U a from rfl, chosenGerm_unitGerm, germToUnit_coe]
    exact ground_le_H U (constants_le_ground U ⟨a u, rfl⟩)
  have hcomplement (x y : Sˣ) (hxy : (x : S) + y = 1)
      (hz : ψ (.ofMul x) = 0) : ψ (.ofMul y) = 0 := by
    rw [hψ]
    obtain ⟨u, v, hu, hv, huv⟩ :=
      lift_phase_relation U a α i ha F hrel x y hxy
    have hu' := relativeClass_eq_of_phaseClass_eq U hu
    have hv' := relativeClass_eq_of_phaseClass_eq U hv
    have hzu : (u : Ω U) ∈ H U := by
      rw [← mem_constUnits_subfield (a := u), ← V.cls_eq_zero_iff, hu']
      exact hz
    have hzv := mem_H_of_vertical_relation U i F hvert hzu huv
    rw [← mem_constUnits_subfield (a := B y), ← V.cls_eq_zero_iff, ← hv',
      V.cls_eq_zero_iff, mem_constUnits_subfield]
    exact hzv
  obtain ⟨E, hE⟩ := exists_kernel_subfield ψ (by simpa only [map_neg, map_one] using hconst (-1))
    hcomplement
  have A1 (x : Sˣ) : ψ (.ofMul x) = 0 ↔ (x : S) ∈ E :=
    (hE x).trans ⟨fun h ↦ h x rfl, fun h y he ↦ Units.ext he ▸ h⟩ |>.symm
  have A2 (x y : Sˣ) (hxy : (x : S) + y = 1) (_ : (x : S) ∉ E) :
      ¬ VAlgIndep (H U) ![ψ (.ofMul x), ψ (.ofMul y)] := by
    obtain ⟨u, v, hu, hv, huv⟩ := lift_phase_relation U a α i ha F hrel x y hxy
    have he : ![ψ (.ofMul x), ψ (.ofMul y)] =
        fun j ↦ (〚(![u, v] : Fin 2 → (Ω U)ˣ) j〛 : V (H U) (Ω U)) := by
      ext j
      fin_cases j
      · exact (relativeClass_eq_of_phaseClass_eq U hu).symm
      · exact (relativeClass_eq_of_phaseClass_eq U hv).symm
    rw [he, VAlgIndep.cls_iff, algebraicIndependent_iff]
    intro hind
    have hmap : MvPolynomial.map (diagonalInH U i) F = 0 := by
      apply hind
      rw [aeval_def, eval₂_map]
      have hv' : (fun j ↦ ((![u, v] : Fin 2 → (Ω U)ˣ) j : Ω U)) = ![(u : Ω U), (v : Ω U)] := by
        ext j
        fin_cases j <;> rfl
      rw [hv']
      exact huv
    exact hF (MvPolynomial.map_injective _ (diagonalInH U i).injective
      (hmap.trans (map_zero (MvPolynomial.map (diagonalInH U i))).symm))
  obtain ⟨x, hx⟩ := chosenGerm_independence U hU a α i ha
  have A3 : ∃ x : Fin 2 → Sˣ, VAlgIndep (H U) (fun j ↦ ψ (.ofMul (x j))) := ⟨x, hx⟩
  have hproper : ∃ z : S, z ∉ E := by
    exact ⟨x 0, fun h ↦
      have hm := (hψ _).1 ((A1 _).2 h)
      (VAlgIndep.cls_iff.1 hx).transcendental 0 (isAlgebraic_algebraMap (⟨_, hm⟩ : H U))⟩
  have A4 : ringChar (Ω U) ≠ 0 → ringChar S ≠ 0 := fun h ↦ (h (ringChar.eq_zero (R := Ω U))).elim
  obtain ⟨θ, r, hr, hθ, hclass⟩ :=
    (theoremA_perfect E (H U) (mem_H_of_isAlgebraic U) ψ A1 A2 A3 A4).2.2
  refine ⟨E, θ, r.num, r.den, Rat.num_ne_zero.2 hr, r.den_pos, hθ, hproper, ?_, ?_⟩
  · rintro _ ⟨z, rfl⟩
    exact (hE _).2 (hconst z)
  · intro z
    let x := unitGerm U z
    let y := Units.map θ.toMonoidHom x
    have hz : (〚B x ^ r.den / y ^ r.num〛 : V (H U) (Ω U)) = 0 := by
      have he : (〚B x〛 : V (H U) (Ω U)) = r • 〚y〛 := hclass x
      rw [cls_div, cls_pow, cls_zpow, he,
        ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ, smul_smul,
        Rat.den_mul_eq_num, sub_self]
    have hm := mem_constUnits_subfield.1 ((V.cls_eq_zero_iff _).1 hz)
    rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val] at hm
    change (chosenGerm U a (unitGerm U z) : Ω U) ^ r.den /
      (θ (unitGerm U z : S)) ^ r.num ∈ H U at hm
    simpa only [chosenGerm_unitGerm, germToUnit_coe, Function.comp_apply] using hm

/-- Lemma 5 of `notes/rational-curves.md` (WP3). The polynomial relation
forces the action on constants to be a field isomorphism times a nonzero rational scale. -/
theorem phaseConstants [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D) (h : PhaseRelation α i) :
    ∃ (σ : k ≃+* l) (s : ℚ), s ≠ 0 ∧ ∀ x : k, α (ratCls x) = s • ratCls (σ x) := by
  sorry

end

end MilnorAlgDep.Kronecker.RationalCurve
