module

public import MilnorAlgDep.Kronecker.Rational.PhaseScales
public import MilnorAlgDep.Kronecker.PolynomialPair.Descent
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

/-- The ultrapower of a type indexed by the natural numbers. -/
private abbrev Ultra (U : Ultrafilter ℕ) (A : Type*) := (U : Filter ℕ).Germ A

/-- Turn a sequence of units into a unit of the ultrapower. -/
private abbrev unitGerm {A : Type*} [Field A] (U : Ultrafilter ℕ) (f : ℕ → Aˣ) :
    (Ultra U A)ˣ :=
  germToUnit U A (f : Ultra U Aˣ)

/-- Every ultrapower unit has a representative consisting entirely of units. -/
private theorem unitGerm_surjective {A : Type*} [Field A] (U : Ultrafilter ℕ) :
    Function.Surjective (unitGerm (A := A) U) := by
  intro x
  obtain ⟨g, rfl⟩ := (germToUnit_bijective (k := A) U).2 x
  induction g using Germ.inductionOn with
  | _ f => exact ⟨f, rfl⟩

/-- Apply the chosen representatives to a germ of source units. -/
private def chosenGerm (U : Ultrafilter ℕ) (a : kˣ → Dˣ) (x : (Ultra U k)ˣ) : (Ω U)ˣ :=
  germToUnit U D (Germ.map a ((germUnitEquiv U k).symm x))

/-- On a unit sequence, the choice of representatives acts coordinatewise. -/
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

/-- The class of a unit sequence is the germ of its coordinate classes. -/
private theorem phaseClass_unitGerm (U : Ultrafilter ℕ) (f : ℕ → Dˣ) :
    phaseClass U (.ofMul (unitGerm U f)) = ((fun n ↦ ratCls (f n : D)) : Ultra U (VQ D)) := by
  change Germ.map _ ((germUnitEquiv U D).symm (germUnitEquiv U D f)) = _
  rw [MulEquiv.symm_apply_apply, Germ.map_coe]
  rfl

/-- The coordinate class vanishes precisely when the germ is a phase. -/
private theorem phaseClass_eq_zero_iff (U : Ultrafilter ℕ) (x : (Ω U)ˣ) :
    phaseClass U (.ofMul x) = 0 ↔ IsPhase U (x : Ω U) := by
  obtain ⟨f, rfl⟩ := unitGerm_surjective U x
  rw [phaseClass_unitGerm, germToUnit_coe, ← Germ.coe_zero, Germ.coe_eq, isPhase_coe_iff]
  refine Filter.eventually_congr (Eventually.of_forall fun n ↦ ?_)
  change ratCls (f n : D) = 0 ↔ IsOfFinOrder (f n : D)
  rw [ratCls_eq_zero_iff (f n).ne_zero, isOfFinOrder_iff_pow_eq_one]
  simp only [Nat.pos_iff_ne_zero]

/-- Equal coordinate classes give equal classes relative to the phase field. -/
private theorem relativeClass_eq_of_phaseClass_eq (U : Ultrafilter ℕ) {x y : (Ω U)ˣ}
    (h : phaseClass U (.ofMul x) = phaseClass U (.ofMul y)) :
    (〚x〛 : V (H U) (Ω U)) = 〚y〛 := by
  have he : phaseClass U (.ofMul (x / y)) = 0 := by
    change phaseClass U (Additive.ofMul x - Additive.ofMul y) = 0
    rw [map_sub, h, sub_self]
  have hm := ground_le_H U ((phaseClass_eq_zero_iff U _).1 he).mem_ground
  have hz := cls_eq_zero_of_mem ((mem_constUnits_subfield (l := H U)).2 hm)
  rwa [cls_div, sub_eq_zero] at hz

/-- The chosen germ representatives are multiplicative up to phases. -/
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

/-- The phase field is relatively algebraically closed in the target ultrapower. -/
private instance (U : Ultrafilter ℕ) : IsRelAlgClosed (H U) (Ω U) :=
  IsRelAlgClosed.of_subfield fun _ ↦ mem_H_of_isAlgebraic

/-- Two units with the same coordinate classes agree on membership in the phase field. -/
private theorem phaseClass_mem_H_iff (U : Ultrafilter ℕ) {x y : (Ω U)ˣ}
    (h : phaseClass U (.ofMul x) = phaseClass U (.ofMul y)) :
    (x : Ω U) ∈ H U ↔ (y : Ω U) ∈ H U := by
  rw [← mem_constUnits_subfield (a := x), ← mem_constUnits_subfield (a := y),
    ← V.cls_eq_zero_iff x, ← V.cls_eq_zero_iff y, relativeClass_eq_of_phaseClass_eq U h]

/-- Embed the coefficient field diagonally into the phase field. -/
private def diagonalInH (U : Ultrafilter ℕ) (i : l →+* D) : l →+* H U :=
  ((constHom U D).comp i).codRestrict (H U) (fun c ↦
    ground_le_H U (constants_le_ground U ⟨i c, rfl⟩))

/-- Polynomial evaluation with diagonal coefficients acts coordinatewise on germs. -/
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

/-- Every sum-one pair of ultrapower units has representatives satisfying the relation. -/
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

/-- If the first coordinate of the relation lies in the phase field, so does the second. -/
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
  refine mem_H_of_isAlgebraic ⟨e F, ?_, (he w).trans hw⟩
  obtain ⟨v, hv⟩ := hnonzero
  exact fun h ↦ hv (by rw [← he, h, map_zero])

/-- Powers of one source unit produce two independent relative classes. -/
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

/-- The kernel together with zero forms a subfield when it is closed under complements. -/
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
theorem phaseTheoremA (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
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
    have hzu := (phaseClass_mem_H_iff U hu).2 ((hψ x).1 hz)
    exact (phaseClass_mem_H_iff U hv).1 (mem_H_of_vertical_relation U i F hvert hzu huv)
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
    (theoremA_perfect E (H U) (fun _ ↦ mem_H_of_isAlgebraic) ψ A1 A2 A3 A4).2.2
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

/-- The multiplicative correction left after comparing the powers of the two maps. -/
private def correction (U : Ultrafilter ℕ) (a : kˣ → Dˣ) (θ : Ultra U k →+* Ω U)
    (p : ℤ) (q : ℕ) (x : (Ultra U k)ˣ) : (Ω U)ˣ :=
  chosenGerm U a x ^ q / Units.map θ.toMonoidHom x ^ p

/-- Express the correction as a quotient in the target field. -/
private theorem coe_correction (U : Ultrafilter ℕ) (a : kˣ → Dˣ) (θ : Ultra U k →+* Ω U)
    (p : ℤ) (q : ℕ) (x : (Ultra U k)ˣ) :
    (correction U a θ p q x : Ω U) =
      (chosenGerm U a x : Ω U) ^ q / θ (x : Ultra U k) ^ p := by
  unfold correction
  rw [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
  rfl

/-- The correction is multiplicative modulo phases. -/
private theorem correction_class_mul (U : Ultrafilter ℕ) (a : kˣ → Dˣ)
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k))))
    (θ : Ultra U k →+* Ω U) (p : ℤ) (q : ℕ) (x y : (Ultra U k)ˣ) :
    phaseClass U (.ofMul (correction U a θ p q (x * y))) =
      phaseClass U (.ofMul (correction U a θ p q x)) +
        phaseClass U (.ofMul (correction U a θ p q y)) := by
  let f := phaseClass U
  let T := Units.map θ.toMonoidHom
  have h (u v : (Ω U)ˣ) :
      f (.ofMul (u ^ q / v ^ p)) = q • f (.ofMul u) - p • f (.ofMul v) := by
    change f (q • Additive.ofMul u - p • Additive.ofMul v) = _
    rw [map_sub, map_nsmul, map_zsmul]
  change f (.ofMul (chosenGerm U a (x * y) ^ q / T (x * y) ^ p)) =
    f (.ofMul (chosenGerm U a x ^ q / T x ^ p)) + f (.ofMul (chosenGerm U a y ^ q / T y ^ p))
  rw [h, h, h, chosenGerm_mul_class U a α i ha, map_mul]
  change q • (_ + _) - p • f (Additive.ofMul (T x) + Additive.ofMul (T y)) = _
  rw [map_add, smul_add, smul_add]
  abel

/-- Outside the kernel field the corrections have only finitely many classes. -/
private theorem exists_finite_correction_classes (U : Ultrafilter ℕ) (a : kˣ → Dˣ)
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k)))) (h : PhaseRelation α i)
    (E : Subfield (Ultra U k)) (θ : Ultra U k →+* Ω U) (p : ℤ) (q : ℕ)
    (hp : p ≠ 0) (hq : 0 < q) (hθ : ∀ x, θ x ∈ H U ↔ x ∈ E)
    (hC : ∀ x, (correction U a θ p q x : Ω U) ∈ H U) :
    ∃ S : Set (Ultra U (VQ D)), S.Finite ∧ ∀ x : (Ultra U k)ˣ, (x : Ultra U k) ∉ E →
      phaseClass U (.ofMul (correction U a θ p q x)) ∈ S := by
  classical
  obtain ⟨F, hF, _, hrel⟩ := h
  obtain ⟨G, hG, hpow⟩ := exists_relation_pow F hF q hq
  let c := (H U).subtype
  let G' := MvPolynomial.map (diagonalInH U i) G
  have hG' : G' ≠ 0 :=
    fun he ↦ hG (MvPolynomial.map_injective _ (diagonalInH U i).injective
      (he.trans (map_zero (MvPolynomial.map (diagonalInH U i))).symm))
  obtain ⟨S, hS, hscale⟩ := exists_finite_zpow_scalings c G' hG' p hp
  let asUnit (s : H U) : (Ω U)ˣ :=
    if hs : (s : Ω U) ≠ 0 then Units.mk0 (s : Ω U) hs else 1
  let cl (s : H U) := phaseClass U (.ofMul (asUnit s))
  refine ⟨cl '' S, hS.image _, fun x hx ↦ ?_⟩
  -- Use the complement as the parameter, so the finite set bounds the correction at x.
  have hy₀ : 1 - (x : Ultra U k) ≠ 0 := fun he ↦ hx ((sub_eq_zero.1 he) ▸ E.one_mem)
  let y := Units.mk0 (1 - (x : Ultra U k)) hy₀
  have hy : (y : Ultra U k) ∉ E := fun he ↦ hx (by
    simpa [y] using E.sub_mem E.one_mem he)
  let t := θ (y : Ultra U k)
  have ht : ¬ IsAlgebraic c.fieldRange t := by
    rw [show c.fieldRange = H U from Subfield.fieldRange_subtype _]
    exact fun he ↦ hy ((hθ _).1 (mem_H_of_isAlgebraic he))
  have htx : 1 - t = θ (x : Ultra U k) := by simp [t, y]
  obtain ⟨u, v, hu, hv, huv⟩ :=
    lift_phase_relation U a α i ha F hrel y x (sub_add_cancel _ _)
  let T := Units.map θ.toMonoidHom
  let a' := u ^ q / T y ^ p
  let b' := v ^ q / T x ^ p
  have hphase {w : (Ultra U k)ˣ} {z : (Ω U)ˣ}
      (hz : phaseClass U (.ofMul z) = phaseClass U (.ofMul (chosenGerm U a w))) :
      phaseClass U (.ofMul (z ^ q / T w ^ p)) = phaseClass U (.ofMul (correction U a θ p q w)) := by
    change phaseClass U (q • Additive.ofMul z - p • Additive.ofMul (T w)) =
      phaseClass U (q • Additive.ofMul (chosenGerm U a w) - p • Additive.ofMul (T w))
    simp only [map_sub, map_nsmul, hz]
  let A : H U := ⟨a', (phaseClass_mem_H_iff U (hphase hu)).2 (hC y)⟩
  let B : H U := ⟨b', (phaseClass_mem_H_iff U (hphase hv)).2 (hC x)⟩
  have hA : A ≠ 0 := fun h ↦ a'.ne_zero (congrArg Subtype.val h)
  have hB : B ≠ 0 := fun h ↦ b'.ne_zero (congrArg Subtype.val h)
  have haeval : (u : Ω U) ^ q = c A * t ^ p := by
    rw [show c A = (a' : Ω U) from rfl]
    simp only [a', Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
    exact (div_mul_cancel₀ _ (zpow_ne_zero _ (T y).ne_zero)).symm
  have hbeval : (v : Ω U) ^ q = c B * (1 - t) ^ p := by
    rw [htx, show c B = (b' : Ω U) from rfl]
    simp only [b', Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val]
    exact (div_mul_cancel₀ _ (zpow_ne_zero _ (T x).ne_zero)).symm
  have hpair : (fun j ↦ (![↑u, ↑v] : Fin 2 → Ω U) j ^ q) =
      ![c A * t ^ p, c B * (1 - t) ^ p] := by
    ext j
    fin_cases j
    · exact haeval
    · exact hbeval
  have hp' := hpow ((constHom U D).comp i) ![(u : Ω U), (v : Ω U)] huv
  rw [hpair] at hp'
  have hscale' := hscale A B t ht hA hB (by rwa [show G' = _ from rfl, eval₂_map])
  refine ⟨B, hscale', ?_⟩
  have hBunit : asUnit B = b' := by
    apply Units.ext
    change (↑(if hs : (b' : Ω U) ≠ 0 then Units.mk0 (b' : Ω U) hs else 1) : Ω U) = b'
    rw [dite_eq_left b'.ne_zero]
    rfl
  change phaseClass U (.ofMul (asUnit B)) = _
  rw [hBunit, hphase hv]

/-- Finiteness on a multiplicative orbit forces the correction class to vanish on the kernel. -/
private theorem correction_class_eq_zero_of_finite (U : Ultrafilter ℕ) (a : kˣ → Dˣ)
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D)
    (ha : ∀ x, ratCls (a x : D) = push i (α (ratCls (x : k))))
    (E : Subfield (Ultra U k)) (hE : ∃ x, x ∉ E)
    (θ : Ultra U k →+* Ω U) (p : ℤ) (q : ℕ) {S : Set (Ultra U (VQ D))} (hS : S.Finite)
    (hC : ∀ x : (Ultra U k)ˣ, (x : Ultra U k) ∉ E →
      phaseClass U (.ofMul (correction U a θ p q x)) ∈ S)
    (c : (Ultra U k)ˣ) (hc : (c : Ultra U k) ∈ E) :
    phaseClass U (.ofMul (correction U a θ p q c)) = 0 := by
  obtain ⟨z, hz⟩ := hE
  let x := Units.mk0 z (fun h ↦ hz (h ▸ E.zero_mem))
  let f (w : (Ultra U k)ˣ) := phaseClass U (.ofMul (correction U a θ p q w))
  have hmul : ∀ u v, f (u * v) = f u + f v := correction_class_mul U a α i ha θ p q
  have hpow (n : ℕ) : f (c ^ n) = n • f c := by
    induction n with
    | zero =>
      have he := hmul 1 1
      rw [one_mul, left_eq_add] at he
      simpa using he
    | succ n hn => rw [pow_succ, hmul, hn, succ_nsmul]
  -- The translates by powers of c all lie outside E.
  have hmem (n : ℕ) : f (c ^ n * x) ∈ S := by
    apply hC
    intro h
    have he := E.div_mem h (E.pow_mem hc n)
    rw [Units.val_mul, Units.val_pow_eq_pow_val, mul_div_cancel_left₀ _ (pow_ne_zero _ c.ne_zero)]
      at he
    exact hz he
  change f c = 0
  by_contra hn
  apply (Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ f (c ^ n * x)) ?_ hmem) hS
  intro m n h
  change f (c ^ m * x) = f (c ^ n * x) at h
  rw [hmul, hmul, hpow, hpow, add_left_inj, ← Nat.cast_smul_eq_nsmul ℚ,
    ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact Nat.cast_injective (R := ℚ) (smul_left_injective ℚ hn h)

/-- A class in the image of a field map has a positive power representative in its range. -/
private theorem exists_pow_mem_of_class {A B : Type*} [Field A] [Field B]
    (i : A →+* B) {x : B} (hx : x ≠ 0) {v : VQ A} (h : ratCls x = push i v) :
    ∃ n : ℕ, n ≠ 0 ∧ x ^ n ∈ i.fieldRange := by
  obtain ⟨n, b, hn, hb⟩ := exists_nsmul_eq_cls v
  rw [← ratCls_units] at hb
  have he : ratCls (x ^ n) = ratCls (i (b : A)) := by
    rw [ratCls_pow, h, ← map_nsmul, hb, push_ratCls]
  obtain ⟨ζ, ⟨m, hm, hζ⟩, hprod⟩ :=
    (ratCls_eq_ratCls_iff (pow_ne_zero _ hx) ((map_ne_zero i).2 b.ne_zero)).1 he
  refine ⟨n * m, mul_ne_zero hn.ne' hm, ?_⟩
  rw [pow_mul, hprod, mul_pow, hζ, one_mul, ← map_pow]
  exact i.mem_fieldRange_self _

/-- An algebraic number belongs to a subfield if all its nonzero integer translates
have some positive power in the subfield. -/
private theorem mem_subfield_of_shift_powers (E : Subfield D) (z : D)
    (h : ∀ j : ℕ, z + j ≠ 0 → ∃ n : ℕ, n ≠ 0 ∧ (z + j) ^ n ∈ E) : z ∈ E := by
  by_contra hz
  have hn : z ∉ (algebraMap E D).range := by
    rintro ⟨x, hx⟩
    exact hz (hx ▸ x.property)
  have hshift (j : ℕ) : z + j ≠ 0 := by
    intro he
    have he' : z = -(j : D) := eq_neg_of_add_eq_zero_left he
    exact hz (he' ▸ E.neg_mem (natCast_mem E j))
  have hint : IsIntegral E z :=
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).tower_top E).isIntegral
  obtain ⟨z₁, z₂, hne, hconj⟩ := Kaplansky.exists_two_conjugates hint hn
  apply Kaplansky.false_of_charZero hne
  intro j
  obtain ⟨n, hn', hpow⟩ := h j (hshift j)
  let b : E := ⟨_, hpow⟩
  have hroot : Polynomial.aeval z ((Polynomial.X + Polynomial.C (j : E)) ^ n -
      Polynomial.C b) = 0 := by
    simp only [map_sub, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_natCast]
    exact sub_self _
  obtain ⟨h₁, h₂⟩ := hconj _ hroot
  simp only [map_sub, map_pow, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_natCast]
    at h₁ h₂
  exact ⟨n, hn', (sub_eq_zero.1 h₂).trans (sub_eq_zero.1 h₁).symm⟩

/-- Lemma 5 of `notes/rational-curves.md` (WP3). The polynomial relation
forces the action on constants to be a field isomorphism times a nonzero rational scale. -/
theorem phaseConstants [CharZero k] [Algebra.IsAlgebraic ℚ k]
    (α : VQ k ≃ₗ[ℚ] VQ l) (i : l →+* D) (h : PhaseRelation α i) :
    ∃ (σ : k ≃+* l) (s : ℚ), s ≠ 0 ∧ ∀ x : k, α (ratCls x) = s • ratCls (σ x) := by
  classical
  have hrep (x : kˣ) : ∃ y : Dˣ, ratCls (y : D) = push i (α (ratCls (x : k))) := by
    obtain ⟨n, v, hn, hv⟩ := exists_nsmul_eq_cls (push i (α (ratCls (x : k))))
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (v : D) hn
    have hy₀ : y ≠ 0 := fun h ↦ v.ne_zero (by rw [← hy, h, zero_pow hn.ne'])
    refine ⟨Units.mk0 y hy₀, ?_⟩
    have he : n • ratCls y = n • push i (α (ratCls (x : k))) := by
      rw [← ratCls_pow, hy, hv, ratCls_units]
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at he
    exact smul_right_injective (VQ D) (Nat.cast_ne_zero.2 hn.ne' : (n : ℚ) ≠ 0) he
  choose a ha using hrep
  let U := Filter.hyperfilter ℕ
  let S := Ultra U k
  obtain ⟨E, θ, p, q, hp, hq, hθ, hE, hconst, hC⟩ :=
    phaseTheoremA α i h U Filter.hyperfilter_le_cofinite a ha
  have hmem (x : Sˣ) : (correction U a θ p q x : Ω U) ∈ H U := by
    obtain ⟨z, rfl⟩ := unitGerm_surjective U x
    rw [coe_correction, chosenGerm_unitGerm, germToUnit_coe, germToUnit_coe]
    exact hC z
  obtain ⟨W, hW, hWmem⟩ := exists_finite_correction_classes U a α i ha h E θ p q hp hq hθ hmem
  -- Restrict the ultrapower embedding to the diagonal source.
  let θ₀ := θ.comp (constHom U k)
  have hdiag (z : k) : θ₀ z ∈ constants U D := by
    apply mem_constants_of_isAlgebraic U
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) z).ringHom_of_comp_eq
      (algebraMap ℚ (constants U D)) θ₀ (algebraMap ℚ (constants U D)).injective
      (RingHom.ext fun r ↦ by simp)
  let δ : k →+* D :=
    (constHom U D).rangeRestrictFieldEquiv.symm.toRingHom.comp (θ₀.codRestrict _ hdiag)
  have hδ (z : k) : constHom U D (δ z) = θ (constHom U k z) :=
    (constHom U D).rangeRestrictFieldEquiv_apply_symm_apply ⟨θ₀ z, hdiag z⟩
  have hqn : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hq.ne'
  let s : ℚ := (p : ℚ) / q
  have hs : s ≠ 0 := div_ne_zero (Int.cast_ne_zero.2 hp) hqn
  have hclass (z : k) : push i (α (ratCls z)) = s • ratCls (δ z) := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp
    let u := Units.mk0 z hz
    let x := unitGerm U (fun _ ↦ u)
    have hx : (x : S) ∈ E := hconst ⟨z, rfl⟩
    have hphase := (phaseClass_eq_zero_iff U _).1
      (correction_class_eq_zero_of_finite U a α i ha E hE θ p q hW hWmem x hx)
    let d := (a u : D) ^ q / (δ z) ^ p
    have hd : (correction U a θ p q x : Ω U) = constHom U D d := by
      rw [coe_correction, show x = unitGerm U (fun _ ↦ u) from rfl, chosenGerm_unitGerm]
      simp only [d, map_div₀, map_pow, map_zpow₀, hδ]
      rfl
    have hd' : IsOfFinOrder d := (isPhase_constHom_iff U d).1 (hd ▸ hphase)
    have hδz := (map_ne_zero δ).2 hz
    have hzero := (ratCls_eq_zero_iff (div_ne_zero (pow_ne_zero _ (a u).ne_zero)
      (zpow_ne_zero _ hδz))).2 (by
        simpa only [Nat.pos_iff_ne_zero] using isOfFinOrder_iff_pow_eq_one.1 hd')
    change ratCls d = 0 at hzero
    rw [show d = _ from rfl, ratCls_div (pow_ne_zero _ (a u).ne_zero) (zpow_ne_zero _ hδz),
      ratCls_pow, ratCls_zpow hδz, ha, sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ] at hzero
    change (q : ℚ) • push i (α (ratCls z)) = (p : ℚ) • ratCls (δ z) at hzero
    calc push i (α (ratCls z)) = (q : ℚ)⁻¹ • ((q : ℚ) • push i (α (ratCls z))) :=
          (inv_smul_smul₀ hqn _).symm
      _ = s • ratCls (δ z) := by rw [hzero, smul_smul, mul_comm, ← div_eq_mul_inv]
  -- The rational class identity puts a positive power of every nonzero shift in i(l).
  have hδmem (z : k) : δ z ∈ i.fieldRange := by
    apply mem_subfield_of_shift_powers
    intro j hj
    have he : ratCls (δ z + j) = push i (s⁻¹ • α (ratCls (z + j))) := by
      rw [map_smul, hclass, inv_smul_smul₀ hs, map_add, map_natCast]
    exact exists_pow_mem_of_class i hj he
  let σ : k →+* l := i.rangeRestrictFieldEquiv.symm.toRingHom.comp (δ.codRestrict _ hδmem)
  have hσ (z : k) : i (σ z) = δ z :=
    i.rangeRestrictFieldEquiv_apply_symm_apply ⟨δ z, hδmem z⟩
  have hσclass (z : k) : α (ratCls z) = s • ratCls (σ z) := by
    apply push_injective i
    rw [hclass, map_smul, push_ratCls, hσ]
  let : CharZero l :=
    ⟨fun m n h ↦ Nat.cast_injective (R := D) (by simpa only [map_natCast] using congrArg i h)⟩
  have hsurj : Function.Surjective σ := by
    have htop : σ.fieldRange = ⊤ := by
      apply subfield_eq_top_of_forall_pow_mem
      intro y hy
      obtain ⟨n, u, hn, hu⟩ := exists_nsmul_eq_cls (α.symm (s • ratCls y))
      rw [← ratCls_units] at hu
      have he : n • (s • ratCls y) = s • ratCls (σ (u : k)) := by
        rw [← hσclass, ← hu, map_nsmul, α.apply_symm_apply]
      have he' : ratCls (y ^ n) = push σ (ratCls (u : k)) := by
        rw [ratCls_pow, push_ratCls]
        apply smul_right_injective (VQ l) hs
        simpa only [smul_comm s n] using he
      obtain ⟨m, hm, hpow⟩ := exists_pow_mem_of_class σ (pow_ne_zero n hy) he'
      exact ⟨n * m, mul_ne_zero hn.ne' hm, by rwa [pow_mul]⟩
    exact fun y ↦ RingHom.mem_fieldRange.1 (htop.symm ▸ Subfield.mem_top y)
  exact ⟨RingEquiv.ofBijective σ ⟨σ.injective, hsurj⟩, s, hs, hσclass⟩

end

end MilnorAlgDep.Kronecker.RationalCurve
