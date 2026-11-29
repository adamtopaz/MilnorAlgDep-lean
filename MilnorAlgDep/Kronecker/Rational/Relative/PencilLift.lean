module

public import MilnorAlgDep.Kronecker.Rational.Relative.Specialization
public import MilnorAlgDep.Kronecker.Rational.Relative.PowerPair
public import MilnorAlgDep.Kronecker.Rational.PhaseRelation

/-!
# Lifting and translating pencils

The coherent pencil lifts in Parts B6–B9 of `notes/relative-general.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalRelative

variable {k l : Type*} [Field k] [Field l]
variable {K L : Type*} [Field K] [Field L]

namespace PencilLiftProof

open Filter MvPolynomial
open RationalGeneral (Point κ Over value)
open RationalGeneral.PhaseRelationProof (complement_fibre value_ne_zero)
open RationalCurve (eq_of_scaled_complements)
open SpecializationProof (cl_units)

-- TODO(move): These class formulas specialize to the absolute formulas for ratCls.
private theorem cl_map {F F' : Type*} [Field F] [Field F']
    {H : Subgroup Fˣ} {H' : Subgroup F'ˣ} (f : F →+* F')
    (h : H ≤ H'.comap (Units.map (f : F →* F'))) (x : F) :
    VOf.mapRingHom f h (cl H x) = cl H' (f x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [cl]
  let u := Units.mk0 x hx
  change VOf.mapRingHom f h (cl H (u : F)) = cl H' (Units.map (f : F →* F') u : F')
  rw [cl_units, cl_units, VOf.mapRingHom_cls]

private theorem basePush_cl {F A : Type*} [Field F] [Field A] [Algebra F A]
    (H : Subgroup Fˣ) (x : F) :
    basePush H A (cl H x) = cl (inField A H) (algebraMap F A x) :=
  cl_map _ _ x

private theorem cl_pow {F : Type*} [Field F] (H : Subgroup Fˣ) {x : F} (hx : x ≠ 0) (m : ℕ) :
    cl H (x ^ m) = m • cl H x := by
  let u := Units.mk0 x hx
  change cl H (↑(u ^ m : Fˣ) : F) = m • cl H (u : F)
  rw [cl_units, cl_units, VOf.cls_pow]

private theorem cl_mul {F : Type*} [Field F] (H : Subgroup Fˣ) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) :
    cl H (x * y) = cl H x + cl H y := by
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  change cl H (↑(u * v : Fˣ) : F) = cl H (u : F) + cl H (v : F)
  simp only [cl_units, VOf.cls_mul]

-- TODO(move): The absolute powers-of-two lemma is the case p = 2.
/-- Natural powers of an integer greater than one give distinct base values. -/
private theorem nat_pow_injective (A : Type*) [Field A] [CharZero A] {p : ℕ} (hp : 1 < p) :
    Function.Injective fun n : ℕ ↦ (p : A) ^ n := by
  intro m n h
  apply pow_right_injective₀ (Nat.zero_lt_of_lt hp) (ne_of_gt hp)
  exact Nat.cast_injective (by simpa only [Nat.cast_pow] using h :
    ((p ^ m : ℕ) : A) = ((p ^ n : ℕ) : A))

-- TODO(move): Share these auxiliary lemmas with the absolute pencil lift.
/-- An injective sequence eventually avoids any fixed value along a cofinite ultrafilter. -/
private theorem eventually_ne_of_injective {A : Type*} {e : ℕ → A} (he : Function.Injective e)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (a : A) :
    ∀ᶠ n in (U : Filter ℕ), e n ≠ a := by
  exact hU (eventually_cofinite.mpr
    (((Set.finite_singleton a).preimage he.injOn).subset fun _ hn ↦ by simpa using hn))

/-- Write a positive rational scale as a ratio of positive naturals. -/
private theorem exists_nat_scale {s : ℚ} (hs : 0 < s) :
    ∃ N m : ℕ, 0 < N ∧ 0 < m ∧ (m : ℚ) = N * s := by
  have hn : 0 < s.num := Rat.num_pos.mpr hs
  refine ⟨s.den, s.num.toNat, s.pos, by omega, ?_⟩
  rw [Rat.den_mul_eq_num]
  exact_mod_cast Int.toNat_of_nonneg hn.le

/-- Clearing the denominator turns a rational scalar action into a natural multiple. -/
private theorem nsmul_eq_of_scale {V : Type*} [AddCommGroup V] [Module ℚ V]
    {N m : ℕ} {s : ℚ} (hscale : (m : ℚ) = N * s) (v : V) :
    N • (s • v) = m • v := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← hscale, Nat.cast_smul_eq_nsmul]

-- TODO(move): The absolute representative lemma is the case H = ⊥.
/-- Clear the same positive denominator for two rational unit classes. -/
private theorem exists_pair_representatives {F : Type*} [Field F] {H : Subgroup Fˣ}
    (v w : VOf H) :
    ∃ (N : ℕ) (g h : Fˣ), 0 < N ∧ cl H (g : F) = N • v ∧ cl H (h : F) = N • w := by
  obtain ⟨m, g, hm, hg⟩ := VOf.exists_nsmul_eq_cls v
  obtain ⟨n, h, hn, hh⟩ := VOf.exists_nsmul_eq_cls w
  refine ⟨m * n, g ^ n, h ^ m, Nat.mul_pos hm hn, ?_, ?_⟩
  · rw [cl_units, VOf.cls_pow, ← hg, smul_smul, Nat.mul_comm n m]
  · rw [cl_units, VOf.cls_pow, ← hh, smul_smul]

-- TODO(move): This polynomial boundary calculation also serves the absolute pencil lift.
/-- Removing common powers of the first coordinate gives a nonzero boundary equation
for the second multiplier. -/
private theorem boundary_root {A B : Type*} [Field A] [Field B] (c : A →+* B)
    (S : Subfield B) (hc : ∀ a, c a ∈ S) {a b t : B} (ha : a ∈ S) (hb : b ∈ S)
    (ha₀ : a ≠ 0) (ht : Transcendental S t) {m : ℕ} (hm : 0 < m)
    {F : MvPolynomial (Fin 2) A} (hF : F ≠ 0)
    (hrel : eval₂ c ![a * t ^ m, b * (1 - t) ^ m] F = 0) :
    ∃ p : Polynomial A, p ≠ 0 ∧ p.eval₂ c b = 0 := by
  let E := finSuccEquiv A 1
  let Q := E F
  let P := Q /ₘ Polynomial.X ^ Q.rootMultiplicity 0
  let F' := E.symm P
  have hQ : Q ≠ 0 := fun h ↦ hF (E.injective (h.trans (map_zero E).symm))
  have hP : eval₂ c ![a * t ^ m, b * (1 - t) ^ m] F' = 0 := by
    rw [← PolynomialPair.eval₂_pair_finSucc] at hrel ⊢
    have hfactor : Q = Polynomial.X ^ Q.rootMultiplicity 0 * P :=
      by simpa [P] using (Q.pow_mul_divByMonic_rootMultiplicity_eq 0).symm
    change Polynomial.eval₂ _ _ Q = 0 at hrel
    rw [hfactor, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X] at hrel
    have hx : a * t ^ m ≠ 0 := mul_ne_zero ha₀ (pow_ne_zero _ ht.ne_zero)
    simpa only [F', E, AlgEquiv.apply_symm_apply] using
      (mul_eq_zero.mp hrel).resolve_left (pow_ne_zero _ hx)
  let d := c.codRestrict S hc
  let a' : S := ⟨a, ha⟩
  let b' : S := ⟨b, hb⟩
  have ha' : algebraMap S B a' = a := rfl
  have hb' : algebraMap S B b' = b := rfl
  let Z : Polynomial S := Polynomial.X
  let p₀ := eval₂ (Polynomial.C.comp d)
    ![Polynomial.C a' * Z ^ m, Polynomial.C b' * (1 - Z) ^ m] F'
  have h_eval (z : B) : Polynomial.aeval z p₀ = eval₂ c ![a * z ^ m, b * (1 - z) ^ m] F' := by
    rw [show p₀ = _ from rfl, ← coe_eval₂Hom, ← AlgHom.coe_toRingHom, eval₂_comp_left]
    congr 1
    · ext x
      simp [d, Polynomial.aeval_C]
      rfl
    · ext j
      fin_cases j <;> simp [Z, ha', hb']
  have hp₀ : p₀ = 0 := by
    by_contra hn
    exact ht ⟨p₀, hn, (h_eval t).trans hP⟩
  have hbnd : eval₂ c ![0, b] F' = 0 := by
    simpa only [hp₀, map_zero, zero_pow hm.ne', mul_zero, sub_zero, one_pow, mul_one]
      using (h_eval 0).symm
  let p := uniqueAlgEquiv A (Fin 1) (P.eval 0)
  refine ⟨p, ?_, ?_⟩
  · intro hp
    have hP0' : P.eval 0 = 0 :=
      (uniqueAlgEquiv A (Fin 1)).injective (hp.trans (map_zero _).symm)
    have hP0 : P.eval 0 = Q.trailingCoeff := by
      simpa [P] using Polynomial.eval_divByMonic_eq_trailingCoeff_comp (p := Q) (t := 0)
    exact Polynomial.trailingCoeff_ne_zero.2 hQ (hP0.symm.trans hP0')
  · rw [← PolynomialPair.eval₂_pair_finSucc, Polynomial.eval₂_at_zero] at hbnd
    simpa only [F', E, AlgEquiv.apply_symm_apply, coe_eval₂Hom, Polynomial.coeff_zero_eq_eval_zero,
      ← eval₂_const_uniqueAlgEquiv] using hbnd

section RadicalGerms

variable {D : Type*} [Field D] {B : Subgroup Dˣ} {U : Ultrafilter ℕ}

/-- The germs of sequences from the given subgroup of field units. -/
private def IsRadicalGerm (B : Subgroup Dˣ) (U : Ultrafilter ℕ) (a : Omega D U) : Prop :=
  ∃ w : ℕ → B, a = ((fun n ↦ ((w n).val : D)) : Omega D U)

private theorem IsRadicalGerm.ne_zero {a : Omega D U} (ha : IsRadicalGerm B U a) :
    a ≠ 0 := by
  obtain ⟨w, rfl⟩ := ha
  intro h
  rw [← Germ.coe_zero] at h
  exact (Germ.coe_eq.mp h).exists.elim fun n hn ↦ (w n).val.ne_zero hn

private theorem mem_phaseField_of_mem_closure {a : Omega D U}
    (ha : a ∈ Subfield.closure ((PolynomialPair.constants U D : Set (Omega D U)) ∪
      Set.range (fun w : ℕ → B ↦ ((fun n ↦ ((w n).val : D)) : Omega D U)))) :
    a ∈ phaseField B U :=
  mem_algebraicClosure_iff.mpr (isAlgebraic_algebraMap
    (⟨a, ha⟩ : Subfield.closure ((PolynomialPair.constants U D : Set (Omega D U)) ∪
      Set.range (fun w : ℕ → B ↦ ((fun n ↦ ((w n).val : D)) : Omega D U)))))

private theorem IsRadicalGerm.mem_phaseField {a : Omega D U} (ha : IsRadicalGerm B U a) :
    a ∈ phaseField B U := by
  obtain ⟨w, rfl⟩ := ha
  exact mem_phaseField_of_mem_closure (Subfield.subset_closure (Or.inr ⟨w, rfl⟩))

private theorem constant_mem_phaseField (a : D) :
    PolynomialPair.constHom U D a ∈ phaseField B U :=
  mem_phaseField_of_mem_closure (Subfield.subset_closure (Or.inl ⟨a, rfl⟩))

end RadicalGerms

section Pencil

variable [Algebra k K] [Algebra l L]
variable {I : Subgroup kˣ} {J : Subgroup lˣ}
variable {ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)} {C : Matches I J ψ}
variable {s : ℚ} (σ : k →+* l)
variable (hc : ∀ x : kˣ, C.α (cl I (x : k)) = s • cl J (σ x))

local notation "D" => AlgebraicClosure l
local notation "i" => algebraMap l D
local notation "B" => Rad l J

/-- Two nonzero elements with the same class differ by a radical unit. -/
private theorem exists_radical_factor {x y : D} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : cl (inField D J) x = cl (inField D J) y) :
    ∃ a : B, x = (a.val : D) * y := by
  let u := Units.mk0 x hx
  let v := Units.mk0 y hy
  have hclass : cl (inField D J) (u : D) = cl (inField D J) (v : D) := h
  rw [cl_units, cl_units] at hclass
  have ha : cl (inField D J) (↑(u / v : Dˣ) : D) = 0 := by
    rw [cl_units, VOf.cls_div, hclass, sub_self]
  exact ⟨⟨u / v, (VOf.cls_eq_zero_iff_mem_sat (u / v)).mp ((cl_units _ _).symm.trans ha)⟩,
    (div_mul_cancel₀ x hy).symm⟩

include hc

/-- Embed the individual fibre identity and lift its error into the radical group. -/
private theorem residue_power {q : Point l L} (j : κ q →ₐ[l] D)
    {f : K} (hf : f ≠ 0) {e : k} (he : e ≠ 0) {g : Lˣ} {N m : ℕ}
    (hscale : (m : ℚ) = N * s)
    (hg : cl (inField L J) (g : L) = N • ψ (cl (inField K I) f))
    (hover : Over (C.π q) f e) :
    ∃ a : B, j (value q g) = (a.val : D) * i (σ e) ^ m := by
  obtain ⟨hunit, hres⟩ := fibre I J ψ C q (Units.mk0 f hf) (Units.mk0 e he) g N hg hover
  have hmap : inField (κ q) J ≤ (inField D J).comap (Units.map (j : κ q →* D)) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, Units.ext (j.commutes (a : l)).symm⟩
  have hres' : cl (inField (κ q) J) (value q g) =
      m • cl (inField (κ q) J) (algebraMap l (κ q) (σ e)) := by
    rw [hres, hc, map_smul, nsmul_eq_of_scale hscale, basePush_cl]
    rfl
  have hne : i (σ e) ≠ 0 := (map_ne_zero ((i).comp σ)).2 he
  apply exists_radical_factor ((map_ne_zero j).2 (value_ne_zero q hunit)) (pow_ne_zero _ hne)
  calc
    _ = VOf.mapRingHom j.toRingHom hmap (cl (inField (κ q) J) (value q g)) :=
      (cl_map j.toRingHom hmap _).symm
    _ = _ := by
      rw [hres', map_nsmul, cl_map, cl_pow _ hne]
      exact congrArg (fun x ↦ m • cl (inField D J) x) (j.commutes (σ e))

/-- Simultaneous sampling gives a power identity up to a radical germ. -/
private theorem exists_radical_germ {U : Ultrafilter ℕ} {q : ℕ → Point l L}
    (j : ∀ n, κ (q n) →ₐ[l] D) {E : L →+* Omega D U}
    (hE : ∀ z : L, E z = ((fun n ↦ j n (value (q n) z)) : Omega D U))
    {f : K} (hf : f ≠ 0) {e : ℕ → k}
    (hover : ∀ n, Over (C.π (q n)) f (e n)) (he : ∀ᶠ n in (U : Filter ℕ), e n ≠ 0)
    {g : Lˣ} {N m : ℕ} (hscale : (m : ℚ) = N * s)
    (hg : cl (inField L J) (g : L) = N • ψ (cl (inField K I) f)) :
    ∃ a : Omega D U, IsRadicalGerm B U a ∧
      E g = a * ((fun n ↦ i (σ (e n))) : Omega D U) ^ m := by
  classical
  have hlocal (n : ℕ) (hn : e n ≠ 0) := residue_power σ hc (j n) hf hn hscale hg (hover n)
  let w (n : ℕ) : B := if hn : e n ≠ 0 then (hlocal n hn).choose else 1
  refine ⟨_, ⟨w, rfl⟩, ?_⟩
  rw [hE]
  apply Germ.coe_eq.mpr
  filter_upwards [he] with n hn
  change j n (value (q n) g) = (w n).val * i (σ (e n)) ^ m
  simpa only [w, dite_eq_left hn] using (hlocal n hn).choose_spec

/-- The two sampled identities use the same evaluation and complementary parameter germs. -/
private theorem sampled_powers {U : Ultrafilter ℕ} {q : ℕ → Point l L}
    (j : ∀ n, κ (q n) →ₐ[l] D) {E : L →+* Omega D U}
    (hE : ∀ z : L, E z = ((fun n ↦ j n (value (q n) z)) : Omega D U))
    {f : K} (hf : Transcendental k f) {e : ℕ → k}
    (hover : ∀ n, Over (C.π (q n)) f (e n)) (e0 : ∀ᶠ n in (U : Filter ℕ), e n ≠ 0)
    (e1 : ∀ᶠ n in (U : Filter ℕ), e n ≠ 1)
    {g h : Lˣ} {N m : ℕ} (hscale : (m : ℚ) = N * s)
    (hg : cl (inField L J) (g : L) = N • ψ (cl (inField K I) f))
    (hh : cl (inField L J) (h : L) = N • ψ (cl (inField K I) (1 - f))) :
    let Z : Omega D U := ((fun n ↦ i (σ (e n))) : Omega D U)
    ∃ a b : Omega D U, IsRadicalGerm B U a ∧ IsRadicalGerm B U b ∧
      E g = a * Z ^ m ∧ E h = b * (1 - Z) ^ m := by
  have hf1 : 1 - f ≠ 0 := sub_ne_zero.mpr fun h ↦ hf (h ▸ isAlgebraic_one)
  obtain ⟨a, ha, hga⟩ := exists_radical_germ σ hc j hE hf.ne_zero hover e0 hscale hg
  obtain ⟨b, hb, hhb⟩ := exists_radical_germ σ hc j hE hf1
    (fun n ↦ complement_fibre (C.π (q n)) (hover n))
    (e1.mono fun _ hn ↦ sub_ne_zero.mpr hn.symm) hscale hh
  have hcompl : (((fun n ↦ i (σ (1 - e n))) : ℕ → D) : Omega D U) =
      1 - ((fun n ↦ i (σ (e n))) : Omega D U) := by
    simp only [map_sub, map_one]
    rfl
  rw [hcompl] at hhb
  exact ⟨a, b, ha, hb, hga, hhb⟩

omit hc

/-- The two boundary specializations make both multipliers algebraic over the base. -/
private theorem algebraic_power_factors {U : Ultrafilter ℕ} [Algebra l (Omega D U)]
    (E : L →ₐ[l] Omega D U) (hL : Algebra.trdeg l L = 1)
    (hcoeff : ∀ x : l, algebraMap l (Omega D U) x ∈ phaseField B U)
    {g h : Lˣ} {a b Z : Omega D U} {m : ℕ} (hm : 0 < m)
    (hZ : Transcendental (phaseField B U) Z) (ha : IsRadicalGerm B U a)
    (hb : IsRadicalGerm B U b) (hga : E g = a * Z ^ m) (hhb : E h = b * (1 - Z) ^ m) :
    IsAlgebraic l a ∧ IsAlgebraic l b := by
  have hdep : ¬ AlgebraicIndependent l ![(g : L), (h : L)] := by
    intro hIndep
    have htwo := hIndep.lift_cardinalMk_le_trdeg
    rw [hL] at htwo
    simp at htwo
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨F, hF, hF₀⟩ := hdep
  let c := algebraMap l (Omega D U)
  have hEc : E.toRingHom.comp (algebraMap l L) = c := RingHom.ext E.commutes
  have hFJ : eval₂ c ![a * Z ^ m, b * (1 - Z) ^ m] F = 0 := by
    have hpair : E.toRingHom ∘ ![(g : L), (h : L)] = ![E g, E h] := by
      ext n
      fin_cases n <;> rfl
    rw [← hga, ← hhb, ← hEc, ← hpair, ← eval₂_comp_left, ← aeval_def, hF, map_zero]
  obtain ⟨q, hq, hqb⟩ := boundary_root c _ hcoeff ha.mem_phaseField hb.mem_phaseField
    ha.ne_zero hZ hm hF₀ hFJ
  have hZ' : Transcendental (phaseField B U) (1 - Z) := fun hAlg ↦
    hZ (by simpa only [sub_sub_cancel] using (isIntegral_one.sub hAlg.isIntegral).isAlgebraic)
  let swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hFswap : rename swap F ≠ 0 := (map_ne_zero_iff _ (rename_injective _ swap.injective)).2 hF₀
  have hFs : eval₂ c ![b * (1 - Z) ^ m, a * (1 - (1 - Z)) ^ m] (rename swap F) = 0 := by
    rw [eval₂_rename, sub_sub_cancel]
    have hswap (x y : Omega D U) : ![y, x] ∘ swap = ![x, y] := by
      ext j
      fin_cases j <;> rfl
    rwa [hswap]
  obtain ⟨p, hp, hpa⟩ := boundary_root c _ hcoeff hb.mem_phaseField ha.mem_phaseField
    hb.ne_zero hZ' hm hFswap hFs
  exact ⟨⟨p, hp, hpa⟩, ⟨q, hq, hqb⟩⟩

/-- Pulling back an algebraic radical germ gives a nonzero constant of zero relative class. -/
private theorem class_zero_of_radical_preimage {U : Ultrafilter ℕ} [Algebra l (Omega D U)]
    (E : L →ₐ[l] Omega D U)
    (hEc : algebraMap l (Omega D U) = (PolynomialPair.constHom U D).comp i)
    (el : IsIntegrallyClosedIn l L) {x : L} (hx : IsAlgebraic l (E x))
    (hr : IsRadicalGerm B U (E x)) :
    x ≠ 0 ∧ cl (inField L J) x = 0 := by
  have hx0 : x ≠ 0 := fun h ↦ hr.ne_zero (by rw [h, map_zero])
  obtain ⟨d, hd⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral
    ((isAlgebraic_algHom_iff E E.injective).1 hx).isIntegral
  have hd0 : d ≠ 0 := fun h ↦ hx0 (by rw [← hd, h, map_zero])
  obtain ⟨w, hw⟩ := hr
  have hdiag : PolynomialPair.constHom U D (i d) = E x := by
    rw [← RingHom.comp_apply, ← hEc, ← E.commutes, hd]
  obtain ⟨n, hn⟩ := (Germ.coe_eq.mp (hdiag.trans hw)).exists
  let u := Units.mk0 d hd0
  have hu : Units.map (i : l →* D) u = (w n).val := Units.ext hn
  obtain ⟨m, hm, v, hv, hvm⟩ := (w n).property
  have huv : u ^ m = v := Units.map_injective (f := (i : l →* D)) (i).injective (by
    simpa only [map_pow] using (congrArg (· ^ m) hu).trans hvm.symm)
  have hz : cl J d = 0 := (cl_units J u).trans
    ((VOf.cls_eq_zero_iff u).2 ⟨m, hm, huv.symm ▸ hv⟩)
  exact ⟨hx0, by rw [← hd, ← basePush_cl, hz, map_zero]⟩

-- TODO(move): Share this algebraic recovery with the corresponding absolute construction.
/-- Recover the parameter in the two-generated field and remove the radical errors. -/
private theorem recover_in_adjoin [CharZero l] {U : Ultrafilter ℕ}
    (E : L →+* Omega D U)
    (hEc : E.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i)
    (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    {g h : Lˣ} {a b Z : Omega D U} {m : ℕ} (hm : 0 < m)
    (hZ : Transcendental (phaseField B U) Z) (ha : IsRadicalGerm B U a)
    (hb : IsRadicalGerm B U b) (hga : E g = a * Z ^ m) (hhb : E h = b * (1 - Z) ^ m) :
    ∃ t : L, t ∈ IntermediateField.adjoin l ({(g : L), (h : L)} : Set L) ∧
      Transcendental l t ∧ cl (inField L J) (g : L) = m • cl (inField L J) t ∧
      cl (inField L J) (h : L) = m • cl (inField L J) (1 - t) := by
  let c := (PolynomialPair.constHom U D).comp i
  let : Algebra l (Omega D U) := c.toAlgebra
  let Ealg : L →ₐ[l] Omega D U := { E with commutes' := RingHom.congr_fun hEc }
  have hcoeff (x : l) : c x ∈ phaseField B U := constant_mem_phaseField (i x)
  obtain ⟨haAlg, hbAlg⟩ := algebraic_power_factors Ealg hL hcoeff hm hZ ha hb hga hhb
  let c' := c.codRestrict (phaseField B U) hcoeff
  have hZl : Transcendental l Z :=
    hZ.of_ringHom_of_comp_eq c' (RingHom.id (Omega D U)) c'.injective rfl
  let F := IntermediateField.adjoin l ({(g : L), (h : L)} : Set L)
  let EF : F →+* Omega D U := E.comp F.subtype
  let R := EF.fieldRange.toIntermediateField (K := l)
    fun x ↦ ⟨algebraMap l F x, Ealg.commutes x⟩
  have hle : IntermediateField.adjoin l ({a * Z ^ m, b * (1 - Z) ^ m} : Set (Omega D U)) ≤ R :=
    IntermediateField.adjoin_le_iff.mpr (by
      rw [← hga, ← hhb]
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨⟨g, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl⟩,
        ⟨⟨h, IntermediateField.subset_adjoin _ _ (by simp)⟩, rfl⟩⟩)
  obtain ⟨haF, hbF, hZF⟩ := powerPair haAlg hbAlg ha.ne_zero hb.ne_zero hZl hm
  have preimage {z : Omega D U} (hz : z ∈ R) : ∃ x : F, E (x : L) = z := hz
  obtain ⟨u, hu⟩ := preimage (hle haF)
  obtain ⟨v, hv⟩ := preimage (hle hbF)
  obtain ⟨t, ht⟩ := preimage (hle hZF)
  have htL : Transcendental l (t : L) := fun h ↦ hZl (ht ▸ h.algHom Ealg)
  obtain ⟨hu0, hucl⟩ := class_zero_of_radical_preimage Ealg rfl el (hu.symm ▸ haAlg) (hu.symm ▸ ha)
  obtain ⟨hv0, hvcl⟩ := class_zero_of_radical_preimage Ealg rfl el (hv.symm ▸ hbAlg) (hv.symm ▸ hb)
  have hgt : (g : L) = (u : L) * (t : L) ^ m :=
    E.injective (by simpa only [map_mul, map_pow, hu, ht] using hga)
  have hht : (h : L) = (v : L) * (1 - (t : L)) ^ m :=
    E.injective (by simpa only [map_mul, map_pow, map_sub, map_one, hv, ht] using hhb)
  have ht1 : 1 - (t : L) ≠ 0 := sub_ne_zero.mpr fun h ↦ htL (h ▸ isAlgebraic_one)
  refine ⟨t, t.property, htL, ?_, ?_⟩
  · rw [hgt, cl_mul _ hu0 (pow_ne_zero _ htL.ne_zero), hucl, zero_add, cl_pow _ htL.ne_zero]
  · rw [hht, cl_mul _ hv0 (pow_ne_zero _ ht1), hvcl, zero_add, cl_pow _ ht1]

/-- A lift represents the prescribed classes of a parameter and its complement. -/
private def PairLift (f : K) (t : L) : Prop :=
  Transcendental l t ∧
    ψ (cl (inField K I) f) = s • cl (inField L J) t ∧
    ψ (cl (inField K I) (1 - f)) = s • cl (inField L J) (1 - t)

include hc

/-- Clearing the denominators of the classes and of the scale gives a pencil lift. -/
private theorem pairLift_of_sample [CharZero l] (hL : Algebra.trdeg l L = 1)
    (el : IsIntegrallyClosedIn l L) (hs : 0 < s)
    {f : K} (hf : Transcendental k f) {e : ℕ → k} (he : Function.Injective e)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (S : Sample I J ψ f e C U)
    (hZ : Transcendental (phaseField B U) ((fun n ↦ i (σ (e n))) : Omega D U)) :
    ∃ t : L, PairLift (ψ := ψ) (s := s) f t := by
  obtain ⟨n, g, h, hn, hg, hh⟩ :=
    exists_pair_representatives (ψ (cl (inField K I) f)) (ψ (cl (inField K I) (1 - f)))
  obtain ⟨d, p, hd, hp, hscale⟩ := exists_nat_scale hs
  let N := d * n
  let m := p * n
  have hN : 0 < N := Nat.mul_pos hd hn
  have hm : 0 < m := Nat.mul_pos hp hn
  have hscale' : (m : ℚ) = N * s := by
    simp only [m, N, Nat.cast_mul, hscale]
    ring
  have hgp : cl (inField L J) (↑(g ^ d : Lˣ) : L) = N • ψ (cl (inField K I) f) := by
    rw [cl_units, VOf.cls_pow, ← cl_units, hg, smul_smul]
  have hhp : cl (inField L J) (↑(h ^ d : Lˣ) : L) = N • ψ (cl (inField K I) (1 - f)) := by
    rw [cl_units, VOf.cls_pow, ← cl_units, hh, smul_smul]
  obtain ⟨a, b, ha, hb, hga, hhb⟩ := sampled_powers σ hc S.j S.evalAt hf S.over
    (eventually_ne_of_injective he hU 0) (eventually_ne_of_injective he hU 1) hscale' hgp hhp
  obtain ⟨t, _, ht, hgt, hht⟩ := recover_in_adjoin S.E S.const_E hL el hm hZ ha hb hga hhb
  refine ⟨t, ht, VOf.nsmul_left_cancel hN.ne' ?_, VOf.nsmul_left_cancel hN.ne' ?_⟩
  · rwa [nsmul_eq_of_scale hscale', ← hgp]
  · rwa [nsmul_eq_of_scale hscale', ← hhp]

/-- Evaluation at transcendental sampled values determines any lift. -/
private theorem sampled_pairLift_eq {U : Ultrafilter ℕ} {q : ℕ → Point l L}
    (j : ∀ n, κ (q n) →ₐ[l] D) {E : L →+* Omega D U}
    (hE : ∀ z : L, E z = ((fun n ↦ j n (value (q n) z)) : Omega D U))
    {f : K} (hf : Transcendental k f) {t : L} (ht : PairLift (ψ := ψ) (s := s) f t)
    {e : ℕ → k} (hover : ∀ n, Over (C.π (q n)) f (e n)) (he : Function.Injective e)
    (hU : (U : Filter ℕ) ≤ cofinite) (hs : 0 < s)
    (hZ : Transcendental (phaseField B U) ((fun n ↦ i (σ (e n))) : Omega D U)) :
    E t = ((fun n ↦ i (σ (e n))) : Omega D U) := by
  obtain ⟨httr, htclass, htcompl⟩ := ht
  obtain ⟨N, m, _, hm, hscale⟩ := exists_nat_scale hs
  let Z : Omega D U := ((fun n ↦ i (σ (e n))) : Omega D U)
  have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr fun h ↦ httr (h ▸ isAlgebraic_one)
  let g := Units.mk0 (t ^ m) (pow_ne_zero _ httr.ne_zero)
  let h := Units.mk0 ((1 - t) ^ m) (pow_ne_zero _ ht1)
  have hg : cl (inField L J) (g : L) = N • ψ (cl (inField K I) f) := by
    change cl (inField L J) (t ^ m) = _
    rw [htclass, nsmul_eq_of_scale hscale, cl_pow _ httr.ne_zero]
  have hh : cl (inField L J) (h : L) = N • ψ (cl (inField K I) (1 - f)) := by
    change cl (inField L J) ((1 - t) ^ m) = _
    rw [htcompl, nsmul_eq_of_scale hscale, cl_pow _ ht1]
  obtain ⟨a, b, ha, hb, hga, hhb⟩ := sampled_powers σ hc j hE hf hover
    (eventually_ne_of_injective he hU 0) (eventually_ne_of_injective he hU 1) hscale hg hh
  have halg {x y u : Omega D U} (hy : y ≠ 0) (hu : IsRadicalGerm B U u)
      (hpow : x ^ m = u * y ^ m) : IsAlgebraic (phaseField B U) (x / y) := by
    apply IsAlgebraic.of_pow hm
    rw [div_pow, hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]
    exact isAlgebraic_algebraMap (⟨u, hu.mem_phaseField⟩ : phaseField B U)
  change Transcendental (phaseField B U) Z at hZ
  have hZ1 : 1 - Z ≠ 0 := sub_ne_zero.mpr fun h ↦ hZ (h ▸ isAlgebraic_one)
  change E (t ^ m) = a * Z ^ m at hga
  change E ((1 - t) ^ m) = b * (1 - Z) ^ m at hhb
  rw [map_pow] at hga
  rw [map_pow, map_sub, map_one] at hhb
  exact eq_of_scaled_complements hZ (halg hZ.ne_zero ha hga) (halg hZ1 hb hhb)
    (div_mul_cancel₀ _ hZ.ne_zero).symm (div_mul_cancel₀ _ hZ1).symm

/-- Any lifts of the parameter and its translate are compared by one evaluation map. -/
private theorem translate_of_sample (hs : 0 < s) {f : K} (hf : Transcendental k f)
    {e : ℕ → k} (he : Function.Injective e)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (S : Sample I J ψ f e C U)
    (hZ : Transcendental (phaseField B U) ((fun n ↦ i (σ (e n))) : Omega D U))
    (c : k) (hf' : Transcendental k (f + algebraMap k K c)) {t t' : L}
    (ht : PairLift (ψ := ψ) (s := s) f t)
    (ht' : PairLift (ψ := ψ) (s := s) (f + algebraMap k K c) t') :
    t' = t + algebraMap l L (σ c) := by
  let e' (n : ℕ) : k := e n + c
  let Z : Omega D U := ((fun n ↦ i (σ (e n))) : Omega D U)
  let d := PolynomialPair.constHom U D (i (σ c))
  have hd : IsAlgebraic (phaseField B U) d :=
    isAlgebraic_algebraMap (⟨d, constant_mem_phaseField (i (σ c))⟩ : phaseField B U)
  have hZ' : Transcendental (phaseField B U) (Z + d) := fun h ↦ hZ (by
    simpa only [add_sub_cancel_right] using (h.isIntegral.sub hd.isIntegral).isAlgebraic)
  have he' : Function.Injective e' := fun _ _ h ↦ he (add_right_cancel h)
  have hZeq : (((fun n ↦ i (σ (e' n))) : ℕ → D) : Omega D U) = Z + d := by
    simp only [e', map_add]
    rfl
  have hover' (n : ℕ) : Over (C.π (S.p n)) (f + algebraMap k K c) (e' n) := by
    change (C.π (S.p n)).val.valuation
      ((f + algebraMap k K c) - algebraMap k K (e n + c)) < 1
    rw [map_add, add_sub_add_right_eq_sub]
    exact S.over n
  have hEt := sampled_pairLift_eq σ hc S.j S.evalAt hf ht S.over he hU hs hZ
  have hEt' := sampled_pairLift_eq σ hc S.j S.evalAt hf' ht' hover' he' hU hs (hZeq.symm ▸ hZ')
  apply S.E.injective
  rw [map_add, hEt, hEt', hZeq]
  exact congrArg (Z + ·) (RingHom.congr_fun S.const_E (σ c)).symm

end Pencil

end PencilLiftProof

open Filter PencilLiftProof

/-- Lift the scaled rational classes to actual field elements with the prescribed
action on constants, preserving transcendence and translation by constants.
See Parts B6–B9 of `notes/relative-general.md`. Proof package S. -/
theorem liftPencils [Algebra k K] [Algebra l L] [CharZero k] [CharZero l]
    (hL : Algebra.trdeg l L = 1) (hK : Algebra.trdeg k K = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (I : Subgroup kˣ) (J : Subgroup lˣ) (hJ : P J)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (C : Matches I J ψ)
    (σ : k →+* l) (s : ℚ) (hs : 0 < s) (hc : ∀ x : kˣ, C.α (cl I (x : k)) = s • cl J (σ x)) :
    ∃ T : K → L, (∀ c : k, T (algebraMap k K c) = algebraMap l L (σ c)) ∧
      (∀ x : Kˣ, T (x : K) ≠ 0 ∧ ψ (cl (inField K I) (x : K)) = s • cl (inField L J) (T x)) ∧
      (∀ x : K, Transcendental k x → Transcendental l (T x)) ∧
      ∀ (x : K) (c : k), T (x + algebraMap k K c) = T x + algebraMap l L (σ c) := by
  classical
  obtain ⟨p, hp, hpSparse⟩ := hJ.2
  let e : ℕ → k := fun n ↦ (p : k) ^ n
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  have he : Function.Injective e := nat_pow_injective k hp
  have hZ : Transcendental (phaseField (Rad l J) U)
      ((fun n ↦ algebraMap l (AlgebraicClosure l) (σ (e n))) : Omega (AlgebraicClosure l) U) := by
    have hind := (scales (Rad l J) p hpSparse U hU 1 Nat.one_pos).transcendental (0 : Fin 2)
    simpa [e, map_pow] using hind
  let sample (f : K) (hf : Transcendental k f) : Sample I J ψ f e C U :=
    (sampleExists I J ψ C hK hL f hf e he U hU).some
  have hLift (f : K) (hf : Transcendental k f) : ∃ t : L, PairLift (ψ := ψ) (s := s) f t :=
    pairLift_of_sample σ hc hL el hs hf he hU (sample f hf) hZ
  choose t ht using hLift
  have constant (x : K) (hx : ¬ Transcendental k x) : ∃ c : k, algebraMap k K c = x :=
    IsIntegrallyClosedIn.algebraMap_eq_of_integral (not_not.mp hx : IsAlgebraic k x).isIntegral
  let T (x : K) : L := if hx : Transcendental k x then t x hx
    else algebraMap l L (σ (constant x hx).choose)
  have hTc (c : k) : T (algebraMap k K c) = algebraMap l L (σ c) := by
    have hnc : ¬ Transcendental k (algebraMap k K c) := fun h ↦ h (isAlgebraic_algebraMap c)
    have hchoice : (constant _ hnc).choose = c :=
      (algebraMap k K).injective (constant _ hnc).choose_spec
    simp only [T, dite_eq_right hnc, hchoice]
  have hTlift {x : K} (hx : Transcendental k x) : PairLift (ψ := ψ) (s := s) x (T x) := by
    simpa only [T, dite_eq_left hx] using ht x hx
  refine ⟨T, hTc, ?_, fun _ hx ↦ (hTlift hx).1, ?_⟩
  · intro x
    by_cases hx : Transcendental k (x : K)
    · exact ⟨(hTlift hx).1.ne_zero, (hTlift hx).2.1⟩
    · obtain ⟨c, hxc⟩ := constant (x : K) hx
      have hc0 : c ≠ 0 := fun h ↦ x.ne_zero (by rw [← hxc, h, map_zero])
      rw [← hxc, hTc, ← basePush_cl I (A := K), C.constants]
      change _ ∧ basePush J L (C.α (cl I (Units.mk0 c hc0 : k))) = _
      rw [hc, map_smul, basePush_cl]
      exact ⟨(map_ne_zero ((algebraMap l L).comp σ)).2 hc0, rfl⟩
  · intro x c
    by_cases hx : Transcendental k x
    · have hx' : Transcendental k (x + algebraMap k K c) := fun h ↦ hx (by
        simpa only [add_sub_cancel_right] using
          (h.isIntegral.sub (isIntegral_algebraMap (x := c))).isAlgebraic)
      exact translate_of_sample σ hc hs hx he hU (sample x hx) hZ c hx'
        (hTlift hx) (hTlift hx')
    · obtain ⟨a, rfl⟩ := constant x hx
      rw [← map_add, hTc, hTc, map_add, map_add]

end MilnorAlgDep.Kronecker.RationalRelative
