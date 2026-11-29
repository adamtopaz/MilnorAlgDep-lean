module

public import MilnorAlgDep.Kronecker.PolynomialPair.Descent
public import MilnorAlgDep.Kronecker.Rational.PhaseRelation
public import MilnorAlgDep.Kronecker.Rational.PhaseScales
public import MilnorAlgDep.Kronecker.Rational.PowerPair

/-!
# Recovering functions and their translates

Lemmas 8 and 9 of `notes/rational-curves.md` and §§7–9 of `notes/rational-general.md`.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open Filter MvPolynomial RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

namespace PencilLiftProof

/-- The transported residue classes give a power identity up to a phase. -/
private theorem exists_phase_of_sampled_power {ψ : VQ K ≃ₗ[ℚ] VQ L}
    {α : VQ k ≃ₗ[ℚ] VQ l} (σ : k ≃+* l)
    {s : ℚ} (hc : ∀ x : k, α (ratCls x) = s • ratCls (σ x))
    {N m : ℕ} (hscale : (m : ℚ) = N * s)
    {U : Ultrafilter ℕ} {P : ℕ → Point l L} {i : l →+* D}
    {j : ∀ n, κ (P n) →+* D}
    (hj : ∀ n, (j n).comp (algebraMap l (κ (P n))) = i)
    {J : L →+* Ω U} (hJ : ∀ z : L, J z = ((fun n ↦ j n (value (P n) z)) : Ω U))
    {Q : ℕ → Point k K} (rule : ∀ n, FibreRule ψ α (Q n) (P n))
    {f : K} {g : Lˣ} (hg : ratCls (g : L) = N • ψ (ratCls f))
    {e : ℕ → k} (he : ∀ᶠ n in (U : Filter ℕ), e n ≠ 0)
    (hover : ∀ n, Over (Q n) f (e n)) :
    ∃ u : Ω U, IsPhase U u ∧
      J g = u * ((fun n ↦ i (σ (e n))) : Ω U) ^ m := by
  classical
  have hlocal (n : ℕ) (hn : e n ≠ 0) : ∃ u : D, IsOfFinOrder u ∧
      j n (value (P n) g) = u * i (σ (e n)) ^ m := by
    let a : kˣ := Units.mk0 (e n) hn
    obtain ⟨hv, hr⟩ := rule n f a g N hg (hover n)
    have hclass : ratCls (j n (value (P n) g)) = ratCls (i (σ (e n)) ^ m) := by
      calc
        _ = push i (N • α (ratCls (a : k))) :=
          PhaseRelationProof.push_residue_class (P n) (j n) (hj n) hr
        _ = _ := by
          rw [hc, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← hscale, map_smul, push_ratCls,
            ratCls_pow, Nat.cast_smul_eq_nsmul]
          rfl
    obtain ⟨u, ⟨d, hd, hpow⟩, hu⟩ :=
      (ratCls_eq_ratCls_iff ((map_ne_zero (j n)).2 (PhaseRelationProof.value_ne_zero (P n) hv))
        (pow_ne_zero _ (map_ne_zero i |>.2 (map_ne_zero σ |>.2 hn)))).1 hclass
    exact ⟨u, isOfFinOrder_iff_pow_eq_one.2 ⟨d, Nat.pos_of_ne_zero hd, hpow⟩, hu⟩
  let a (n : ℕ) : D := if hn : e n ≠ 0 then (hlocal n hn).choose else 1
  have ha (n : ℕ) : IsOfFinOrder (a n) := by
    by_cases hn : e n ≠ 0
    · simpa [a, hn] using (hlocal n hn).choose_spec.1
    · simpa only [a, dite_eq_right hn] using (IsOfFinOrder.one : IsOfFinOrder (1 : D))
  refine ⟨(a : Ω U), ⟨a, ha, rfl⟩, ?_⟩
  rw [hJ]
  apply Germ.coe_eq.mpr
  filter_upwards [he] with n hn
  simpa [a, hn] using (hlocal n hn).choose_spec.2

/-- The natural powers of two are distinct in characteristic zero. -/
theorem two_pow_injective (A : Type*) [Field A] [CharZero A] :
    Function.Injective fun n : ℕ ↦ (2 : A) ^ n := by
  intro m n h
  apply pow_right_injective₀ (by decide : (0 : ℕ) < 2) (by decide : (2 : ℕ) ≠ 1)
  exact Nat.cast_injective (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using h :
    ((2 ^ m : ℕ) : A) = ((2 ^ n : ℕ) : A))

/-- An injective sequence eventually avoids any fixed value along a cofinite ultrafilter. -/
private theorem eventually_ne_of_injective {A : Type*} {e : ℕ → A} (he : Function.Injective e)
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite) (a : A) :
    ∀ᶠ n in (U : Filter ℕ), e n ≠ a := by
  exact hU (eventually_cofinite.mpr
    (((Set.finite_singleton a).preimage he.injOn).subset fun _ hn ↦ by simpa using hn))

/-- The germ of powers of two is transcendental over the phase field. -/
private theorem transcendental_two_pow (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Transcendental (H U) (((fun n : ℕ ↦ (2 : D) ^ n) : ℕ → D) : Ω U) := by
  have h := independent_scales U hU 1 Nat.one_pos
  simpa using h.transcendental (0 : Fin 2)

/-- Write a positive rational scale as a ratio of positive naturals. -/
private theorem exists_nat_scale {s : ℚ} (hs : 0 < s) :
    ∃ N m : ℕ, 0 < N ∧ 0 < m ∧ (m : ℚ) = N * s := by
  have hn : 0 < s.num := Rat.num_pos.mpr hs
  have hnum : (s.num.toNat : ℤ) = s.num := Int.toNat_of_nonneg hn.le
  refine ⟨s.den, s.num.toNat, s.pos, by omega, ?_⟩
  have hd : (s.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr s.den_nz
  calc
    (s.num.toNat : ℚ) = (s.num : ℚ) := by exact_mod_cast hnum
    _ = (s.den : ℚ) * ((s.num : ℚ) / s.den) := by field_simp
    _ = _ := by rw [Rat.num_div_den]

/-- Clearing the denominator turns a rational scalar action into a natural multiple. -/
private theorem nsmul_eq_of_scale {V : Type*} [AddCommGroup V] [Module ℚ V]
    {N m : ℕ} {s : ℚ} (hscale : (m : ℚ) = N * s) (v : V) :
    N • (s • v) = m • v := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← hscale, Nat.cast_smul_eq_nsmul]

/-- Removing the highest common power of the first variable and specializing it at zero
gives a nonzero equation for the second scaling. -/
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

/-- A phase satisfying a nonzero polynomial over diagonal coefficients is a root of unity. -/
private theorem phase_of_boundary_root {A : Type*} [Field A] {U : Ultrafilter ℕ}
    (i : A →+* D) {x : Ω U} (hx : IsPhase U x) {p : Polynomial A} (hp : p ≠ 0)
    (hr : p.eval₂ ((PolynomialPair.constHom U D).comp i) x = 0) :
    IsOfFinOrder x := by
  let c := PolynomialPair.constHom U D
  let C := PolynomialPair.constants U D
  have hxC : IsAlgebraic C x := by
    let d := c.rangeRestrictField.comp i
    refine ⟨p.map d, (Polynomial.map_ne_zero_iff d.injective).2 hp, ?_⟩
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact hr
  obtain ⟨v, hv⟩ := PolynomialPair.mem_constants_of_isAlgebraic U x hxC
  exact hv ▸ c.toMonoidHom.isOfFinOrder ((isPhase_constHom_iff U v).1 (hv.symm ▸ hx))

/-- Every root of unity belongs to the full constant field. -/
private theorem finite_order_descends (el : IsIntegrallyClosedIn l L)
    {x : L} (hx : IsOfFinOrder x) : ∃ u : lˣ, IsOfFinOrder u ∧ algebraMap l L (u : l) = x := by
  obtain ⟨n, hn, hp⟩ := hx.exists_pow_eq_one
  obtain ⟨a, ha⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow hn
    (hp ▸ (isIntegral_one : IsIntegral l (1 : L)))
  have ha₀ : a ≠ 0 := fun h ↦ hx.isUnit.ne_zero (by rw [← ha, h, map_zero])
  refine ⟨Units.mk0 a ha₀, isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Units.ext ?_⟩, ha⟩
  apply (algebraMap l L).injective
  simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, map_pow, map_one, ha] using hp

/-- Both field maps preserve the sampled powers of two. -/
private theorem germ_sigma_two_pow (U : Ultrafilter ℕ) (i : l →+* D)
    (σ : k ≃+* l) :
    (((fun n : ℕ ↦ i (σ ((2 : k) ^ n))) : ℕ → D) : Ω U) =
      (((fun n : ℕ ↦ (2 : D) ^ n) : ℕ → D) : Ω U) := by
  congr 1
  funext n
  simp only [map_pow, map_ofNat]

/-- The two residue equations determine the image of a lift along any sequence of fibres
whose transported constants are transcendental over the field containing the phases. -/
private theorem sampled_pairLift_eq {ψ : VQ K ≃ₗ[ℚ] VQ L}
    {α : VQ k ≃ₗ[ℚ] VQ l} (σ : k ≃+* l)
    {s : ℚ} (hc : ∀ x : k, α (ratCls x) = s • ratCls (σ x))
    {N m : ℕ} (hm : 0 < m) (hscale : (m : ℚ) = N * s)
    {U : Ultrafilter ℕ} {P : ℕ → Point l L} {i : l →+* D}
    {j : ∀ n, κ (P n) →+* D}
    (hj : ∀ n, (j n).comp (algebraMap l (κ (P n))) = i)
    {J : L →+* Ω U} (hJ : ∀ z : L, J z = ((fun n ↦ j n (value (P n) z)) : Ω U))
    {Q : ℕ → Point k K} (rule : ∀ n, FibreRule ψ α (Q n) (P n))
    {f : K} {t : L} (ht : PairLift ψ s f t)
    (e : ℕ → k) (he₀ : ∀ᶠ n in (U : Filter ℕ), e n ≠ 0)
    (he₁ : ∀ᶠ n in (U : Filter ℕ), e n ≠ 1)
    (hover : ∀ n, Over (Q n) f (e n))
    (hT : Transcendental (H U) (((fun n ↦ i (σ (e n))) : ℕ → D) : Ω U)) :
    J t = (((fun n ↦ i (σ (e n))) : ℕ → D) : Ω U) := by
  obtain ⟨ht₀, ht₁, hcls, hcls'⟩ := ht
  let T : Ω U := ((fun n ↦ i (σ (e n))) : ℕ → D)
  change Transcendental (H U) T at hT
  let g := Units.mk0 (t ^ m) (pow_ne_zero _ ht₀)
  let h := Units.mk0 ((1 - t) ^ m) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm ht₁)))
  have hg : ratCls (g : L) = N • ψ (ratCls f) := by
    rw [hcls, nsmul_eq_of_scale hscale]
    exact ratCls_pow _ _
  have hh : ratCls (h : L) = N • ψ (ratCls (1 - f)) := by
    rw [hcls', nsmul_eq_of_scale hscale]
    exact ratCls_pow _ _
  obtain ⟨a, ha, hga⟩ := exists_phase_of_sampled_power σ hc hscale hj hJ rule hg he₀ hover
  obtain ⟨b, hb, hhb⟩ := exists_phase_of_sampled_power σ hc hscale hj hJ rule hh
    (he₁.mono fun _ hn ↦ sub_ne_zero.mpr (Ne.symm hn))
    (fun n ↦ PhaseRelationProof.complement_fibre (Q n) (hover n))
  have hcompl : (((fun n ↦ i (σ (1 - e n))) : ℕ → D) : Ω U) = 1 - T := by
    simp only [map_sub, map_one]
    rfl
  have hT₁ : 1 - T ≠ 0 := sub_ne_zero.mpr fun h ↦ hT (h ▸ isAlgebraic_one)
  have halg {x y u : Ω U} (hy : y ≠ 0) (hu : IsPhase U u) (hpow : x ^ m = u * y ^ m) :
      IsAlgebraic (H U) (x / y) := by
    have hp : (x / y) ^ m = u := by
      rw [div_pow, hpow, mul_div_cancel_right₀ _ (pow_ne_zero _ hy)]
    apply IsAlgebraic.of_pow hm
    rw [hp]
    exact isAlgebraic_algebraMap (⟨u, ground_le_H U hu.mem_ground⟩ : H U)
  change J (t ^ m) = _ at hga
  change J ((1 - t) ^ m) = _ at hhb
  rw [map_pow] at hga
  rw [map_pow, map_sub, map_one, hcompl] at hhb
  exact eq_of_scaled_complements hT (halg hT.ne_zero ha hga) (halg hT₁ hb hhb)
    (div_mul_cancel₀ _ hT.ne_zero).symm (div_mul_cancel₀ _ hT₁).symm

end PencilLiftProof

open PencilLiftProof

variable {ψ : VQ K ≃ₗ[ℚ] VQ L}

section Pencil

variable {α : VQ k ≃ₗ[ℚ] VQ l} (σ : k ≃+* l)
variable {s : ℚ} (hc : ∀ c : k, α (ratCls c) = s • ratCls (σ c))
variable {f : K} {i : l →+* D} {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ cofinite)
variable (S : Sample ψ α f (fun n ↦ (2 : k) ^ n) i U)
include hc hU S

/-- §§7 and 8 of `notes/rational-general.md` (WP5). Recover the lift and its root-of-unity power
factors inside the specified two-generator field. -/
theorem recover_in_adjoin (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    {g h : Lˣ} {N m : ℕ} (hm : 0 < m) (he : (m : ℚ) = N * s)
    (hg : ratCls (g : L) = N • ψ (ratCls f)) (hh : ratCls (h : L) = N • ψ (ratCls (1 - f))) :
    ∃ (t : L) (u v : lˣ), t ∈ IntermediateField.adjoin l ({(g : L), (h : L)} : Set L) ∧
      Transcendental l t ∧ IsOfFinOrder u ∧ IsOfFinOrder v ∧
      (g : L) = algebraMap l L (u : l) * t ^ m ∧
      (h : L) = algebraMap l L (v : l) * (1 - t) ^ m := by
  let : CharZero l := i.charZero
  let : CharZero k := σ.toRingHom.charZero
  let e : ℕ → k := fun n ↦ (2 : k) ^ n
  have he₀ : ∀ᶠ n in (U : Filter ℕ), e n ≠ 0 :=
    Eventually.of_forall fun n ↦ pow_ne_zero n two_ne_zero
  have he₁ : ∀ᶠ n in (U : Filter ℕ), 1 - e n ≠ 0 :=
    (eventually_ne_of_injective (two_pow_injective k) hU 1).mono fun _ hn ↦
      sub_ne_zero.mpr (Ne.symm hn)
  let J := S.J
  have hJc : J.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := S.const_J
  let T : Ω U := ((fun n : ℕ ↦ (2 : D) ^ n) : ℕ → D)
  have hT : Transcendental (H U) T := transcendental_two_pow U hU
  obtain ⟨a, ha, hga⟩ :=
    exists_phase_of_sampled_power σ hc he S.extends_i S.eval_J S.rule hg he₀ S.over
  obtain ⟨b, hb, hhb⟩ :=
    exists_phase_of_sampled_power σ hc he S.extends_i S.eval_J S.rule hh he₁
      (fun n ↦ PhaseRelationProof.complement_fibre (S.Q n) (S.over n))
  rw [germ_sigma_two_pow] at hga
  have hcompl : (((fun n ↦ i (σ (1 - e n))) : ℕ → D) : Ω U) = 1 - T := by
    simp only [map_sub, map_one, e, map_pow, map_ofNat]
    rfl
  rw [hcompl] at hhb
  have hdep : ¬ AlgebraicIndependent l ![(g : L), (h : L)] := by
    intro h
    have htwo := h.lift_cardinalMk_le_trdeg
    rw [hL] at htwo
    simp at htwo
  rw [algebraicIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨F, hF, hF₀⟩ := hdep
  let c := (PolynomialPair.constHom U D).comp i
  have hcH (x : l) : c x ∈ H U := ground_le_H U (constants_le_ground U ⟨i x, rfl⟩)
  have haH : a ∈ H U := ground_le_H U ha.mem_ground
  have hbH : b ∈ H U := ground_le_H U hb.mem_ground
  have hFJ : eval₂ c ![a * T ^ m, b * (1 - T) ^ m] F = 0 := by
    have hjpair : (J ∘ ![(g : L), (h : L)]) = ![J g, J h] := by
      ext n
      fin_cases n <;> rfl
    rw [← hga, ← hhb, show c = _ from hJc.symm, ← hjpair, ← eval₂_comp_left, ← aeval_def,
      hF, map_zero]
  obtain ⟨p, hp, hpb⟩ := boundary_root c (H U) hcH haH hbH ha.ne_zero hT hm hF₀ hFJ
  have hbfin : IsOfFinOrder b := phase_of_boundary_root i hb hp hpb
  have hT' : Transcendental (H U) (1 - T) := fun h ↦ hT (by
    simpa only [sub_sub_cancel] using (isAlgebraic_one.sub h))
  let swap : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hFswap : rename swap F ≠ 0 := (map_ne_zero_iff _ (rename_injective _ swap.injective)).2 hF₀
  have hFs : eval₂ c ![b * (1 - T) ^ m, a * (1 - (1 - T)) ^ m] (rename swap F) = 0 := by
    rw [eval₂_rename, sub_sub_cancel]
    have hswap (x y : Ω U) : ![y, x] ∘ swap = ![x, y] := by
      ext j
      fin_cases j <;> rfl
    rw [hswap]
    exact hFJ
  obtain ⟨q, hq, hqa⟩ := boundary_root c (H U) hcH hbH haH hb.ne_zero hT' hm hFswap hFs
  have hafin : IsOfFinOrder a := phase_of_boundary_root i ha hq hqa
  -- The pair of scaled powers generates `T` and both factors inside the image of the adjoin.
  let : Algebra l (Ω U) := (J.comp (algebraMap l L)).toAlgebra
  let : Algebra l (H U) := (c.codRestrict (H U) hcH).toAlgebra
  have : IsScalarTower l (H U) (Ω U) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ RingHom.congr_fun hJc x
  have hTl : Transcendental l T := hT.of_tower_top l
  let E := IntermediateField.adjoin l ({(g : L), (h : L)} : Set L)
  let JE : E →+* Ω U := J.comp E.subtype
  let E' := JE.fieldRange.toIntermediateField (K := l) fun x ↦ ⟨algebraMap l E x, rfl⟩
  have hgE : (g : L) ∈ E := IntermediateField.subset_adjoin l _ (Set.mem_insert _ _)
  have hhE : (h : L) ∈ E :=
    IntermediateField.subset_adjoin l _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hle : IntermediateField.adjoin l ({a * T ^ m, b * (1 - T) ^ m} : Set (Ω U)) ≤ E' :=
    IntermediateField.adjoin_le_iff.mpr (by
      rw [← hga, ← hhb]
      simp only [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨⟨⟨g, hgE⟩, rfl⟩, ⟨⟨h, hhE⟩, rfl⟩⟩)
  obtain ⟨haE, hbE, hTE⟩ := mem_adjoin_power_pair hafin hbfin hTl hm
  have preimage {z : Ω U} (hz : z ∈ E') : ∃ x : E, J (x : L) = z := by
    change z ∈ JE.fieldRange at hz
    exact hz
  obtain ⟨x, hx⟩ := preimage (hle haE)
  obtain ⟨y, hy⟩ := preimage (hle hbE)
  obtain ⟨t, ht⟩ := preimage (hle hTE)
  have hfin {z : L} (hz : IsOfFinOrder (J z)) : IsOfFinOrder z := by
    obtain ⟨n, hn, hp⟩ := hz.exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.2
      ⟨n, hn, J.injective (by simpa only [map_pow, map_one] using hp)⟩
  obtain ⟨u, hu, hux⟩ := finite_order_descends el (hfin (hx.symm ▸ hafin))
  obtain ⟨v, hv, hvy⟩ := finite_order_descends el (hfin (hy.symm ▸ hbfin))
  refine ⟨t, u, v, t.property, ?_, hu, hv, J.injective ?_, J.injective ?_⟩
  · have htJ : Transcendental l (J (t : L)) := ht.symm ▸ hTl
    exact htJ.of_ringHom_of_comp_eq (RingHom.id l) J Function.injective_id (by rfl)
  · simpa only [map_mul, map_pow, hux, hx, ht] using hga
  · simpa only [map_mul, map_pow, map_sub, map_one, hvy, hy, ht] using hhb

/-- §8 of `notes/rational-general.md` (WP5). A sample over powers of two recovers a
representative with the required complement class. -/
theorem pairLift_of_sample (hL : Algebra.trdeg l L = 1) (el : IsIntegrallyClosedIn l L)
    (hs : 0 < s) : ∃ t : L, PairLift ψ s f t := by
  obtain ⟨n, g, h, hn, hg, hh⟩ :=
    PhaseRelationProof.exists_pair_representatives (ψ (ratCls f)) (ψ (ratCls (1 - f)))
  obtain ⟨d, p, hd, hp, he⟩ := exists_nat_scale hs
  let N := d * n
  let m := p * n
  have hN : 0 < N := Nat.mul_pos hd hn
  have hm : 0 < m := Nat.mul_pos hp hn
  have hscale : (m : ℚ) = N * s := by
    simp only [m, N, Nat.cast_mul, he]
    ring
  have hgp : ratCls ((g ^ d : Lˣ) : L) = N • ψ (ratCls f) := by
    rw [Units.val_pow_eq_pow_val, ratCls_pow, hg, smul_smul]
  have hhp : ratCls ((h ^ d : Lˣ) : L) = N • ψ (ratCls (1 - f)) := by
    rw [Units.val_pow_eq_pow_val, ratCls_pow, hh, smul_smul]
  obtain ⟨t, u, v, _, ht, hu, hv, hgt, hht⟩ :=
    recover_in_adjoin σ hc hU S hL el hm hscale hgp hhp
  have ht₀ := ht.ne_zero
  have ht₁ : t ≠ 1 := fun h ↦ ht (h ▸ isAlgebraic_one)
  have hcls (w : lˣ) (hw : IsOfFinOrder w) {x : L} (hx : x ≠ 0) :
      ratCls (algebraMap l L (w : l) * x ^ m) = m • ratCls x := by
    have hw₀ := (map_ne_zero (algebraMap l L)).2 w.ne_zero
    obtain ⟨a, ha, hpow⟩ := hw.exists_pow_eq_one
    have hwcls : ratCls (algebraMap l L (w : l)) = 0 :=
      (ratCls_eq_zero_iff hw₀).2 ⟨a, ha.ne', by
        simpa only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one]
          using congrArg (fun z : lˣ ↦ algebraMap l L (z : l)) hpow⟩
    rw [ratCls_mul hw₀ (pow_ne_zero _ hx), hwcls, zero_add, ratCls_pow]
  have hcanc {a b : VQ L} (hab : N • a = N • b) : a = b := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at hab
    have hN₀ : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    simpa only [smul_smul, inv_mul_cancel₀ hN₀, one_smul] using
      congrArg (fun v : VQ L ↦ (N : ℚ)⁻¹ • v) hab
  refine ⟨t, ht₀, ht₁, hcanc ?_, hcanc ?_⟩
  · rw [nsmul_eq_of_scale hscale, ← hgp, hgt]
    exact hcls u hu ht₀
  · rw [nsmul_eq_of_scale hscale, ← hhp, hht]
    exact hcls v hv (sub_ne_zero.mpr (Ne.symm ht₁))

/-- §9 of `notes/rational-general.md` (WP5). Lifts of a parameter and its constant translate
satisfy exact translation under the same sample. -/
theorem translate_of_sample (hs : 0 < s) {t t' : L} (c : k)
    (ht : PairLift ψ s f t) (ht' : PairLift ψ s (f + algebraMap k K c) t') :
    t' = t + algebraMap l L (σ c) := by
  let : CharZero k := (i.comp σ.toRingHom).charZero
  let e : ℕ → k := fun n ↦ (2 : k) ^ n
  let e' : ℕ → k := fun n ↦ e n + c
  have he : Function.Injective e := two_pow_injective k
  have he' : Function.Injective e' := fun _ _ h ↦ he (add_right_cancel h)
  obtain ⟨N, m, _, hm, hscale⟩ := exists_nat_scale hs
  let T : Ω U := ((fun n : ℕ ↦ (2 : D) ^ n) : ℕ → D)
  let d := PolynomialPair.constHom U D (i (σ c))
  have hT : Transcendental (H U) T := transcendental_two_pow U hU
  have hd : IsAlgebraic (H U) d :=
    isAlgebraic_algebraMap (⟨d, ground_le_H U (constants_le_ground U ⟨_, rfl⟩)⟩ : H U)
  have hT' : Transcendental (H U) (T + d) := fun h ↦ hT (by
    simpa only [add_sub_cancel_right] using h.sub hd)
  have heT : (((fun n ↦ i (σ (e n))) : ℕ → D) : Ω U) = T := germ_sigma_two_pow U i σ
  have heT' : (((fun n ↦ i (σ (e' n))) : ℕ → D) : Ω U) = T + d := by
    rw [← heT]
    simp only [e', map_add]
    rfl
  have hover' (n : ℕ) : Over (S.Q n) (f + algebraMap k K c) (e' n) := by
    change (S.Q n).val.valuation ((f + algebraMap k K c) - algebraMap k K (e n + c)) < 1
    rw [map_add (algebraMap k K), add_sub_add_right_eq_sub]
    exact S.over n
  have hJt := sampled_pairLift_eq σ hc hm hscale S.extends_i S.eval_J S.rule ht e
    (eventually_ne_of_injective he hU 0) (eventually_ne_of_injective he hU 1) S.over (heT.symm ▸ hT)
  have hJt' := sampled_pairLift_eq σ hc hm hscale S.extends_i S.eval_J S.rule ht' e'
    (eventually_ne_of_injective he' hU 0) (eventually_ne_of_injective he' hU 1) hover'
    (heT'.symm ▸ hT')
  apply S.J.injective
  rw [map_add, hJt, heT, hJt', heT']
  exact congrArg (T + ·) (RingHom.congr_fun S.const_J (σ c)).symm

end Pencil

end MilnorAlgDep.Kronecker.RationalGeneral

namespace MilnorAlgDep.Kronecker.RationalCurve

open Filter TauCeti
open RationalGeneral (recover_in_adjoin pairLift_of_sample translate_of_sample sample_of_curve)
open RationalGeneral.PencilLiftProof (two_pow_injective)

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- Lemma 8 of `notes/rational-curves.md` (WP4). The two representatives
are powers of a transcendental function and its complement, up to roots of unity. -/
theorem recover_powers [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (σ : k ≃+* l)
    {s : ℚ} (hc : ∀ x : k, C.α (ratCls x) = s • ratCls (σ x))
    {f : K} (hf : f ∉ (algebraMap k K).fieldRange) {g h : Lˣ} {N m : ℕ}
    (hm : 0 < m) (he : (m : ℚ) = N * s)
    (hg : ratCls (g : L) = N • ψ (ratCls f))
    (hh : ratCls (h : L) = N • ψ (ratCls (1 - f))) :
    ∃ (t : L) (u v : lˣ), Transcendental l t ∧ IsOfFinOrder u ∧ IsOfFinOrder v ∧
      (g : L) = algebraMap l L (u : l) * t ^ m ∧
      (h : L) = algebraMap l L (v : l) * (1 - t)^m := by
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  let i : l →+* D := (IsAlgClosed.lift : l →ₐ[ℚ] D).toRingHom
  obtain ⟨S⟩ := sample_of_curve hK hL ek C hf (two_pow_injective k) i U hU
  obtain ⟨t, u, v, _, ht, hu, hv, hgt, hht⟩ :=
    recover_in_adjoin σ hc hU S hL.trdeg_eq_one el hm he hg hh
  exact ⟨t, u, v, ht, hu, hv, hgt, hht⟩

/-- Lemma 8 of `notes/rational-curves.md` (WP4). A nonconstant function
admits a lift of its rational classes for the positive orientation. -/
theorem exists_pairLift [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (σ : k ≃+* l)
    {s : ℚ} (hs : 0 < s) (hc : ∀ x : k, C.α (ratCls x) = s • ratCls (σ x))
    {f : K} (hf : f ∉ (algebraMap k K).fieldRange) : ∃ t : L, PairLift ψ s f t := by
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  let i : l →+* D := (IsAlgClosed.lift : l →ₐ[ℚ] D).toRingHom
  obtain ⟨S⟩ := sample_of_curve hK hL ek C hf (two_pow_injective k) i U hU
  exact pairLift_of_sample σ hc hU S hL.trdeg_eq_one el hs

/-- Lemma 9 of `notes/rational-curves.md` (WP4). Lifts are equivariant
for translations by constants. The translation by zero gives uniqueness. -/
theorem translate_pairLift [CharZero k] [CharZero l] [Algebra.IsAlgebraic ℚ l]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (ek : IsIntegrallyClosedIn k K)
    {ψ : VQ K ≃ₗ[ℚ] VQ L} (C : Horizontal (k := k) (l := l) ψ) (σ : k ≃+* l)
    {s : ℚ} (hs : 0 < s) (hc : ∀ x : k, C.α (ratCls x) = s • ratCls (σ x))
    {f : K} (hf : f ∉ (algebraMap k K).fieldRange) {t t' : L} (c : k)
    (ht : PairLift ψ s f t) (ht' : PairLift ψ s (f + algebraMap k K c) t') :
    t' = t + algebraMap l L (σ c) := by
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  let i : l →+* D := (IsAlgClosed.lift : l →ₐ[ℚ] D).toRingHom
  obtain ⟨S⟩ := sample_of_curve hK hL ek C hf (two_pow_injective k) i U hU
  exact translate_of_sample σ hc hU S hs c ht ht'

end MilnorAlgDep.Kronecker.RationalCurve
