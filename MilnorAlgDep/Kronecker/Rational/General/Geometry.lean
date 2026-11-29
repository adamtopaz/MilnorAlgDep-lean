module

public import MilnorAlgDep.Kronecker.Rational.General.Interfaces
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Valuation.Algebraic
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-!
# Valuation geometry in transcendence degree one

The value line, residue fields and fibres in Blueprint Lemmas 12.2 and 12.4 and Proposition 12.3.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open RationalCurve Polynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- Blueprint Lemmas 12.2 and 12.4. In transcendence degree one over the base, a
transcendental parameter generates a subfield over which the field is algebraic. -/
theorem algebraic_over_parameter (hK : Algebra.trdeg k K = 1) {f : K}
    (hf : Transcendental k f) : Algebra.IsAlgebraic (IntermediateField.adjoin k {f}) K := by
  have hind : AlgebraicIndependent k (fun _ : Unit ↦ f) :=
    algebraicIndependent_unique_type_iff.mpr hf
  have hb := hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hK])
  have hrange : Set.range (fun _ : Unit ↦ f) = {f} := Set.range_const
  exact hrange ▸ hb.isAlgebraic_field

/-- Blueprint Lemma 12.2. Every constant fibre of a transcendental parameter
has a point. -/
theorem exists_over {f : K} (hf : Transcendental k f) (e : k) :
    ∃ Q : Point k K, Over Q f e := by
  have htr : Transcendental k (f - algebraMap k K e) := by
    intro ha
    apply hf
    simpa using (ha.isIntegral.add (isIntegral_algebraMap (R := k) (A := K) (x := e))).isAlgebraic
  obtain ⟨R, hR, -, hsmall⟩ := exists_valuationSubring_of_transcendental htr
  have hproper : R ≠ ⊤ := by
    rw [Ne, ValuationSubring.eq_top_iff, not_not]
    exact (Valuation.isNontrivial_iff_exists_lt_one R.valuation).mpr ⟨_, htr.ne_zero, hsmall⟩
  exact ⟨⟨R, hproper, ⟨fun _ hx ↦ ValuationExt.valuation_algebraMap_eq_one hR hx⟩⟩, hsmall⟩

/-- Blueprint Lemma 12.2. In transcendence degree one over the base, every value at a
point is commensurable with the value of a chosen nonzero element of its maximal ideal. -/
theorem value_commensurable (hK : Algebra.trdeg k K = 1) (P : Point k K)
    (t : Kˣ) (ht : P.val.valuation t < 1) (x : Kˣ) :
    ∃ (n : ℕ) (j : ℤ), 0 < n ∧ P.val.valuation x ^ n = P.val.valuation t ^ j := by
  -- Use the inverse parameter so the highest-degree term controls the valuation.
  let s : K := (t : K)⁻¹
  have ht₀ := P.val.valuation.ne_zero_iff.mpr t.ne_zero
  have hs_inv : P.val.valuation s = (P.val.valuation t)⁻¹ := map_inv₀ _ _
  have hs : 1 < P.val.valuation s := hs_inv ▸ (one_lt_inv₀ ht₀.pos).mpr ht
  have hs_tr := P.val.valuation.transcendental_of_ne_one k s (inv_ne_zero t.ne_zero) hs.ne'
  let E := IntermediateField.adjoin k {s}
  have : Algebra.IsAlgebraic E K := algebraic_over_parameter hK hs_tr
  obtain ⟨n, a, hn, -, ha⟩ :=
    P.val.valuation.exists_map_pow_eq_map_algebraMap_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic (R := E) (x : K))
  obtain ⟨p, q, hpq⟩ := (IntermediateField.mem_adjoin_simple_iff k (a : K)).mp a.property
  have hval : P.val.valuation x ^ n =
      P.val.valuation (aeval s p) / P.val.valuation (aeval s q) := by
    change P.val.valuation x ^ n = P.val.valuation (a : K) at ha
    rwa [hpq, map_div₀] at ha
  have hnonzero : P.val.valuation (aeval s p) / P.val.valuation (aeval s q) ≠ 0 :=
    hval ▸ pow_ne_zero n (P.val.valuation.ne_zero_iff.mpr x.ne_zero)
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hnonzero
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hnonzero
  refine ⟨n, (q.natDegree : ℤ) - p.natDegree, hn, ?_⟩
  rw [hval, valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X s hs hp,
    valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X s hs hq,
    hs_inv, inv_pow, inv_pow, inv_div_inv, zpow_sub₀ ht₀, zpow_natCast, zpow_natCast]

/-- A power equality in the value group gives the corresponding equality of rational values. -/
private theorem Geometry.nsmul_value_eq_zsmul (P : Point k K) (x t : Kˣ) (n : ℕ) (j : ℤ)
    (h : P.val.valuation x ^ n = P.val.valuation t ^ j) :
    n • vq P (ratCls (x : K)) = j • vq P (ratCls (t : K)) := by
  let z := x ^ n / t ^ j
  have hz : P.val.valuation (z : K) = 1 := by
    simp only [z, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
      map_div₀, map_pow, map_zpow₀, h]
    exact div_self (zpow_ne_zero j (P.val.valuation.ne_zero_iff.mpr t.ne_zero))
  have hzero := (vq_eq_zero P z).mpr hz
  simpa only [z, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val,
    ratCls_div (pow_ne_zero n x.ne_zero) (zpow_ne_zero j t.ne_zero),
    ratCls_pow, ratCls_zpow t.ne_zero, map_sub, map_nsmul, map_zsmul, sub_eq_zero] using hzero

/-- Blueprint Lemma 12.2 and Proposition 12.3. In transcendence degree one over the
base, the rational value group of a point admits a positive coordinate. -/
theorem coordinate_nonempty (hK : Algebra.trdeg k K = 1) (P : Point k K) :
    Nonempty (Coordinate P) := by
  obtain ⟨t, ht⟩ := P.exists_small_unit
  let v := vq P (ratCls (t : K))
  have hv : v ≠ 0 := fun h ↦ ht.ne ((vq_eq_zero P t).mp h)
  let m : ℚ →ₗ[ℚ] G P := (LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight v
  have hm : ∀ r : ℚ, m r = r • v := fun _ ↦ rfl
  have hinj : Function.Injective m := fun _ _ h ↦ (smul_left_inj hv).mp h
  have hsurj : Function.Surjective m := by
    intro w
    obtain ⟨N, x, -, hx⟩ := VOf.exists_eq_inv_smul_cls w
    obtain ⟨n, j, hn, hvalue⟩ := value_commensurable hK P t ht x
    have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    have hc := Geometry.nsmul_value_eq_zsmul P x t n j hvalue
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
      ← eq_inv_smul_iff₀ hnq, smul_smul] at hc
    refine ⟨(N : ℚ)⁻¹ * ((n : ℚ)⁻¹ * (j : ℚ)), ?_⟩
    rw [hm, ← smul_smul, ← hc]
    simpa only [ratCls_units, Tame.val_cls] using hx.symm
  let d := (LinearEquiv.ofBijective m ⟨hinj, hsurj⟩).symm
  have hdt : d v = 1 := by
    have h : d.symm 1 = v := by
      change m 1 = v
      rw [hm, one_smul]
    rw [← h, d.apply_symm_apply]
  refine ⟨⟨d, fun x ↦ ?_⟩⟩
  obtain ⟨n, j, hn, hvalue⟩ := value_commensurable hK P t ht x
  have hline := congrArg d (Geometry.nsmul_value_eq_zsmul P x t n j hvalue)
  change d (n • vq P (ratCls (x : K))) = d (j • v) at hline
  rw [map_nsmul, map_zsmul, hdt, nsmul_eq_mul, zsmul_eq_mul, mul_one] at hline
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  calc
    0 < d (vq P (ratCls (x : K))) ↔ 0 < (n : ℚ) * d (vq P (ratCls (x : K))) :=
      (mul_pos_iff_of_pos_left hnq).symm
    _ ↔ 0 < j := by rw [hline]; exact Int.cast_pos
    _ ↔ P.val.valuation t ^ j < 1 :=
      (zpow_lt_one_iff_right_of_lt_one₀ (P.val.valuation.ne_zero_iff.mpr t.ne_zero).pos ht).symm
    _ ↔ P.val.valuation x < 1 := by
      rw [← hvalue, pow_lt_one_iff_of_nonneg zero_le hn.ne']

/-- Evaluating a polynomial over the base stays compatible with inclusion into the field. -/
private theorem Geometry.aeval_coe (P : Point k K) (y : P.val) (p : k[X]) :
    (aeval y p : K) = aeval (y : K) p :=
  (aeval_algHom_apply (IsScalarTower.toAlgHom k P.val K) y p).symm

/-- Reduction commutes with evaluation of a polynomial over the base. -/
private theorem Geometry.residue_aeval (P : Point k K) (y : P.val) (p : k[X]) :
    IsLocalRing.residue P.val (aeval y p) = aeval (IsLocalRing.residue P.val y) p :=
  (aeval_algHom_apply (IsScalarTower.toAlgHom k P.val (κ P)) y p).symm

/-- A regular element with nonzero residue can serve as a denominator in the valuation ring. -/
private theorem Geometry.div_mem_of_residue_ne_zero (P : Point k K) (a b : P.val)
    (hb : IsLocalRing.residue P.val b ≠ 0) : (a : K) / (b : K) ∈ P.val := by
  have hunit := (IsLocalRing.residue_ne_zero_iff_isUnit b).mp hb
  have hval : P.val.valuation (b : K) = 1 := (P.val.valuation_eq_one_iff b).mp hunit
  rw [← P.val.valuation_le_one_iff, map_div₀, hval, div_one]
  exact P.val.valuation_le_one a

/-- Blueprint Lemma 12.2. For a field of transcendence degree one over the base,
the residue field at a point is algebraic over the base. -/
theorem residue_algebraic (hK : Algebra.trdeg k K = 1) (P : Point k K) :
    Algebra.IsAlgebraic k (κ P) := by
  constructor
  intro z
  by_contra hz
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective (R := P.val) z
  have htr : Transcendental k (y : K) := by
    intro ha
    obtain ⟨p, hp, hpy⟩ := ha
    have heval : aeval y p = 0 := by
      apply Subtype.val_injective
      change (aeval y p : K) = 0
      rwa [Geometry.aeval_coe]
    exact hz ⟨p, hp, by rw [← Geometry.residue_aeval, heval, map_zero]⟩
  let E := IntermediateField.adjoin k {(y : K)}
  -- Every nonzero polynomial in the lift has nonzero residue, so its inverse is regular.
  have hE (r : E) : algebraMap E K r ∈ P.val := by
    change (r : K) ∈ P.val
    obtain ⟨p, q, hr⟩ := (IntermediateField.mem_adjoin_simple_iff k (r : K)).mp r.property
    rw [hr, ← Geometry.aeval_coe P y, ← Geometry.aeval_coe P y]
    by_cases hq : q = 0
    · simp [hq]
    apply Geometry.div_mem_of_residue_ne_zero
    rw [Geometry.residue_aeval]
    exact fun hzero ↦ hz ⟨q, hq, hzero⟩
  have : Algebra.IsAlgebraic E K := algebraic_over_parameter hK htr
  obtain ⟨t, ht⟩ := P.exists_small_unit
  exact ht.ne (ValuationExt.valuation_eq_one_of_isAlgebraic hE
    (Algebra.IsAlgebraic.isAlgebraic (R := E) (t : K)) t.ne_zero)

/-- Rational classes from the base field have zero value at every horizontal point. -/
theorem vq_eq_zero_of_mem_constants (Q : Point k K) {w : VQ K}
    (hw : w ∈ LinearMap.range (push (algebraMap k K))) : vq Q w = 0 := by
  obtain ⟨c, rfl⟩ := hw
  obtain ⟨n, u, -, rfl⟩ := VOf.exists_eq_inv_smul_cls c
  rw [← ratCls_units, map_smul, push_ratCls, map_smul]
  let y : Kˣ := Units.map (algebraMap k K).toMonoidHom u
  change (n : ℚ)⁻¹ • vq Q (ratCls (y : K)) = 0
  rw [(vq_eq_zero Q y).mpr (Valuation.IsTrivialOn.eq_one _ u.ne_zero), smul_zero]

/-- Blueprint Lemma 12.2 and Proposition 12.3. The intersection of the value kernels consists of
rational constant classes when the base is relatively algebraically closed. -/
theorem constants_iff (ek : IsIntegrallyClosedIn k K) (w : VQ K) :
    w ∈ LinearMap.range (push (algebraMap k K)) ↔ ∀ Q : Point k K, vq Q w = 0 := by
  refine Iff.intro (fun hw Q ↦ vq_eq_zero_of_mem_constants Q hw) ?_
  intro h
  obtain ⟨n, u, hn, hu⟩ := VOf.exists_eq_inv_smul_cls w
  have hall (Q : Point k K) : Q.val.valuation u = 1 := by
    apply (vq_eq_zero Q u).mp
    have hnq : (n : ℚ)⁻¹ ≠ 0 := inv_ne_zero (by exact_mod_cast hn.ne')
    apply (smul_right_injective _ hnq)
    change (n : ℚ)⁻¹ • vq Q (ratCls (u : K)) = (n : ℚ)⁻¹ • (0 : G Q)
    rw [smul_zero, ← map_smul, ratCls_units, ← hu]
    exact h Q
  have ha : IsAlgebraic k (u : K) := by
    by_contra htr
    obtain ⟨Q, hQ⟩ := exists_over (show Transcendental k (u : K) from htr) (0 : k)
    exact (show Q.val.valuation (u : K) < 1 by simpa using hQ).ne (hall Q)
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral ha.isIntegral
  refine ⟨(n : ℚ)⁻¹ • ratCls c, ?_⟩
  rw [map_smul, push_ratCls, hc, ratCls_units, ← hu]

/-- A parameter lifts to the valuation ring at each point over its prescribed base value. -/
private theorem Geometry.lift_over (Q : Point k K) {f : K} {e : k} (hQ : Over Q f e) :
    ∃ y : Q.val, (y : K) = f ∧ IsLocalRing.residue Q.val y = algebraMap k (κ Q) e := by
  let z : Q.val := ⟨f - algebraMap k K e, ValuationExt.mem_of_valuation_lt_one hQ⟩
  have hz : IsLocalRing.residue Q.val z = 0 :=
    (IsLocalRing.residue_eq_zero_iff z).mpr (ValuationExt.mem_maximalIdeal_of_valuation_lt_one hQ)
  refine ⟨z + algebraMap k Q.val e, ?_, ?_⟩
  · change f - algebraMap k K e + algebraMap k K e = f
    exact sub_add_cancel _ _
  · rw [map_add, hz, zero_add]
    rfl

/-- A common polynomial denominator ensures regularity of an algebraic element at every point
over a base value where the denominator is nonzero. -/
private theorem Geometry.exists_denominator {f a : K}
    (ha : IsAlgebraic (IntermediateField.adjoin k {f}) a) :
    ∃ b : k[X], b ≠ 0 ∧ ∀ (e : k), b.eval e ≠ 0 →
      ∀ Q : Point k K, Over Q f e → a ∈ Q.val := by
  let E := IntermediateField.adjoin k {f}
  let p := minpoly E a
  have hfrac (i : ℕ) : ∃ r s : k[X], s ≠ 0 ∧
      (p.coeff i : K) = aeval f r / aeval f s := by
    by_cases h : p.coeff i = 0
    · exact ⟨0, 1, one_ne_zero, by simp [h]⟩
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff k _).mp (p.coeff i).property
    refine ⟨r, s, ?_, hrs⟩
    rintro rfl
    exact h (Subtype.val_injective (by simpa using hrs))
  choose r s hs hcoeff using hfrac
  -- The denominator depends only on the polynomial, so it works at every point over a good value.
  let b := ∏ i ∈ p.support, s i
  refine ⟨b, Finset.prod_ne_zero_iff.mpr (fun i _ ↦ hs i), fun e he Q hQ ↦ ?_⟩
  obtain ⟨y, hy, hyres⟩ := Geometry.lift_over Q hQ
  have hse : ∀ i ∈ p.support, (s i).eval e ≠ 0 := by
    rw [show b.eval e = ∏ j ∈ p.support, (s j).eval e from eval_prod _ _ _] at he
    exact Finset.prod_ne_zero_iff.mp he
  have hlifts : p.map (algebraMap E K) ∈ lifts (algebraMap Q.val K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    by_cases hi : i ∈ p.support
    · have hres : IsLocalRing.residue Q.val (aeval y (s i)) ≠ 0 := by
        rw [Geometry.residue_aeval, hyres, aeval_algebraMap_apply_eq_algebraMap_eval]
        simpa only [map_zero] using (algebraMap k (κ Q)).injective.ne (hse i hi)
      have hmem := Geometry.div_mem_of_residue_ne_zero Q (aeval y (r i)) _ hres
      rw [Geometry.aeval_coe, Geometry.aeval_coe, hy, ← hcoeff] at hmem
      exact ⟨⟨_, hmem⟩, rfl⟩
    · exact ⟨0, by simp [notMem_support_iff.mp hi]⟩
  obtain ⟨q, hq, -, hmonic⟩ := lifts_and_degree_eq_and_monic hlifts
    ((minpoly.monic ha.isIntegral).map (algebraMap E K))
  have hqa : aeval a q = 0 := by
    calc
      aeval a q = aeval a (q.map (algebraMap Q.val K)) := (aeval_map_algebraMap _ _ _).symm
      _ = aeval a p := by rw [hq, aeval_map_algebraMap]
      _ = 0 := minpoly.aeval E a
  obtain ⟨a', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp ⟨q, hmonic, hqa⟩
  exact a'.property

/-- Blueprint Lemma 12.4. Given a transcendental parameter in transcendence degree one
over the base, only finitely many parameter values can have a point where a given
nonzero element fails to be a valuation unit. -/
theorem finite_bad_fibres (hK : Algebra.trdeg k K = 1) {f : K} (hf : Transcendental k f)
    (a : Kˣ) : {e : k | ∃ Q : Point k K, Over Q f e ∧ Q.val.valuation a ≠ 1}.Finite := by
  let E := IntermediateField.adjoin k {f}
  have : Algebra.IsAlgebraic E K := algebraic_over_parameter hK hf
  obtain ⟨b, hb, hreg⟩ := Geometry.exists_denominator
    (Algebra.IsAlgebraic.isAlgebraic (R := E) (a : K))
  obtain ⟨d, hd, hinv⟩ := Geometry.exists_denominator
    (Algebra.IsAlgebraic.isAlgebraic (R := E) ((a : K)⁻¹))
  refine (finite_setOfPred_isRoot (mul_ne_zero hb hd)).subset ?_
  rintro e ⟨Q, hQ, hbad⟩
  by_contra he
  change (b * d).eval e ≠ 0 at he
  rw [eval_mul, mul_ne_zero_iff] at he
  have ha := (Q.val.valuation_le_one_iff _).mpr (hreg e he.1 Q hQ)
  have ha' := (Q.val.valuation_le_one_iff _).mpr (hinv e he.2 Q hQ)
  rw [map_inv₀, inv_le_one₀ (Q.val.valuation.ne_zero_iff.mpr a.ne_zero).pos] at ha'
  exact hbad (le_antisymm ha ha')

end MilnorAlgDep.Kronecker.RationalGeneral
