module

public import MilnorAlgDep.Heights.RationalInputs
public import MilnorAlgDep.Heights.SplitPrimes

/-!
# Rigidity of the number-field height scale

A positive similarity of normalized heights has scale one. The finite-place weights recover
the fibres over rational primes, and the product formula determines their sums at unramified
primes. This strengthens A1 of `notes/heights.md`, outside the blueprint.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField PrimePlaces
open scoped NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

namespace Scale

/-- The type of rational primes. -/
private abbrev RationalPrime := {p : ℕ // p.Prime}

/-- The rational prime below a finite place, obtained by contracting its ideal. -/
private def primeBelow (v : FinitePlace K) : RationalPrime :=
  have : NeZero v.maximalIdeal.asIdeal := ⟨v.maximalIdeal.ne_bot⟩
  ⟨(v.maximalIdeal.asIdeal.under ℤ).absNorm, Nat.absNorm_under_prime v.maximalIdeal.asIdeal⟩

/-- A rational prime labels a place precisely when it equals the prime below it. -/
private theorem over_iff_primeBelow (v : FinitePlace K) (p : RationalPrime) :
    Over v p.val ↔ primeBelow v = p := by
  rw [over_iff]
  change (primeBelow v).val = p.val ↔ _
  exact Subtype.ext_iff.symm

/-- The projection from finite places onto rational primes is surjective. -/
private theorem primeBelow_surjective : Function.Surjective (primeBelow (K := K)) := by
  intro p
  obtain ⟨v, hv⟩ := exists_over_prime (K := K) p.property
  exact ⟨v, (over_iff_primeBelow v p).mp hv⟩

/-- A finite-place weight is the inertia degree times the normalized log of its rational prime. -/
private theorem weight_eq (v : FinitePlace K) :
    weight v = (v.maximalIdeal.asIdeal.inertiaDeg ℤ : ℝ) *
      (Real.log (primeBelow v).val / Module.finrank ℚ K) := by
  have : v.maximalIdeal.asIdeal.LiesOver (Ideal.span {((primeBelow v).val : ℤ)}) :=
    (over_iff_primeBelow v (primeBelow v)).mpr rfl
  have hnorm : normAt v = (primeBelow v).val ^ v.maximalIdeal.asIdeal.inertiaDeg ℤ :=
    (Ideal.pow_inertiaDeg (primeBelow v).val v.maximalIdeal.asIdeal).symm
  rw [weight, hnorm, Nat.cast_pow, Real.log_pow, mul_div_assoc]

/-- A positive integral relation between logarithms of rational primes identifies the primes. -/
private theorem prime_eq_of_mul_log_eq {p q : RationalPrime} {m n : ℕ}
    (hm : m ≠ 0) (hn : n ≠ 0)
    (h : (m : ℝ) * Real.log p.val = (n : ℝ) * Real.log q.val) : p = q := by
  have hpow : p.val ^ m = q.val ^ n := by
    apply Nat.cast_injective (R := ℝ)
    simp only [Nat.cast_pow]
    apply Real.log_injOn_pos (pow_pos (Nat.cast_pos.mpr p.property.pos) _)
      (pow_pos (Nat.cast_pos.mpr q.property.pos) _)
    simpa only [Real.log_pow] using h
  exact Subtype.ext (p.property.pow_inj' q.property hm hn hpow).1

/-- Two finite-place weights are commensurable exactly when they lie over the same prime. -/
private theorem primeBelow_eq_iff (v w : FinitePlace K) :
    primeBelow v = primeBelow w ↔
      ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧ (m : ℝ) * weight v = (n : ℝ) * weight w := by
  let f := v.maximalIdeal.asIdeal.inertiaDeg ℤ
  let g := w.maximalIdeal.asIdeal.inertiaDeg ℤ
  have hf : f ≠ 0 := (v.maximalIdeal.asIdeal.inertiaDeg_pos ℤ).ne'
  have hg : g ≠ 0 := (w.maximalIdeal.asIdeal.inertiaDeg_pos ℤ).ne'
  rw [weight_eq v, weight_eq w]
  change _ ↔ ∃ m n : ℕ, m ≠ 0 ∧ n ≠ 0 ∧
    (m : ℝ) * (f * (Real.log (primeBelow v).val / Module.finrank ℚ K)) =
      n * (g * (Real.log (primeBelow w).val / Module.finrank ℚ K))
  constructor
  · intro h
    exact ⟨g, f, hg, hf, by rw [h, ← mul_assoc, ← mul_assoc, mul_comm (g : ℝ) f]⟩
  · rintro ⟨m, n, hm, hn, h⟩
    apply prime_eq_of_mul_log_eq (mul_ne_zero hm hf) (mul_ne_zero hn hg)
    have hd : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
    simp only [← mul_div_assoc, ← mul_assoc] at h
    simpa only [Nat.cast_mul] using (div_left_inj₀ hd).mp h

/-- An equivalence scaling all weights induces an equivalence of the rational primes. -/
private theorem exists_primeEquiv (e : FinitePlace K ≃ FinitePlace L) {c : ℝ} (hc : c ≠ 0)
    (he : ∀ v, weight (e v) = c * weight v) :
    ∃ ρ : RationalPrime ≃ RationalPrime, ∀ v, ρ (primeBelow v) = primeBelow (e v) := by
  have hf (v w : FinitePlace K) : primeBelow (e v) = primeBelow (e w) ↔
      primeBelow v = primeBelow w := by
    rw [primeBelow_eq_iff, primeBelow_eq_iff, he, he]
    simp only [mul_left_comm _ c, mul_right_inj' hc]
  let above : RationalPrime → FinitePlace K := fun p ↦ (primeBelow_surjective p).choose
  have habove (p : RationalPrime) : primeBelow (above p) = p :=
    (primeBelow_surjective p).choose_spec
  let rho (p : RationalPrime) := primeBelow (e (above p))
  have hrho (v : FinitePlace K) : rho (primeBelow v) = primeBelow (e v) :=
    (hf _ _).mpr (habove _)
  have hinj : Function.Injective rho := by
    intro p q h
    exact (habove p).symm.trans (((hf _ _).mp h).trans (habove q))
  have hsurj : Function.Surjective rho := by
    intro q
    obtain ⟨w, hw⟩ := primeBelow_surjective (K := L) q
    obtain ⟨v, rfl⟩ := e.surjective w
    exact ⟨primeBelow v, (hrho v).trans hw⟩
  exact ⟨Equiv.ofBijective rho ⟨hinj, hsurj⟩, hrho⟩

-- TODO(move): Adapted from RationalInputs.nat_ord, using primeBelow when Over v q fails.
/-- An unramified rational prime has order one above it and order zero elsewhere. -/
private theorem nat_ord {q : ℕ} (hq : q.Prime) (hg : Good K q)
    (v : FinitePlace K) [Decidable (Over v q)] :
    ordAt v (natUnit K q hq.ne_zero) = if Over v q then 1 else 0 := by
  let P := v.maximalIdeal.asIdeal
  let z : 𝓞 K := q
  have hz : z ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hval : valAt v (natUnit K q hq.ne_zero : K) = v.maximalIdeal.intValuation z := by
    change valAt v (q : K) = _
    rw [← map_natCast (algebraMap (𝓞 K) K), v.maximalIdeal.valuation_of_algebraMap]
  by_cases h : Over v q
  · have : P.IsPrime := v.maximalIdeal.isPrime
    have : P.LiesOver (Ideal.span {(q : ℤ)}) := h
    have hspan : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 K)) = Ideal.span {z} := by
      simp [Ideal.map_span, z]
    have hmul := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(q : ℤ)}) P
      (by rw [hspan]; simpa using hz)
    rw [ite_eq_left h]
    change -WithZero.log (valAt v (natUnit K q hq.ne_zero : K)) = 1
    rw [hval, v.maximalIdeal.intValuation_eq_exp_neg_multiplicity hz, WithZero.log_exp,
      ← hspan, ← hmul, hg v h]
    rfl
  · have hnot : z ∉ P := by
      intro hzP
      have hmem : (((q : ℤ) : 𝓞 K)) ∈ P := by simpa [z] using hzP
      have hdvd : (primeBelow v).val ∣ q := Int.natCast_dvd_natCast.mp
        (Int.cast_mem_ideal_iff.mp hmem)
      exact h ((over_iff_primeBelow v ⟨q, hq⟩).mpr
        (Subtype.ext (((Nat.dvd_prime hq).mp hdvd).resolve_left (primeBelow v).property.ne_one)))
    have he := (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff
      (v := v.maximalIdeal) (x := z)).mpr hnot
    simp [ordAt, hval, he, h]

open Classical in
/-- The product formula gives the total finite-place weight over an unramified prime. -/
private theorem sum_weight_over (p : RationalPrime) (hp : Good K p.val) :
    (∑ᶠ v : FinitePlace K, if Over v p.val then weight v else 0) = Real.log p.val := by
  let x := natUnit K p.val p.property.ne_zero
  have hcoord := coord_support_sum K x
  have hfin : Function.HasFiniteSupport (coord K x ∘ Sum.inl) :=
    hcoord.1.preimage Sum.inl_injective.injOn
  have harch : (∑ w : InfinitePlace K, coord K x (.inr w)) = Real.log p.val := by
    simp only [x, coord, natUnit, Units.val_mk0, InfinitePlace.map_natCast, mul_div_assoc]
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
  have hlocal (v : FinitePlace K) :
      (if Over v p.val then weight v else 0) = -coord K x (.inl v) := by
    rw [(finite_coord v).2.2]
    dsimp only [x]
    rw [nat_ord p.property hp v]
    split_ifs <;> simp
  have hzero := hcoord.2
  rw [Coordinates.finsum_places K _ hfin, harch] at hzero
  calc
    _ = ∑ᶠ v : FinitePlace K, (-1 : ℝ) * coord K x (.inl v) := by
      simp only [neg_one_mul, hlocal]
    _ = Real.log p.val := by
      rw [← mul_finsum, neg_one_mul]
      exact neg_eq_of_add_eq_zero_right hzero

/-- Comparing unramified fibres under a place correspondence scales the logarithms of primes. -/
private theorem log_prime_eq (e : FinitePlace K ≃ FinitePlace L) (ρ : RationalPrime ≃ RationalPrime)
    {c : ℝ} (he : ∀ v, weight (e v) = c * weight v)
    (hρ : ∀ v, ρ (primeBelow v) = primeBelow (e v))
    (p : RationalPrime) (hp : Good K p.val) (hq : Good L (ρ p).val) :
    Real.log (ρ p).val = c * Real.log p.val := by
  classical
  have hOver (v : FinitePlace K) : Over (e v) (ρ p).val ↔ Over v p.val := by
    rw [over_iff_primeBelow, over_iff_primeBelow, ← hρ, ρ.apply_eq_iff_eq]
  rw [← sum_weight_over (K := L) (ρ p) hq, ← sum_weight_over p hp, mul_finsum,
    ← finsum_comp_equiv e]
  congr 1
  funext v
  change (if Over (e v) (ρ p).val then weight (e v) else 0) =
    c * (if Over v p.val then weight v else 0)
  rw [hOver, he]
  split_ifs <;> simp

/-- A permutation of the rational primes cannot increase every prime beyond a cutoff. -/
private theorem not_eventually_increases (ρ : RationalPrime ≃ RationalPrime) (B : ℕ) :
    ¬ ∀ p : RationalPrime, B < p.val → p.val < (ρ p).val := by
  intro h
  obtain ⟨P, hPB, hP⟩ := Nat.exists_infinite_primes (B + 1)
  have hBP : B < P := hPB
  let s : Set RationalPrime := {p | p.val ≤ P}
  have hs : s.Finite := (Set.finite_le_nat P).preimage Subtype.val_injective.injOn
  have hm : Set.MapsTo ρ.symm s s := by
    intro p hp
    change p.val ≤ P at hp
    change (ρ.symm p).val ≤ P
    by_contra! hlarge
    have hh := h (ρ.symm p) (hBP.trans hlarge)
    rw [ρ.apply_symm_apply] at hh
    exact hlarge.not_ge (hh.le.trans hp)
  have hsurj := ((hs.injOn_iff_bijOn_of_mapsTo hm).mp ρ.symm.injective.injOn).surjOn
  have hPs : (⟨P, hP⟩ : RationalPrime) ∈ s := by
    change P ≤ P
    exact le_rfl
  obtain ⟨q, hq, heq⟩ := hsurj hPs
  have hq' : ρ ⟨P, hP⟩ = q := (congrArg ρ heq.symm).trans (ρ.apply_symm_apply q)
  exact (h ⟨P, hP⟩ hBP).not_ge (hq' ▸ hq : (ρ ⟨P, hP⟩).val ≤ P)

/-- The discriminant excludes only finitely many primes, so the weight scale is at most one. -/
private theorem scale_le_one (e : FinitePlace K ≃ FinitePlace L) {c : ℝ} (hc : 0 < c)
    (he : ∀ v, weight (e v) = c * weight v) : c ≤ 1 := by
  obtain ⟨ρ, hρ⟩ := exists_primeEquiv e hc.ne' he
  let bad : Set RationalPrime := {p | p.val ≤ badModulus L}
  have hbad : bad.Finite := (Set.finite_le_nat _).preimage Subtype.val_injective.injOn
  obtain ⟨B, hB⟩ := (hbad.image (fun p ↦ (ρ.symm p).val)).bddAbove
  by_contra! hlarge
  apply not_eventually_increases ρ (max B (badModulus K))
  intro p hp
  have hdK : ¬ p.val ∣ badModulus K := fun hd ↦
    ((le_max_right _ _).trans_lt hp).not_ge
      (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) hd)
  have hdL : ¬ (ρ p).val ∣ badModulus L := by
    intro hd
    have hmem : ρ p ∈ bad := Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero L)) hd
    exact ((le_max_left _ _).trans_lt hp).not_ge
      (hB ⟨ρ p, hmem, congrArg Subtype.val (ρ.symm_apply_apply p)⟩)
  have hlog := log_prime_eq e ρ he hρ p (prime_good p.property hdK)
    (prime_good (ρ p).property hdL)
  have hpos := Real.log_pos (Nat.one_lt_cast.mpr p.property.one_lt)
  have hlt : Real.log p.val < Real.log (ρ p).val := by
    rw [hlog]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hlarge hpos
  exact Nat.cast_lt.mp ((Real.log_lt_log_iff (Nat.cast_pos.mpr p.property.pos)
    (Nat.cast_pos.mpr (ρ p).property.pos)).mp hlt)

end Scale

/-- A positive-scale place match has scale one and equal field degrees, and preserves every
finite-place norm and the rational prime below it. -/
theorem scale_eq_one_of_matches {u : G K ≃* G L} {c : ℝ} (hc : 0 < c)
    {a : PlaceAction K L} (ha : Matches u c a) :
    c = 1 ∧ Module.finrank ℚ K = Module.finrank ℚ L ∧
      ∀ v : FinitePlace K, normAt (a.fin v) = normAt v ∧
        ∀ p : ℕ, Over (a.fin v) p ↔ Over v p := by
  have hweight (v : FinitePlace K) : weight (a.fin v) = c * weight v :=
    (matched_orders hc ha v).1
  have hweight_inv (w : FinitePlace L) : weight (a.fin.symm w) = c⁻¹ * weight w := by
    have hw := hweight (a.fin.symm w)
    rw [a.fin.apply_symm_apply] at hw
    rw [hw, inv_mul_cancel_left₀ hc.ne']
  have hle := Scale.scale_le_one a.fin hc hweight
  have hge : 1 ≤ c := by
    have hinv := Scale.scale_le_one a.fin.symm (inv_pos.mpr hc) hweight_inv
    exact (inv_le_one₀ hc).mp hinv
  have hscale := hle.antisymm hge
  subst c
  obtain ⟨N, _, _, _, ⟨i⟩, ⟨j⟩⟩ := common_normal K L
  exact ⟨rfl, degree_norms i j (infinite_split N).nonempty ha⟩

/-- A positive similarity of normalized absolute heights has scale one and equal field degrees. -/
theorem scale_eq_one (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    c = 1 ∧ Module.finrank ℚ K = Module.finrank ℚ L := by
  obtain ⟨a, ha, _⟩ := places_of_height u hc h
  obtain ⟨hscale, hdegree, _⟩ := scale_eq_one_of_matches hc ha
  exact ⟨hscale, hdegree⟩

/-- A positive similarity of normalized absolute heights preserves those heights. -/
theorem height_eq_of_scaled_height (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∀ x, height L le_rfl (u x) = height K le_rfl x := by
  simpa only [(scale_eq_one u hc h).1, one_mul] using h

/-- A positive similarity of normalized absolute heights has a unique unit-scale place action. -/
theorem places_of_scaled_height (u : G K ≃* G L) {c : ℝ} (hc : 0 < c)
    (h : ∀ x, height L le_rfl (u x) = c * height K le_rfl x) :
    ∃! a : PlaceAction K L, Matches u 1 a :=
  places_of_height_preserving u (height_eq_of_scaled_height u hc h)

end MilnorAlgDep.Heights
