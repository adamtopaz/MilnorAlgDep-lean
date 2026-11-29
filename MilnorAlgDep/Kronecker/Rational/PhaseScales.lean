module

public import MilnorAlgDep.Kronecker.Rational.PhaseDefs
public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.RingTheory.Localization.Integral

/-!
# Independent powers of two in an ultrapower

Lemma 3 of `notes/rational-curves.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalCurve

open Filter MvPolynomial

/-- A representative of a phase needs to have finite order only on a large set. -/
theorem isPhase_coe_iff (U : Ultrafilter ℕ) (a : ℕ → D) :
    IsPhase U (a : Ω U) ↔ ∀ᶠ n in (U : Filter ℕ), IsOfFinOrder (a n) := by
  classical
  constructor
  · rintro ⟨c, hc, hca⟩
    exact (Germ.coe_eq.1 hca).mono fun n hn ↦ hn ▸ hc n
  · intro ha
    refine ⟨fun n ↦ if IsOfFinOrder (a n) then a n else 1, fun n ↦ ?_, Germ.coe_eq.2 ?_⟩
    · dsimp only
      split_ifs with h
      · exact h
      · exact IsOfFinOrder.one
    · exact ha.mono fun n hn ↦ ite_eq_left hn

/-- Phases are closed under multiplication. -/
theorem IsPhase.mul {U : Ultrafilter ℕ} {x y : Ω U}
    (hx : IsPhase U x) (hy : IsPhase U y) : IsPhase U (x * y) := by
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨fun n ↦ a n * c n, fun n ↦ (ha n).mul (hc n), rfl⟩

/-- Phases are closed under inversion. -/
theorem IsPhase.inv {U : Ultrafilter ℕ} {x : Ω U} (hx : IsPhase U x) : IsPhase U x⁻¹ := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨fun n ↦ (a n)⁻¹, fun n ↦ ?_, rfl⟩
  obtain ⟨m, hm, hp⟩ := (ha n).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, by rw [inv_pow, hp, inv_one]⟩

/-- Phases are closed under natural powers. -/
theorem IsPhase.pow {U : Ultrafilter ℕ} {x : Ω U} (hx : IsPhase U x) (m : ℕ) :
    IsPhase U (x ^ m) := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨fun n ↦ a n ^ m, fun n ↦ (ha n).pow, rfl⟩

/-- Every phase is nonzero in the ultrapower. -/
theorem IsPhase.ne_zero {U : Ultrafilter ℕ} {x : Ω U} (hx : IsPhase U x) : x ≠ 0 := by
  obtain ⟨a, ha, rfl⟩ := hx
  intro h
  obtain ⟨n, hn⟩ := (Germ.coe_eq.1 h).exists
  obtain ⟨m, hm, hp⟩ := (ha n).exists_pow_eq_one
  change a n = 0 at hn
  rw [hn, zero_pow hm.ne'] at hp
  exact zero_ne_one hp

/-- A germ is a phase if a positive power of it is a phase (Lemma 3). -/
theorem IsPhase.of_pow {U : Ultrafilter ℕ} {x : Ω U} {m : ℕ}
    (hx : IsPhase U (x ^ m)) (hm : 0 < m) : IsPhase U x := by
  induction x using Germ.inductionOn with
  | _ a =>
    rw [← Germ.coe_pow, isPhase_coe_iff] at hx
    exact (isPhase_coe_iff U a).2 (hx.mono fun _ hn ↦ hn.of_pow hm.ne')

/-- The diagonal intersection of the phase germs is the roots of unity in `D` (Lemma 3). -/
theorem isPhase_constHom_iff (U : Ultrafilter ℕ) (a : D) :
    IsPhase U (PolynomialPair.constHom U D a) ↔ IsOfFinOrder a := by
  change IsPhase U ((fun _ : ℕ ↦ a) : Ω U) ↔ _
  rw [isPhase_coe_iff, eventually_const]

/-- `H U` is relatively algebraically closed in the ultrapower (Lemma 3). -/
theorem mem_H_of_isAlgebraic {U : Ultrafilter ℕ} {x : Ω U} (hx : IsAlgebraic (H U) x) :
    x ∈ H U := by
  change IsAlgebraic (algebraicClosure (ground U) (Ω U)) x at hx
  exact mem_H_iff.2 (hx.restrictScalars (ground U))

/-- `H U` is closed under extracting positive powers in the ultrapower (Lemma 3). -/
theorem mem_H_of_pow_mem {U : Ultrafilter ℕ} {x : Ω U} {m : ℕ}
    (hm : 0 < m) (hx : x ^ m ∈ H U) : x ∈ H U :=
  mem_H_iff.2 ((mem_H_iff.1 hx).of_pow hm)

/-- Every fixed element of `D` has bounded absolute value across all complex embeddings. -/
private theorem exists_embedding_bound (a : D) : ∃ C : ℝ, ∀ e : D →+* ℂ, ‖e a‖ ≤ C := by
  let K := IntermediateField.adjoin ℚ ({a} : Set D)
  let aK : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : NumberField K := ⟨⟩
  exact ⟨NumberField.house aK, fun e ↦
    NumberField.norm_embedding_le_house aK (e.comp K.val.toRingHom)⟩

/-- A nonzero integral element has some complex embedding with absolute value at least one. -/
private theorem exists_large_embedding {a : D} (ha : IsIntegral ℤ a) (h0 : a ≠ 0) :
    ∃ e : D →+* ℂ, 1 ≤ ‖e a‖ := by
  let K := IntermediateField.adjoin ℚ ({a} : Set D)
  let aK : K := ⟨a, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton a)⟩
  have : FiniteDimensional ℚ K :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have : NumberField K := ⟨⟩
  have haK : IsIntegral ℤ aK := isIntegral_algebraMap_iff.1 ha
  have h0K : (⟨aK, haK⟩ : NumberField.RingOfIntegers K) ≠ 0 :=
    fun h ↦ h0 (congrArg (fun z : NumberField.RingOfIntegers K ↦ ((z : K) : D)) h)
  obtain ⟨e, he⟩ := NumberField.exists_conjugate_one_le_norm h0K
  refine ⟨NumberField.ComplexEmbedding.lift D e, ?_⟩
  change 1 ≤ ‖NumberField.ComplexEmbedding.lift D e (algebraMap K D aK)‖
  rwa [NumberField.ComplexEmbedding.lift_algebraMap_apply]

/-- Germs of algebraic integers bounded uniformly across their complex embeddings. -/
private def boundedIntegers (U : Ultrafilter ℕ) : Subring (Ω U) where
  carrier := {x | ∃ (a : ℕ → D) (C : ℝ), 0 ≤ C ∧ (a : Ω U) = x ∧
    ∀ᶠ n in (U : Filter ℕ), IsIntegral ℤ (a n) ∧ ∀ e : D →+* ℂ, ‖e (a n)‖ ≤ C}
  zero_mem' := ⟨fun _ ↦ 0, 0, le_rfl, rfl, Eventually.of_forall fun _ ↦
    ⟨isIntegral_zero, by simp⟩⟩
  one_mem' := ⟨fun _ ↦ 1, 1, zero_le_one, rfl, Eventually.of_forall fun _ ↦
    ⟨isIntegral_one, by simp⟩⟩
  add_mem' := by
    rintro _ _ ⟨a, A, hA, rfl, ha⟩ ⟨c, C, hC, rfl, hc⟩
    refine ⟨fun n ↦ a n + c n, A + C, add_nonneg hA hC, rfl, ?_⟩
    filter_upwards [ha, hc] with n hn hn'
    exact ⟨hn.1.add hn'.1, fun e ↦ by
      rw [map_add]
      exact (norm_add_le _ _).trans (add_le_add (hn.2 e) (hn'.2 e))⟩
  mul_mem' := by
    rintro _ _ ⟨a, A, hA, rfl, ha⟩ ⟨c, C, hC, rfl, hc⟩
    refine ⟨fun n ↦ a n * c n, A * C, mul_nonneg hA hC, rfl, ?_⟩
    filter_upwards [ha, hc] with n hn hn'
    exact ⟨hn.1.mul hn'.1, fun e ↦ by
      rw [map_mul, norm_mul]
      exact mul_le_mul (hn.2 e) (hn'.2 e) (norm_nonneg _) hA⟩
  neg_mem' := by
    rintro _ ⟨a, A, hA, rfl, ha⟩
    refine ⟨fun n ↦ -a n, A, hA, rfl, ha.mono fun _ hn ↦ ?_⟩
    exact ⟨hn.1.neg, fun e ↦ by simpa only [map_neg, norm_neg] using hn.2 e⟩

/-- Diagonal algebraic integers are bounded across all complex embeddings. -/
private theorem const_mem_boundedIntegers (U : Ultrafilter ℕ) {a : D} (ha : IsIntegral ℤ a) :
    PolynomialPair.constHom U D a ∈ boundedIntegers U := by
  obtain ⟨C, hC⟩ := exists_embedding_bound a
  exact ⟨fun _ ↦ a, max C 0, le_max_right _ _, rfl,
    Eventually.of_forall fun _ ↦ ⟨ha, fun e ↦ (hC e).trans (le_max_left _ _)⟩⟩

/-- All coordinates of a phase are integral and have conjugate modulus one. -/
private theorem phase_mem_boundedIntegers {U : Ultrafilter ℕ} {x : Ω U} (hx : IsPhase U x) :
    x ∈ boundedIntegers U := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨a, 1, zero_le_one, rfl, Eventually.of_forall fun n ↦ ?_⟩
  obtain ⟨m, hm, hpow⟩ := (ha n).exists_pow_eq_one
  refine ⟨IsIntegral.of_pow hm (hpow.symm ▸ isIntegral_one), fun e ↦ ?_⟩
  exact (Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hpow, map_one]) hm.ne').le

/-- The part of the bounded integral ring belonging to the ground field. -/
private abbrev boundedGround (U : Ultrafilter ℕ) : Subring (ground U) :=
  (boundedIntegers U).comap (ground U).subtype

/-- Scalars from the bounded integral ring act through its inclusion in the ultrapower. -/
private instance (U : Ultrafilter ℕ) : Algebra (boundedGround U) (Ω U) :=
  ((ground U).subtype.comp (boundedGround U).subtype).toAlgebra

/-- The bounded integral scalars act through the ground field. -/
private instance (U : Ultrafilter ℕ) : IsScalarTower (boundedGround U) (ground U) (Ω U) :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

set_option maxHeartbeats 400000 in
-- Elaborating the algebra maps for the nested subring and subfield requires extra reduction.
/-- Each ground field generator is a quotient of bounded integral germs. Algebraicity
then holds on the entire field, allowing scalar extension from the subring. -/
private theorem ground_isAlgebraic (U : Ultrafilter ℕ) :
    Algebra.IsAlgebraic (boundedGround U) (ground U) := by
  have of_mem {z : Ω U} (hz : z ∈ ground U) (hb : z ∈ boundedIntegers U) :
      IsAlgebraic (boundedGround U) z :=
    isAlgebraic_algebraMap (⟨⟨z, hz⟩, hb⟩ : boundedGround U)
  refine ⟨fun x ↦ (isAlgebraic_algebraMap_iff (algebraMap (ground U) (Ω U)).injective).1 ?_⟩
  change IsAlgebraic (boundedGround U) (x : Ω U)
  refine Subfield.closure_induction (motive := fun z _ ↦ IsAlgebraic (boundedGround U) z)
    ?_ isAlgebraic_one (fun _ _ _ _ ha hb ↦ ha.add hb) (fun _ _ h ↦ h.neg)
    (fun _ _ h ↦ h.inv) (fun _ _ _ _ ha hb ↦ ha.mul hb) x.property
  intro z hz
  rcases hz with h | hp
  · obtain ⟨a, rfl⟩ := h
    have ha : IsAlgebraic ℤ a :=
      (IsFractionRing.isAlgebraic_iff ℤ ℚ D).2 (Algebra.IsAlgebraic.isAlgebraic a)
    obtain ⟨d, hd, hi⟩ := ha.exists_integral_multiple
    have hdD : (d : D) ≠ 0 := Int.cast_ne_zero.2 hd
    let f := PolynomialPair.constHom U D
    have hd' : IsAlgebraic (boundedGround U) (f (d : D)) :=
      of_mem (constants_le_ground U ⟨_, rfl⟩) (const_mem_boundedIntegers U (isIntegral_intCast d))
    have hi' : IsAlgebraic (boundedGround U) (f (d • a)) :=
      of_mem (constants_le_ground U ⟨_, rfl⟩) (const_mem_boundedIntegers U hi)
    have heq : f (d • a) * (f (d : D))⁻¹ = f a := by
      rw [zsmul_eq_mul, map_mul, mul_comm (f _), mul_assoc, mul_inv_cancel₀, mul_one]
      exact (map_ne_zero f).2 hdD
    exact heq ▸ hi'.mul hd'.inv
  · exact of_mem hp.mem_ground (phase_mem_boundedIntegers hp)

/-- The exponent of two obtained by evaluating a monomial at the two scales. -/
private def scaleExponent (b : ℕ) (m : Fin 2 →₀ ℕ) (n : ℕ) : ℕ :=
  b * (m 0 * n + m 1 * n ^ 2)

/-- Compare the degree in the quadratic scale first. -/
private def exponentOrder (m : Fin 2 →₀ ℕ) : ℕ ×ₗ ℕ := toLex (m 1, m 0)

/-- The two exponents determine the monomial. -/
private theorem exponentOrder_injective : Function.Injective exponentOrder := by
  intro i j h
  have h' : (i 1, i 0) = (j 1, j 0) := congrArg ofLex h
  ext k
  fin_cases k
  · exact congrArg Prod.snd h'
  · exact congrArg Prod.fst h'

/-- A lexicographically larger monomial has an eventually arbitrarily larger exponent. -/
private theorem eventually_exponent_gap {b : ℕ} (hb : 0 < b) {i j : Fin 2 →₀ ℕ}
    (hij : exponentOrder i < exponentOrder j) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, scaleExponent b i n + M ≤ scaleExponent b j n := by
  filter_upwards [eventually_ge_atTop (i 0 + M + 1)] with n hn
  have hM : M ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hgap : i 0 * n + i 1 * n ^ 2 + M ≤ j 0 * n + j 1 * n ^ 2 := by
    rcases Prod.Lex.lt_iff.1 hij with h | ⟨h₁, h₀⟩
    · change i 1 < j 1 at h
      have hsq : i 0 * n + M ≤ n ^ 2 := by
        calc
          i 0 * n + M ≤ i 0 * n + M * n := by
            gcongr
            exact Nat.le_mul_of_pos_right _ (by omega)
          _ = (i 0 + M) * n := (add_mul ..).symm
          _ ≤ n ^ 2 := by rw [pow_two]; gcongr; omega
      have hq := Nat.mul_le_mul_right (n ^ 2) (Nat.succ_le_of_lt h)
      rw [Nat.succ_eq_add_one, add_mul, one_mul] at hq
      omega
    · change i 0 < j 0 at h₀
      have hl := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h₀)
      rw [Nat.succ_eq_add_one, add_mul, one_mul] at hl
      change i 1 = j 1 at h₁
      rw [h₁]
      omega
  have hscaled := Nat.mul_le_mul_left b hgap
  rw [mul_add] at hscaled
  exact (Nat.add_le_add_left (Nat.le_mul_of_pos_left M hb) _).trans hscaled

/-- The leading term cannot cancel at a coordinate where the other exponents are far below it. -/
private theorem leading_term_ne_zero {ι : Type*} [DecidableEq ι] {s : Finset ι} {j : ι}
    (hj : j ∈ s) (a : ι → D) (C : ι → ℝ) (d : ι → ℕ) (M : ℕ)
    (hC : ∀ i ∈ s, 0 ≤ C i) (hM : ∑ i ∈ s.erase j, C i < (2 : ℝ) ^ M)
    (hd : ∀ i ∈ s.erase j, d i + M ≤ d j) (hint : IsIntegral ℤ (a j)) (h0 : a j ≠ 0)
    (hbound : ∀ i ∈ s, ∀ e : D →+* ℂ, ‖e (a i)‖ ≤ C i) :
    ∑ i ∈ s, a i * (2 : D) ^ d i ≠ 0 := by
  intro hz
  obtain ⟨e, he⟩ := exists_large_embedding hint h0
  let t (i : ι) : ℂ := e (a i) * 2 ^ d i
  have ht : ∑ i ∈ s, t i = 0 := by
    simpa only [map_sum, map_mul, map_pow, map_ofNat, map_zero, t] using congrArg e hz
  have hsplit : ∑ i ∈ s.erase j, t i = -t j := by
    rw [← add_eq_zero_iff_eq_neg, Finset.sum_erase_add _ _ hj, ht]
  have hnorm (i : ι) : ‖t i‖ = ‖e (a i)‖ * (2 : ℝ) ^ d i := by
    dsimp only [t]
    rw [norm_mul, norm_pow]
    norm_num
  have hle : (2 : ℝ) ^ d j ≤ ∑ i ∈ s.erase j, ‖t i‖ := by
    calc
      (2 : ℝ) ^ d j ≤ ‖t j‖ := by rw [hnorm]; exact le_mul_of_one_le_left (by positivity) he
      _ = ‖∑ i ∈ s.erase j, t i‖ := by rw [hsplit, norm_neg]
      _ ≤ _ := norm_sum_le _ _
  have hscaled : (2 : ℝ) ^ M * ∑ i ∈ s.erase j, ‖t i‖ ≤
      (∑ i ∈ s.erase j, C i) * (2 : ℝ) ^ d j := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [hnorm, mul_left_comm, ← pow_add, add_comm M]
    exact mul_le_mul (hbound i (Finset.mem_of_mem_erase hi) e)
      (pow_le_pow_right₀ one_le_two (hd i hi)) (by positivity) (hC i (Finset.mem_of_mem_erase hi))
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hle (by positivity)).trans hscaled))
    (mul_lt_mul_of_pos_right hM (by positivity))

/-- A polynomial over the bounded integral germs cannot vanish on the two scales. -/
private theorem bounded_scales (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (b : ℕ) (hb : 0 < b) :
    AlgebraicIndependent (boundedGround U)
      (![(((fun n : ℕ ↦ (2 : D) ^ (b * n)) : ℕ → D) : Ω U),
         (((fun n : ℕ ↦ (2 : D) ^ (b * n ^ 2)) : ℕ → D) : Ω U)] : Fin 2 → Ω U) := by
  classical
  let f : Fin 2 → ℕ → D := ![fun n ↦ 2 ^ (b * n), fun n ↦ 2 ^ (b * n ^ 2)]
  let g := Germ.coeRingHom (U : Filter ℕ) (R := D)
  have hf : ![((f 0 : ℕ → D) : Ω U), ((f 1 : ℕ → D) : Ω U)] = fun i ↦ g (f i) := by
    funext i
    fin_cases i <;> rfl
  change AlgebraicIndependent (boundedGround U) ![((f 0 : ℕ → D) : Ω U), ((f 1 : ℕ → D) : Ω U)]
  rw [hf]
  refine algebraicIndependent_iff.2 fun p hp ↦ ?_
  by_contra hp0
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_max_image p.support exponentOrder (support_nonempty.2 hp0)
  have hcoeff (m : Fin 2 →₀ ℕ) :
      algebraMap (boundedGround U) (Ω U) (p.coeff m) ∈ boundedIntegers U :=
    (p.coeff m).property
  choose a C hC ha habound using hcoeff
  obtain ⟨M, hM⟩ :=
    pow_unbounded_of_one_lt (∑ m ∈ p.support.erase j, C m) (one_lt_two : 1 < (2 : ℝ))
  have hgap : ∀ᶠ n in (U : Filter ℕ), ∀ i ∈ p.support.erase j,
      scaleExponent b i n + M ≤ scaleExponent b j n := by
    refine (p.support.erase j).eventually_all.2 fun i hi ↦ hU ?_
    rw [Nat.cofinite_eq_atTop]
    exact eventually_exponent_gap hb ((hjmax i (Finset.mem_of_mem_erase hi)).lt_of_ne
      fun h ↦ (Finset.mem_erase.1 hi).1 (exponentOrder_injective h)) M
  have hnonzero : ∀ᶠ n in (U : Filter ℕ), a j n ≠ 0 := by
    rw [Ultrafilter.eventually_not]
    intro h
    have hz : (a j : Ω U) = 0 := Germ.coe_eq.2 h
    have hinj : Function.Injective (algebraMap (boundedGround U) (Ω U)) :=
      (ground U).subtype_injective.comp Subtype.val_injective
    exact (mem_support_iff.1 hj) (hinj (by rwa [map_zero, ← ha j]))
  let term (m : Fin 2 →₀ ℕ) (n : ℕ) : D := a m n * 2 ^ scaleExponent b m n
  have hterm (m : Fin 2 →₀ ℕ) : g (term m) =
      algebraMap (boundedGround U) (Ω U) (p.coeff m) * ∏ i, g (f i) ^ m i := by
    rw [Fin.prod_univ_two, ← ha m]
    change g (term m) = g (a m) * (g (f 0) ^ m 0 * g (f 1) ^ m 1)
    rw [← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    funext n
    change a m n * (2 : D) ^ scaleExponent b m n =
      a m n * (((2 : D) ^ (b * n)) ^ m 0 * ((2 : D) ^ (b * n ^ 2)) ^ m 1)
    have hd : b * n * m 0 + b * n ^ 2 * m 1 = scaleExponent b m n := by
      unfold scaleExponent
      ring
    simp only [← pow_mul, ← pow_add, hd]
  have hsum : g (∑ m ∈ p.support, term m) = 0 := by
    simpa only [map_sum, hterm, ← eval₂_eq', ← aeval_def] using hp
  have hcoord : ∀ᶠ n in (U : Filter ℕ), ∑ m ∈ p.support, term m n = 0 := by
    filter_upwards [Germ.coe_eq.1 hsum] with n hn
    change (∑ m ∈ p.support, term m) n = 0 at hn
    simpa only [Finset.sum_apply] using hn
  have habounds := p.support.eventually_all.2 fun m _ ↦ habound m
  have hfalse : ∀ᶠ _ in (U : Filter ℕ), False := by
    filter_upwards [hnonzero, habounds, hgap, hcoord] with n hn hbound hd hz
    exact leading_term_ne_zero hj (fun m ↦ a m n) C (fun m ↦ scaleExponent b m n) M
      (fun m _ ↦ hC m) hM hd (hbound j hj).1 hn (fun m hm ↦ (hbound m hm).2) hz
  exact eventually_const.1 hfalse

/-- Lemma 3 of `notes/rational-curves.md` (WP2). The linear and quadratic
exponent sequences are algebraically independent over `H U`. -/
theorem independent_scales (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (b : ℕ) (hb : 0 < b) :
    AlgebraicIndependent (H U)
      (![(((fun n : ℕ ↦ (2 : D) ^ (b * n)) : ℕ → D) : Ω U),
         (((fun n : ℕ ↦ (2 : D) ^ (b * n ^ 2)) : ℕ → D) : Ω U)] : Fin 2 → Ω U) := by
  have := ground_isAlgebraic U
  exact ((bounded_scales U hU b hb).extendScalars (ground U)).algebraicClosure

end MilnorAlgDep.Kronecker.RationalCurve
