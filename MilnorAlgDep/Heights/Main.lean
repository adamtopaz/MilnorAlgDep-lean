module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import MilnorAlgDep.Heights.Coordinates
public import MilnorAlgDep.Heights.FullRoots
public import MilnorAlgDep.Heights.Relative
public import MilnorAlgDep.Heights.SplitPrimes
public import MilnorAlgDep.Heights.Uniqueness

/-!
# Number-field reconstruction from height

The number-field reconstruction theorem A2 and its converse (Lemmas 11–13 of `notes/heights.md`).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField IsDedekindDomain WithZero
open MilnorKRel
open scoped NNReal

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
variable {N : Type*} [Field N] [NumberField N]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

namespace Main

omit [NumberField K] [NumberField L] in
private theorem isGraded_of_induces {φ : MilnorKRel H ≃+* MilnorKRel H'}
    {g : (K ≃+* L) × ℤˣ} (hg : Induces g φ) : IsGraded φ.toRingHom := by
  obtain ⟨h, rfl⟩ := hg
  split
  · exact isGraded_mapEquiv g.1 h
  · exact isGraded_trans_negDeg (isGraded_mapEquiv g.1 h)

private theorem descends_height (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH')
    (f : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L)) (hf : IsGraded f.toRingHom)
    (hrep : ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ H') →
      degOneEquiv f hf (x : G K) = (y : G L)) :
    HeightPreserving f hf le_rfl le_rfl := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (degOneEquiv φ hφ (x : Kˣ ⧸ H))
  have he := hh (x : Kˣ ⧸ H)
  rw [← hy, height_mk, height_mk] at he
  rw [hrep x y hy.symm, height_mk, height_mk]
  exact he

private theorem remove_twist (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (f : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L)) (hf : IsGraded f.toRingHom)
    (hrep : ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ H') →
      degOneEquiv f hf (x : G K) = (y : G L))
    {g : (K ≃+* L) × ℤˣ} (hg : Induces g f) : Induces g φ := by
  have hmatch := subgroups_match g.1 (degOneEquiv φ hφ) hH hH'
  let ψ := if g.2 = 1 then mapEquiv g.1 hmatch else (mapEquiv g.1 hmatch).trans (negDeg H')
  have hgψ : Induces g ψ := ⟨hmatch, rfl⟩
  have hψ := isGraded_of_induces hgψ
  let θ := φ.trans ψ.symm
  have hθ : IsGraded θ.toRingHom := hφ.comp hψ.symm
  have hid := relative_no_twist θ hθ hH (fun x y hxy ↦ by
    let z := Units.map ((g.1 : K →+* L) : K →* L) y ^ (g.2 : ℤ)
    have hι := apply_ι_ofMul θ hθ (x : Kˣ ⧸ H)
    rw [hxy] at hι
    have hφψ : φ (ι H (.ofMul (x : Kˣ ⧸ H))) = ψ (ι H (.ofMul (y : Kˣ ⧸ H))) := by
      simpa only [θ, RingEquiv.trans_apply, RingEquiv.apply_symm_apply] using congrArg ψ hι
    have hxz : degOneEquiv φ hφ (x : Kˣ ⧸ H) = (z : Lˣ ⧸ H') :=
      degOneEquiv_eq_of_apply_ι φ hφ (hφψ.trans (Uniqueness.induces_ι hgψ y))
    have hyz : degOneEquiv f hf (y : G K) = (z : G L) :=
      degOneEquiv_eq_of_apply_ι f hf (Uniqueness.induces_ι hg y)
    exact QuotientGroup.eq_iff_div_mem.mp
      ((degOneEquiv f hf).injective (hyz.trans (hrep x z hxz).symm)))
  refine ⟨hmatch, RingEquiv.ext fun x ↦ ?_⟩
  have eqx := DFunLike.congr_fun hid x
  simpa only [θ, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, RingEquiv.refl_apply]
    using congrArg ψ eqx

private def mapPrime (e : (𝓞 K) ≃+* (𝓞 L)) (v : HeightOneSpectrum (𝓞 K)) :
    HeightOneSpectrum (𝓞 L) :=
  ⟨v.asIdeal.map e, Ideal.map_isPrime_of_equiv e,
    (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr v.ne_bot⟩

private def primesEquiv (e : (𝓞 K) ≃+* (𝓞 L)) :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L) where
  toFun := mapPrime e
  invFun := mapPrime e.symm
  left_inv _ := HeightOneSpectrum.ext (Ideal.map_of_equiv e)
  right_inv _ := HeightOneSpectrum.ext (Ideal.map_of_equiv e.symm)

private theorem finitePlace_map (τ : K ≃+* L) (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    FinitePlace.equivHeightOneSpectrum.symm (mapPrime (RingOfIntegers.mapRingEquiv τ) v) (τ x) =
      FinitePlace.equivHeightOneSpectrum.symm v x := by
  let e := RingOfIntegers.mapRingEquiv τ
  let w := mapPrime e v
  let E : Ideal (𝓞 K) ≃* Ideal (𝓞 L) :=
    { e.idealComapOrderIso.symm.toEquiv with map_mul' := Ideal.map_mul e }
  have hnorm : w.asIdeal.absNorm = v.asIdeal.absNorm := by
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply]
    exact Nat.card_congr (Ideal.quotientEquiv v.asIdeal w.asIdeal e rfl).toEquiv.symm
  have hval_int (a : 𝓞 K) : w.intValuation (e a) = v.intValuation a := by
    by_cases ha : a = 0
    · simp [ha]
    have ha' : e a ≠ 0 := (map_ne_zero_iff e e.injective).mpr ha
    have hs : Ideal.span {e a} = E (Ideal.span {a}) := by
      change Ideal.span {e a} = (Ideal.span {a}).map e
      rw [Ideal.map_span, Set.image_singleton]
    rw [w.intValuation_eq_exp_neg_multiplicity ha', v.intValuation_eq_exp_neg_multiplicity ha, hs]
    change WithZero.exp (-(multiplicity (E v.asIdeal) (E (Ideal.span {a})) : ℤ)) = _
    rw [multiplicity_map_eq E]
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.equivHeightOneSpectrum_symm_apply,
    FinitePlace.norm_embedding', FinitePlace.norm_embedding']
  change (WithZeroMulInt.toNNReal _ (w.valuation L (τ x)) : ℝ) =
    (WithZeroMulInt.toNNReal _ (v.valuation K x) : ℝ)
  have hval : w.valuation L (τ x) = v.valuation K x := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
    rw [map_div₀, map_div₀, map_div₀]
    change w.valuation L (algebraMap (𝓞 L) L (e a)) /
      w.valuation L (algebraMap (𝓞 L) L (e b)) = _
    simp only [HeightOneSpectrum.valuation_of_algebraMap, hval_int]
  have hnorm' : (w.asIdeal.absNorm : ℝ≥0) = (v.asIdeal.absNorm : ℝ≥0) := by exact_mod_cast hnorm
  have map_eq {a b : ℝ≥0} (ha : a ≠ 0) (hb : b ≠ 0) (h : a = b) (t : ℤᵐ⁰) :
      WithZeroMulInt.toNNReal ha t = WithZeroMulInt.toNNReal hb t := by
    subst b
    rfl
  rw [hval, map_eq _ _ hnorm']

private def infiniteComap (τ : K ≃+* L) : InfinitePlace L ≃ InfinitePlace K where
  toFun w := w.comap (τ : K →+* L)
  invFun v := v.comap (τ.symm : L →+* K)
  left_inv w := by
    change (w.comap (τ : K →+* L)).comap (τ.symm : L →+* K) = w
    rw [← InfinitePlace.comap_comp, RingEquiv.comp_symm, InfinitePlace.comap_id]
  right_inv v := by
    change (v.comap (τ.symm : L →+* K)).comap (τ : K →+* L) = v
    rw [← InfinitePlace.comap_comp, RingEquiv.symm_comp, InfinitePlace.comap_id]

private theorem logHeight_map (τ : K ≃+* L) (x : K) :
    Height.logHeight₁ (τ x) = Height.logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq, NumberField.logHeight₁_eq]
  congr 1
  · refine Finset.sum_equiv (infiniteComap τ) (by simp) fun w _ ↦ ?_
    have hmult : (infiniteComap τ w).mult = w.mult := by
      change (w.comap (τ : K →+* L)).mult = w.mult
      simp only [InfinitePlace.mult, InfinitePlace.isReal_comap_iff]
    rw [hmult]
    rfl
  · let E := FinitePlace.equivHeightOneSpectrum.trans
      ((primesEquiv (RingOfIntegers.mapRingEquiv τ)).trans FinitePlace.equivHeightOneSpectrum.symm)
    rw [← finsum_comp_equiv E]
    apply finsum_congr
    intro v
    congr 1
    conv_rhs => rw [← Equiv.symm_apply_apply FinitePlace.equivHeightOneSpectrum v]
    exact finitePlace_map τ (FinitePlace.equivHeightOneSpectrum v) x

end Main

open Main in
/-- A2 holds given infinitely many split primes in a specified common Galois field. Part of
Lemma 12 of `notes/heights.md` (package W8). -/
theorem reconstruction_in_normal [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hs : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by
  obtain ⟨f, hf, hrep⟩ := quotient_roots φ hφ hH hH'
  obtain ⟨g, hg⟩ := full_roots_in_normal i j hs f hf (descends_height φ hφ hH hH' hh f hf hrep)
  have hφg := remove_twist φ hφ hH hH' f hf hrep hg
  exact ⟨g, hφg, fun _ h ↦ unique_inducing hH' h hφg⟩

/-- A2 recovers a unique signed field isomorphism from a height-preserving graded isomorphism of
integral Milnor rings modulo root subgroups. Part of Lemma 13 of `notes/heights.md` (package
W8). -/
theorem numberField_reconstruction (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by
  obtain ⟨N, _, _, _, ⟨i⟩, ⟨j⟩⟩ := common_normal K L
  exact reconstruction_in_normal i j (infinite_split N) φ hφ hH hH' hh

open Main in
/-- Every signed field isomorphism of the pairs induces a graded isomorphism preserving the
height. Part of Lemma 13 of `notes/heights.md` (package W8). -/
theorem inducing_preserves {φ : MilnorKRel H ≃+* MilnorKRel H'} {g : (K ≃+* L) × ℤˣ}
    (hg : Induces g φ) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L) :
    ∃ hφ : IsGraded φ.toRingHom, HeightPreserving φ hφ hH hH' := by
  have hφ := isGraded_of_induces hg
  refine ⟨hφ, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hx := degOneEquiv_eq_of_apply_ι φ hφ (Uniqueness.induces_ι hg x)
  rw [hx, height_mk, height_mk, abs_height_eq, abs_height_eq,
    ← g.1.toRatAlgEquiv.toLinearEquiv.finrank_eq]
  congr 1
  rcases Int.units_eq_one_or g.2 with hs | hs
  · simp only [hs, Units.val_one, zpow_one, Units.coe_map]
    exact logHeight_map g.1 (x : K)
  · simp only [hs, Units.val_neg, Units.val_one, zpow_neg_one, Units.val_inv_eq_inv_val,
      Units.coe_map, Height.logHeight₁_inv]
    exact logHeight_map g.1 (x : K)

end MilnorAlgDep.Heights
