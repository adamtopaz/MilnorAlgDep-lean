module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import MilnorAlgDep.Heights.Coordinates
public import MilnorAlgDep.Heights.FullRoots
public import MilnorAlgDep.Heights.Relative
public import MilnorAlgDep.Heights.SplitPrimes
public import MilnorAlgDep.Heights.Uniqueness
public import MilnorAlgDep.Milnor.Integral.Relative.Comparison

/-!
# Number-field reconstruction from height

Number-field reconstruction and the converse (Blueprint Theorem 13.8 and Corollary 13.16).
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
/-- A signed field isomorphism of the pairs induces a graded relative ring map. -/
private theorem isGraded_of_induces {φ : MilnorKRel H ≃+* MilnorKRel H'}
    {g : (K ≃+* L) × ℤˣ} (hg : Induces g φ) : IsGraded φ.toRingHom := by
  obtain ⟨h, rfl⟩ := hg
  split
  · exact isGraded_mapEquiv g.1 h
  · exact isGraded_trans_negDeg (isGraded_mapEquiv g.1 h)

/-- A graded isomorphism on the full-root quotients that agrees on representatives with a height-
preserving relative isomorphism preserves height. -/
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

/-- If the induced isomorphism modulo all roots comes from a signed field isomorphism, the
same signed pair induces the original graded isomorphism modulo the given root subgroups. -/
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

/-- The image of a height-one prime under an isomorphism of rings of integers. -/
private def mapPrime (e : (𝓞 K) ≃+* (𝓞 L)) (v : HeightOneSpectrum (𝓞 K)) :
    HeightOneSpectrum (𝓞 L) :=
  ⟨v.asIdeal.map e, Ideal.map_isPrime_of_equiv e,
    (Ideal.map_eq_bot_iff_of_injective e.injective).not.mpr v.ne_bot⟩

/-- An isomorphism of rings of integers induces a bijection of their height-one primes. -/
private def primesEquiv (e : (𝓞 K) ≃+* (𝓞 L)) :
    HeightOneSpectrum (𝓞 K) ≃ HeightOneSpectrum (𝓞 L) where
  toFun := mapPrime e
  invFun := mapPrime e.symm
  left_inv _ := HeightOneSpectrum.ext (Ideal.map_of_equiv e)
  right_inv _ := HeightOneSpectrum.ext (Ideal.map_of_equiv e.symm)

/-- A field isomorphism preserves the finite absolute values at corresponding primes. -/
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

/-- The bijection of infinite places given by precomposing with a field isomorphism. -/
private def infiniteComap (τ : K ≃+* L) : InfinitePlace L ≃ InfinitePlace K where
  toFun w := w.comap (τ : K →+* L)
  invFun v := v.comap (τ.symm : L →+* K)
  left_inv w := by
    change (w.comap (τ : K →+* L)).comap (τ.symm : L →+* K) = w
    rw [← InfinitePlace.comap_comp, RingEquiv.comp_symm, InfinitePlace.comap_id]
  right_inv v := by
    change (v.comap (τ.symm : L →+* K)).comap (τ : K →+* L) = v
    rw [← InfinitePlace.comap_comp, RingEquiv.symm_comp, InfinitePlace.comap_id]

/-- A number-field isomorphism preserves the ambient logarithmic height by reindexing its local
contributions. -/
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
/-- The forward direction of Blueprint Theorem 13.8 in a specified common finite Galois field
with infinitely many completely split primes. Lemma 13.14 gives descent to the specified root
subgroups, and Lemma 13.15 gives uniqueness. -/
theorem reconstruction_in_normal [IsGalois ℚ N] (i : K →ₐ[ℚ] N) (j : L →ₐ[ℚ] N)
    (hs : {p : ℕ | Split N p}.Infinite) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by
  obtain ⟨f, hf, hrep⟩ := quotient_roots φ hφ hH hH'
  obtain ⟨g, hg⟩ := full_roots_in_normal i j hs f hf (descends_height φ hφ hH hH' hh f hf hrep)
  have hφg := remove_twist φ hφ hH hH' f hf hrep hg
  exact ⟨g, hφg, fun _ h ↦ unique_inducing hH' h hφg⟩

/-- Blueprint Theorem 13.8. For number fields `K` and `L`, let
`φ` be a graded isomorphism of the integral Milnor rings modulo subgroups `H` and `H'` of
their roots of unity. If the degree-one map preserves the normalized absolute logarithmic
height, a unique field isomorphism carrying `H` onto `H'` and a unique grading sign induce
`φ`. In the Gaussian example `gaussian_exchange` (Blueprint Example 13.18), write `G` for the
Gaussian
field units modulo all roots of unity.
The exchange preserves the height on `G`. A graded ℚ-algebra automorphism of the
rational Milnor ring modulo all roots of unity agrees with it on the classes of field units.
No graded integral automorphism modulo all roots of unity induces the exchange on `G`. -/
theorem numberField_reconstruction (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : IsGraded φ.toRingHom) (hH : H ≤ Mu K) (hH' : H' ≤ Mu L)
    (hh : HeightPreserving φ hφ hH hH') : ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by
  obtain ⟨N, _, _, _, ⟨i⟩, ⟨j⟩⟩ := common_normal K L
  exact reconstruction_in_normal i j (infinite_split N) φ hφ hH hH' hh

/-- A height-preserving graded isomorphism of the integral Milnor rings of two number fields
modulo their full root groups is induced by a unique field isomorphism and grading sign. -/
theorem numberField_reconstruction_full_roots
    (φ : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L)) (hφ : IsGraded φ.toRingHom)
    (hh : HeightPreserving φ hφ le_rfl le_rfl) :
    ∃! g : (K ≃+* L) × ℤˣ, Induces g φ :=
  numberField_reconstruction φ hφ le_rfl le_rfl hh

namespace Main

omit [NumberField K] [NumberField L] in
/-- The trivial-subgroup comparison transports the signed relative field map to the signed
absolute field map. -/
private theorem bot_signed_map (g : (K ≃+* L) × ℤˣ)
    (h : (⊥ : Subgroup Lˣ).comap (Units.map ((g.1 : K →+* L) : K →* L)) = ⊥) :
    (MilnorKRel.botEquiv K).symm.trans
        ((if g.2 = 1 then mapEquiv g.1 h else (mapEquiv g.1 h).trans (negDeg ⊥)).trans
          (MilnorKRel.botEquiv L)) =
      if g.2 = 1 then MilnorK.mapEquiv g.1
        else (MilnorK.mapEquiv g.1).trans (MilnorK.negDeg L) := by
  apply RingEquiv.toRingHom_injective
  apply MilnorK.ringHom_ext
  intro x
  change (MilnorKRel.botEquiv L)
      ((if g.2 = 1 then mapEquiv g.1 h else (mapEquiv g.1 h).trans (negDeg ⊥))
        ((MilnorKRel.botEquiv K).symm (MilnorK.ι K (.ofMul x)))) =
    (if g.2 = 1 then MilnorK.mapEquiv g.1 else (MilnorK.mapEquiv g.1).trans (MilnorK.negDeg L))
      (MilnorK.ι K (.ofMul x))
  rw [botEquiv_symm_ι]
  rcases Int.units_eq_one_or g.2 with hs | hs
  · rw [ite_eq_left hs, ite_eq_left hs, MilnorKRel.mapEquiv_ι, MilnorKRel.botEquiv_ι,
      MilnorK.mapEquiv_ι]
    rfl
  · have hne : g.2 ≠ 1 := hs ▸ (by decide : (-1 : ℤˣ) ≠ 1)
    rw [ite_eq_right hne, ite_eq_right hne, MilnorKRel.trans_negDeg_mapEquiv_ι,
      MilnorKRel.botEquiv_ι, MilnorK.trans_negDeg_mapEquiv_ι]
    rfl

end Main

/-- A graded isomorphism of the absolute integral Milnor rings of two number fields, whose
degree-one map preserves the normalized absolute logarithmic height, comes from a unique field
isomorphism and grading sign. -/
theorem numberField_reconstruction_absolute (φ : MilnorK K ≃+* MilnorK L)
    (hφ : MilnorK.IsGraded φ.toRingHom)
    (hh : ∀ x : Kˣ, NumberField.absLogHeight₁ (MilnorK.degOneEquiv φ hφ x : L) =
      NumberField.absLogHeight₁ (x : K)) :
    ∃! g : (K ≃+* L) × ℤˣ, φ = if g.2 = 1 then MilnorK.mapEquiv g.1
      else (MilnorK.mapEquiv g.1).trans (MilnorK.negDeg L) := by
  let ψ := (MilnorKRel.botEquiv K).trans (φ.trans (MilnorKRel.botEquiv L).symm)
  have hψ : IsGraded ψ.toRingHom := by
    apply isGraded_of_mem_grade_one
    intro a
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
    have ha : a = .ofMul (x : Kˣ ⧸ (⊥ : Subgroup Kˣ)) := Additive.toMul.injective hx.symm
    rw [ha]
    change (MilnorKRel.botEquiv L).symm (φ (MilnorKRel.botEquiv K (ι ⊥ (.ofMul _)))) ∈ _
    rw [botEquiv_ι]
    exact toRel_mem_grade (H := ⊥) (hφ 1 _ (MilnorK.ι_mem_grade_one _))
  have hhψ : HeightPreserving ψ hψ bot_le bot_le := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have he := degOneEquiv_eq_of_apply_ι ψ hψ (x := (x : Kˣ ⧸ (⊥ : Subgroup Kˣ)))
      (y := (MilnorK.degOneEquiv φ hφ x : Lˣ ⧸ (⊥ : Subgroup Lˣ))) (by
        simp [ψ, MilnorK.apply_ι_ofMul φ hφ])
    rw [he, height_mk, height_mk]
    exact hh x
  refine (existsUnique_congr (fun g ↦ ?_)).mp
    (numberField_reconstruction ψ hψ bot_le bot_le hhψ)
  constructor
  · rintro ⟨h, hg⟩
    have he := Main.bot_signed_map g h
    rw [← hg] at he
    exact (RingEquiv.ext fun x ↦ by simp [ψ]).symm.trans he
  · intro hg
    have h : (⊥ : Subgroup Lˣ).comap (Units.map ((g.1 : K →+* L) : K →* L)) = ⊥ :=
      (MonoidHom.comap_bot _).trans (MonoidHom.ker_eq_bot _ (Units.map_injective g.1.injective))
    refine ⟨h, RingEquiv.ext fun z ↦ (MilnorKRel.botEquiv L).injective ?_⟩
    rw [← Main.bot_signed_map g h] at hg
    have he := DFunLike.congr_fun hg (MilnorKRel.botEquiv K z)
    simpa [ψ] using he

open Main in
/-- A ring isomorphism induced by a signed field isomorphism is graded and preserves height
when both subgroups lie in the roots of unity. Part of Blueprint Lemma 13.15. -/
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

/-- The integral Milnor rings of two number fields modulo all roots of unity admit a graded
isomorphism preserving the normalized absolute logarithmic height in degree one exactly when
the two fields are isomorphic. -/
theorem height_preserving_full_roots_iff :
    (∃ (φ : MilnorKRel (Mu K) ≃+* MilnorKRel (Mu L)) (hφ : IsGraded φ.toRingHom),
      HeightPreserving φ hφ le_rfl le_rfl) ↔ Nonempty (K ≃+* L) := by
  constructor
  · rintro ⟨φ, hφ, hh⟩
    obtain ⟨g, _, _⟩ := numberField_reconstruction_full_roots φ hφ hh
    exact ⟨g.1⟩
  · rintro ⟨τ⟩
    have h : (Mu L).comap (Units.map (τ : K →* L)) = Mu K :=
      CommGroup.comap_torsion_of_injective (Units.map_injective τ.injective)
    let φ := mapEquiv τ h
    have hg : Induces (τ, 1) φ := ⟨h, by simp [φ]⟩
    exact ⟨φ, inducing_preserves hg le_rfl le_rfl⟩

end MilnorAlgDep.Heights
