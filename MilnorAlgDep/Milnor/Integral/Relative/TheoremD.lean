module

public import MilnorAlgDep.Milnor.Integral.Relative.Lattice

/-!
# Theorem D for integral Milnor rings modulo roots of unity

Integral form of Blueprint Theorem D (Section 1.2, proved in Section 7.4) for the integral Milnor
rings modulo roots of unity (Blueprint Theorem 11.11 (b)). See `notes/integral.md`, section
"Relative integral Milnor rings".

Let `K`, `L` be fields each containing two elements algebraically independent over the prime
field, such that `L^×/μ(L)` is not `ℓ`-divisible for any prime `ℓ` different from the
characteristic of `L` (the hypotheses of `MilnorK.integralTheoremD_sharp`). Then every graded ring
isomorphism `φ : K^M_*(K/μ(K)) ≃ K^M_*(L/μ(L))` of the integral Milnor rings relative to the
groups of roots of unity (`MilnorKRel (CommGroup.torsion Kˣ)`) is `τ₀_*` or `(-1)^deg ∘ τ₀_*`
for a field isomorphism `τ₀ : K ≃ L` (`MilnorKRel.integralTheoremD`), in every characteristic;
`τ₀` and the sign are unique (`MilnorKRel.integralTheoremD_unique`,
`MilnorKRel.mapEquiv_torsion_ne_trans_negDeg`). Dividing by the roots of unity removes the
twists `x ↦ ζ(x) x` of `MilnorK.integralTheoremD_sharp`. Lean constructs a nontrivial twist
under the hypotheses of Proposition 11.8 (`MilnorK.exists_twisted_ringEquiv`). The written
example `ℚ_p` for odd `p` in `notes/integral.md` §3.3 satisfies these hypotheses and those of
sharp Theorem 11.7, so the root-of-unity factor is necessary in general for the absolute ring.

## Proof

1. The rationalization of `φ`, composed with `𝒦_*(F) ≅ MilnorKQ (μ(F))`
   (`MilnorKQ.torsionEquiv`), is a graded isomorphism `Φ : 𝒦_*(K) ≃ 𝒦_*(L)` with
   `Φ₁ [x] = [ψ x]`, where `ψ x ∈ Lˣ` is a representative of `φ₁ [x] ∈ L^×/μ(L)`.
2. `theoremD` gives `τ : K^i ≃ L^i` and `r ∈ ℚ^×` with `[ψ x] = r [τ x]` in `(L^i)^× ⊗ ℚ`.
3. The steps of Theorem Z2 (`MilnorAlgDep.Milnor.Integral.Sharp`), in their general forms for maps
   `ψ` which are only surjective modulo roots of unity (`IntegralSharp.*_of_relFun`), give
   `r = ±p^m`, then after a Frobenius twist a field isomorphism `τ₀ : K ≃ L` with
   `ψ x / τ₀(x)^{±1}` of finite order, i.e. `φ₁ [x] = [τ₀ x]^{±1}` in `L^×/μ(L)`.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf MilnorKQ IntegralSharp

variable {K L : Type*} [Field K] [Field L]

/-- A ring homomorphism `τ` satisfies `τ⁻¹(μ(L)) = μ(K)` on units. -/
theorem comap_torsion_units_map (τ : K →+* L) :
    (CommGroup.torsion Lˣ).comap (Units.map (τ : K →* L)) = CommGroup.torsion Kˣ := by
  ext x
  rw [Subgroup.mem_comap, CommGroup.mem_torsion, CommGroup.mem_torsion, ← orderOf_pos_iff,
    ← orderOf_pos_iff, orderOf_injective (Units.map (τ : K →* L))
      (Units.map_injective (f := (τ : K →* L)) τ.injective) x]

/-- Two units of `L` have the same class in `L^×/μ(L)` if and only if they have the same class
in `L^× ⊗ ℚ`. -/
theorem mk_torsion_eq_iff_cls_eq {a b : Lˣ} :
    (a : Lˣ ⧸ CommGroup.torsion Lˣ) = b ↔
      cls (⊥ : Subgroup Lˣ) (.ofMul a) = cls ⊥ (.ofMul b) := by
  rw [QuotientGroup.eq_iff_div_mem, CommGroup.mem_torsion, isOfFinOrder_iff_cls_eq_zero, cls_div,
    sub_eq_zero]

namespace MilnorKRel

/-- The rationalization of `φ : MilnorKRel μ(K) → MilnorKRel μ(L)` on degree one, after the
identification `MilnorKQ ⊥ ≅ MilnorKQ μ(-)`: `[x] ↦ [ψ x]` for a representative `ψ x` of
`φ₁ [x]`. -/
theorem torsionEquiv_symm_ratAlgEquiv_ι
    (φ : MilnorKRel (CommGroup.torsion Kˣ) ≃+* MilnorKRel (CommGroup.torsion Lˣ))
    (hφ : IsGraded (φ : MilnorKRel (CommGroup.torsion Kˣ) →+* MilnorKRel (CommGroup.torsion Lˣ)))
    (x : Kˣ) :
    (torsionEquiv L).symm (ratAlgEquiv φ (torsionEquiv K (MilnorKQ.ι ⊥ (cls ⊥ (.ofMul x))))) =
      MilnorKQ.ι ⊥ (cls ⊥ (.ofMul (degOneEquiv φ hφ (x : Kˣ ⧸ CommGroup.torsion Kˣ)).out)) := by
  rw [AlgEquiv.symm_apply_eq, torsionEquiv, torsionEquiv, projEquiv_apply, projEquiv_apply,
    proj_ι, proj_ι, proj_cls, proj_cls, ← toMilnorKQ_ι_mk, ratAlgEquiv_toMilnorKQ,
    apply_ι_ofMul φ hφ, ← toMilnorKQ_ι_mk, QuotientGroup.out_eq']

/-- **Integral form of Blueprint Theorem D modulo roots of unity** (Blueprint Theorem 11.11 (b);
`notes/integral.md`, section "Relative integral Milnor rings"). Let `K` and `L` be fields each
containing two elements algebraically independent over the prime field, and assume (ND): for every
prime `ℓ` different from the characteristic of `L`, the group `L^×/μ(L)` is not `ℓ`-divisible
(the hypotheses of `MilnorK.integralTheoremD_sharp`). Then every graded ring isomorphism
`φ : K^M_*(K/μ(K)) ≃ K^M_*(L/μ(L))` of the integral Milnor rings modulo roots of unity is
`τ₀_*` or `(-1)^deg ∘ τ₀_*` (multiplication by `(-1)^n` in degree `n`) for a field isomorphism
`τ₀ : K ≃ L`. In every characteristic, and without twist. -/
theorem integralTheoremD
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorKRel (CommGroup.torsion Kˣ) ≃+* MilnorKRel (CommGroup.torsion Lˣ))
    (hφ : IsGraded (φ : MilnorKRel (CommGroup.torsion Kˣ) →+* MilnorKRel (CommGroup.torsion Lˣ)))
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ)) :
    ∃ τ₀ : K ≃+* L, φ = mapEquiv τ₀ (comap_torsion_units_map (τ₀ : K →+* L)) ∨
      φ = (mapEquiv τ₀ (comap_torsion_units_map (τ₀ : K →+* L))).trans
        (negDeg (CommGroup.torsion Lˣ)) := by
  -- Step 1: the rationalization `Φ : 𝒦_*(K) ≃ 𝒦_*(L)`
  let Φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ) :=
    ((torsionEquiv K).trans (ratAlgEquiv φ)).trans (torsionEquiv L).symm
  have hΦ : MilnorKQ.IsGraded Φ.toAlgHom := by
    change MilnorKQ.IsGraded ((torsionEquiv L).symm.toAlgHom.comp
      ((ratAlgEquiv φ).toAlgHom.comp (torsionEquiv K).toAlgHom))
    exact (isGraded_projEquiv_symm _ _).comp
      ((isGraded_ratAlgEquiv hφ).comp (isGraded_projEquiv _ _))
  -- the representatives `ψ x` of `φ₁ [x]`
  let ψ : Kˣ → Lˣ := fun x ↦ (degOneEquiv φ hφ (x : Kˣ ⧸ CommGroup.torsion Kˣ)).out
  have hΦx (x : Kˣ) : Φ (MilnorKQ.ι ⊥ (cls ⊥ (.ofMul x))) = MilnorKQ.ι ⊥ (cls ⊥ (.ofMul (ψ x))) :=
    torsionEquiv_symm_ratAlgEquiv_ι φ hφ x
  have hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls (⊥ : Subgroup Lˣ) (.ofMul (ψ x)) = cls ⊥ (.ofMul y) := by
    intro y
    obtain ⟨q, hq⟩ := (degOneEquiv φ hφ).surjective (y : Lˣ ⧸ CommGroup.torsion Lˣ)
    induction q using QuotientGroup.induction_on with
    | H x =>
      refine ⟨x, mk_torsion_eq_iff_cls_eq.1 ?_⟩
      rw [QuotientGroup.out_eq', hq]
  -- Step 2: Theorem D for the perfect closures inside algebraic closures
  let Ki := perfectClosure K (AlgebraicClosure K)
  let Li := perfectClosure L (AlgebraicClosure L)
  obtain ⟨τ, r, hr, h⟩ := theoremD hK hL Φ hΦ (ringExpChar K) Ki (ringExpChar L) Li
  have hrel : RelFun ψ τ r := fun x ↦ by
    have hx := AlgHom.congr_fun h (MilnorKQ.ι ⊥ (cls ⊥ (.ofMul x)))
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hΦx, MilnorKQ.map_ι, mapRingHom_cls,
      degScale_ι] at hx
    rw [← map_smul, MilnorKQ.ι_inj] at hx
    exact hx
  -- the exponential characteristics agree, since `K^i ≅ L^i`
  have hp : ringExpChar K = ringExpChar L := by
    have : ExpChar Li (ringExpChar K) :=
      expChar_of_injective_ringHom (τ : Ki →+* Li).injective _
    exact ExpChar.eq this inferInstance
  have : ExpChar Ki (ringExpChar L) := hp ▸ (inferInstance : ExpChar Ki (ringExpChar K))
  have : IsPRadical (algebraMap K Ki) (ringExpChar L) :=
    hp ▸ (inferInstance : IsPRadical (algebraMap K Ki) (ringExpChar K))
  -- Step 3: the steps of Theorem Z2
  obtain ⟨ε, m, hεm⟩ := exists_eq_sign_mul_zpow_of_relFun (p := ringExpChar L) hrel hψ hr hND
  obtain ⟨τ', hτ'⟩ := exists_relFun_sign (p := ringExpChar L) hrel hεm
  obtain ⟨τ₀, -, hτ₀⟩ := exists_restrict_of_relFun (p := ringExpChar L) hτ' hψ
  refine ⟨τ₀, eq_mapEquiv_or_of_apply_ι _ (ε := ε) fun x ↦ ?_⟩
  rw [apply_ι_ofMul φ hφ, ← QuotientGroup.out_eq' (degOneEquiv φ hφ _),
    QuotientGroup.eq_iff_div_mem.2 (hτ₀ x)]

/-- **Uniqueness in the integral form of Theorem D modulo roots of unity.** If `K` contains an
element transcendental over the prime field, the field isomorphism `τ₀` of
`MilnorKRel.integralTheoremD` is determined by `φ`. -/
theorem integralTheoremD_unique (hK : ∃ t : K, Transcendental (⊥ : Subfield K) t)
    {φ : MilnorKRel (CommGroup.torsion Kˣ) ≃+* MilnorKRel (CommGroup.torsion Lˣ)}
    {τ₀ τ₁ : K ≃+* L}
    (h₀ : φ = mapEquiv τ₀ (comap_torsion_units_map (τ₀ : K →+* L)) ∨
      φ = (mapEquiv τ₀ (comap_torsion_units_map (τ₀ : K →+* L))).trans
        (negDeg (CommGroup.torsion Lˣ)))
    (h₁ : φ = mapEquiv τ₁ (comap_torsion_units_map (τ₁ : K →+* L)) ∨
      φ = (mapEquiv τ₁ (comap_torsion_units_map (τ₁ : K →+* L))).trans
        (negDeg (CommGroup.torsion Lˣ))) :
    τ₀ = τ₁ := by
  obtain ⟨t, ht⟩ := hK
  have htr (τ : K ≃+* L) : ∃ t : K, Transcendental (primeAlgClosure L) (τ t) :=
    ⟨t, (transcendental_bot_iff fun _ ↦ mem_primeAlgClosure).1
      ((transcendental_bot_map_iff (τ : K →+* L)).2 ht)⟩
  exact eq_of_eq_mapEquiv_or (F := primeAlgClosure L)
    (fun c hc ↦ mem_primeAlgClosure.2 (isAlgebraic_bot_of_pow_eq_one
      (isOfFinOrder_iff_pow_eq_one.1 hc).choose_spec.1
      (by rw [← Units.val_pow_eq_pow_val, (isOfFinOrder_iff_pow_eq_one.1 hc).choose_spec.2,
        Units.val_one])))
    (htr τ₀) (htr τ₁) h₀ h₁

/-- **The two cases of the integral form of Theorem D modulo roots of unity exclude each other**:
if `K` contains an element transcendental over the prime field, `τ_*` is never
`(-1)^deg ∘ τ'_*` on `MilnorKRel (torsion Kˣ)`. -/
theorem mapEquiv_torsion_ne_trans_negDeg (hK : ∃ t : K, Transcendental (⊥ : Subfield K) t)
    (τ τ' : K ≃+* L) :
    mapEquiv τ (comap_torsion_units_map (τ : K →+* L)) ≠
      (mapEquiv τ' (comap_torsion_units_map (τ' : K →+* L))).trans
        (negDeg (CommGroup.torsion Lˣ)) := by
  obtain ⟨t, ht⟩ := hK
  refine mapEquiv_ne_trans_negDeg (F := primeAlgClosure L)
    (fun c hc ↦ mem_primeAlgClosure.2 (isAlgebraic_bot_of_pow_eq_one
      (isOfFinOrder_iff_pow_eq_one.1 hc).choose_spec.1
      (by rw [← Units.val_pow_eq_pow_val, (isOfFinOrder_iff_pow_eq_one.1 hc).choose_spec.2,
        Units.val_one]))) _ _
    ⟨t, (transcendental_bot_iff fun _ ↦ mem_primeAlgClosure).1
      ((transcendental_bot_map_iff (τ' : K →+* L)).2 ht)⟩

end MilnorKRel

end MilnorAlgDep
