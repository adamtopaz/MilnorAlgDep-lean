module

public import MilnorAlgDep.Milnor.Comparison.Rational
public import MilnorAlgDep.Milnor.Integral.DegOne
public import MilnorAlgDep.Milnor.TheoremD

/-!
# Theorem D for the integral Milnor ring

The integral corollary of Blueprint Theorem D (Section 1.2, proved in Section 7.4), stated in
Blueprint Theorem 11.7; see `notes/integral.md`, Theorem Z1.

Let `K` and `L` be fields each containing two elements algebraically independent over the prime
field, and let `φ : K^M_*(K) → K^M_*(L)` be a graded ring isomorphism of integral Milnor rings
(`MilnorK.IsGraded`). Then there are a field isomorphism `τ : K^i → L^i` of perfect closures and
`r ∈ ℚ^×` such that `φ` and `r^deg ∘ τ_*` agree after passing to the rational Milnor ring of
`L^i` (`MilnorK.integralTheoremD`); in degree one, `[φ₁ x] = r • [τ x]` in `(L^i)^× ⊗ ℚ`
(`MilnorK.integralTheoremD_degOne`).

The proof is a base change: `id_ℚ ⊗ φ`, transported along the comparison isomorphisms
`ratEquiv : ℚ ⊗ K^M_*(-) ≃ 𝒦_*(-)`, is a graded isomorphism `𝒦_*(K) → 𝒦_*(L)`
(`MilnorK.ratAlgEquiv`), to which `theoremD` applies.

The sharp form (the scalar is `±1` and `τ` comes from an isomorphism `K ≅ L`, under a
non-divisibility hypothesis) is `MilnorAlgDep.Milnor.Integral.Sharp`.

## Main definitions

* `MilnorK.ratHom φ : 𝒦_*(K) →ₐ[ℚ] 𝒦_*(L)`, the rationalization of a ring homomorphism
  `φ : K^M_*(K) → K^M_*(L)`, characterized by `ratHom φ ∘ toMilnorKQ = toMilnorKQ ∘ φ`.
* `MilnorK.ratAlgEquiv φ`: the same for a ring isomorphism.
-/

@[expose] public section

namespace MilnorAlgDep

namespace MilnorK

open VOf TensorProduct

variable {K L M : Type*} [Field K] [Field L] [Field M]

/-- `τ_*` commutes with the rationalization maps `toMilnorKQ`. -/
theorem toMilnorKQ_comp_map (τ : K →+* L) :
    (toMilnorKQ L).comp (map τ) = (MilnorKQ.map τ bot_le).toRingHom.comp (toMilnorKQ K) :=
  ringHom_ext fun a ↦ by
    simp only [RingHom.comp_apply, map_ι, toMilnorKQ_ι, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, MilnorKQ.map_ι, mapRingHom_cls]

theorem toMilnorKQ_map (τ : K →+* L) (x : MilnorK K) :
    toMilnorKQ L (map τ x) = MilnorKQ.map τ bot_le (toMilnorKQ K x) :=
  RingHom.congr_fun (toMilnorKQ_comp_map τ) x

/-- Two `ℚ`-algebra homomorphisms out of `𝒦_*(K)` agreeing on the image of
`toMilnorKQ : K^M_*(K) → 𝒦_*(K)` are equal. -/
theorem milnorKQ_algHom_ext {A : Type*} [Ring A] [Algebra ℚ A]
    {f g : MilnorKQ (⊥ : Subgroup Kˣ) →ₐ[ℚ] A} (h : ∀ x, f (toMilnorKQ K x) = g (toMilnorKQ K x)) :
    f = g :=
  MilnorKQ.algHom_ext_cls fun a ↦ by rw [← toMilnorKQ_ι, h]

section Rationalization

/-- The rationalization `𝒦_*(K) → 𝒦_*(L)` of a ring homomorphism `φ : K^M_*(K) → K^M_*(L)`:
`id_ℚ ⊗ φ`, transported along the comparison isomorphisms `ratEquiv`. -/
noncomputable def ratHom (φ : MilnorK K →+* MilnorK L) :
    MilnorKQ (⊥ : Subgroup Kˣ) →ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ) :=
  (ratEquiv L).toAlgHom.comp
    ((Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) φ.toIntAlgHom).comp (ratEquiv K).symm.toAlgHom)

@[simp]
theorem ratHom_toMilnorKQ (φ : MilnorK K →+* MilnorK L) (x : MilnorK K) :
    ratHom φ (toMilnorKQ K x) = toMilnorKQ L (φ x) := by
  rw [ratHom, AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← ratEquiv_one_tmul,
    AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply]
  exact ratEquiv_one_tmul L (φ x)

theorem ratHom_comp_toMilnorKQ (φ : MilnorK K →+* MilnorK L) :
    (ratHom φ).toRingHom.comp (toMilnorKQ K) = (toMilnorKQ L).comp φ :=
  RingHom.ext (ratHom_toMilnorKQ φ)

theorem ratHom_comp (φ : MilnorK K →+* MilnorK L) (φ' : MilnorK L →+* MilnorK M) :
    ratHom (φ'.comp φ) = (ratHom φ').comp (ratHom φ) :=
  milnorKQ_algHom_ext fun x ↦ by simp

theorem ratHom_id : ratHom (RingHom.id (MilnorK K)) = AlgHom.id ℚ _ :=
  milnorKQ_algHom_ext fun x ↦ by simp

/-- The rationalization of a graded ring homomorphism is graded: `ratEquiv` identifies `𝒦_n`
with the `ℚ`-span of `1 ⊗ K^M_n` (`grade_bot_eq_span`). -/
theorem isGraded_ratHom {φ : MilnorK K →+* MilnorK L} (hφ : IsGraded φ) :
    MilnorKQ.IsGraded (ratHom φ) := by
  intro n
  rw [grade_bot_eq_span, Submodule.map_span_le]
  rintro _ ⟨x, hx, rfl⟩
  change ratHom φ (ratEquiv K ((1 : ℚ) ⊗ₜ x)) ∈ _
  rw [ratEquiv_one_tmul, ratHom_toMilnorKQ]
  exact toMilnorKQ_mem_grade (hφ n x hx)

/-- The rationalization `𝒦_*(K) ≃ 𝒦_*(L)` of a ring isomorphism `K^M_*(K) ≃ K^M_*(L)`. -/
noncomputable def ratAlgEquiv (φ : MilnorK K ≃+* MilnorK L) :
    MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ) :=
  AlgEquiv.ofAlgHom (ratHom φ.toRingHom) (ratHom φ.symm.toRingHom)
    (milnorKQ_algHom_ext fun x ↦ by simp)
    (milnorKQ_algHom_ext fun x ↦ by simp)

theorem ratAlgEquiv_toAlgHom (φ : MilnorK K ≃+* MilnorK L) :
    (ratAlgEquiv φ).toAlgHom = ratHom φ.toRingHom :=
  rfl

@[simp]
theorem ratAlgEquiv_toMilnorKQ (φ : MilnorK K ≃+* MilnorK L) (x : MilnorK K) :
    ratAlgEquiv φ (toMilnorKQ K x) = toMilnorKQ L (φ x) :=
  ratHom_toMilnorKQ _ x

end Rationalization

/-- If `φ` and `r^deg ∘ τ_*` agree after passing to `𝒦_*(L^i)` (as in `integralTheoremD`), then
in degree one `[φ₁ x] = r • [τ x]` in `(L^i)^× ⊗ ℚ`. -/
theorem cls_degOne_eq_smul_of_comp_eq {Ki Li : Type*} [Field Ki] [Field Li] [Algebra K Ki]
    [Algebra L Li] {φ : MilnorK K →+* MilnorK L} (hφ : IsGraded φ) {τ : Ki →+* Li} {r : ℚ}
    (h : (toMilnorKQ Li).comp ((map (algebraMap L Li)).comp φ) =
      ((MilnorKQ.degScale (⊥ : Subgroup Liˣ) r).toRingHom.comp
        (MilnorKQ.map τ bot_le).toRingHom).comp ((toMilnorKQ Ki).comp (map (algebraMap K Ki))))
    (x : Kˣ) :
    cls (⊥ : Subgroup Liˣ)
        (.ofMul (Units.map (algebraMap L Li : L →* Li) (Additive.toMul (degOne φ (.ofMul x))))) =
      r • cls ⊥ (.ofMul (Units.map (τ : Ki →* Li) (Units.map (algebraMap K Ki : K →* Ki) x))) := by
  have hx := RingHom.congr_fun h (ι K (.ofMul x))
  have hy : degOne φ (.ofMul x) = .ofMul (Additive.toMul (degOne φ (.ofMul x))) := rfl
  simp only [RingHom.comp_apply, hφ.apply_ι] at hx
  rw [hy] at hx
  simp only [map_ι, toMilnorKQ_ι, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, MilnorKQ.map_ι, mapRingHom_cls, MilnorKQ.degScale_ι] at hx
  rw [← map_smul, MilnorKQ.ι_inj] at hx
  exact hx

/-- **Theorem D for the integral Milnor ring** (integral corollary of Blueprint Theorem D, Blueprint
Theorem 11.7; `notes/integral.md`, Theorem Z1). Let `K` and `L` be fields each containing two
elements algebraically independent over the prime field, `φ : K^M_*(K) ≃ K^M_*(L)` a graded ring
isomorphism of integral Milnor rings, and `K^i`, `L^i` perfect closures. Then there are a field
isomorphism `τ : K^i ≅ L^i` and `r ∈ ℚ`, `r ≠ 0`, such that `φ` and `r^deg ∘ τ_*` agree after
passing to the rational Milnor ring of `L^i`: the two ring homomorphisms
`K^M_*(K) → K^M_*(L) → K^M_*(L^i) → 𝒦_*(L^i)` and
`K^M_*(K) → K^M_*(K^i) → 𝒦_*(K^i) → 𝒦_*(L^i)` (the last map `r^deg ∘ τ_*`) are equal. -/
theorem integralTheoremD
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L))
    (pK : ℕ) [ExpChar K pK] (Ki : Type*) [Field Ki] [Algebra K Ki] [ExpChar Ki pK]
    [PerfectRing Ki pK] [IsPerfectClosure (algebraMap K Ki) pK]
    (pL : ℕ) [ExpChar L pL] (Li : Type*) [Field Li] [Algebra L Li] [ExpChar Li pL]
    [PerfectRing Li pL] [IsPerfectClosure (algebraMap L Li) pL] :
    ∃ (τ : Ki ≃+* Li) (r : ℚ), r ≠ 0 ∧
      (toMilnorKQ Li).comp ((map (algebraMap L Li)).comp (φ : MilnorK K →+* MilnorK L)) =
        ((MilnorKQ.degScale (⊥ : Subgroup Liˣ) r).toRingHom.comp
          (MilnorKQ.map (τ : Ki →+* Li) bot_le).toRingHom).comp
          ((toMilnorKQ Ki).comp (map (algebraMap K Ki))) := by
  obtain ⟨τ, r, hr, h⟩ := theoremD hK hL (ratAlgEquiv φ) (isGraded_ratHom hφ) pK Ki pL Li
  refine ⟨τ, r, hr, ringHom_ext fun a ↦ ?_⟩
  have ha := AlgHom.congr_fun h (toMilnorKQ K (ι K (.ofMul a)))
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ratAlgEquiv_toMilnorKQ] at ha
  simp only [RingHom.comp_apply, toMilnorKQ_map, RingHom.coe_coe, AlgHom.toRingHom_eq_coe]
  exact ha

/-- **Theorem D for the integral Milnor ring, in degree one** (integral corollary of Blueprint
Theorem D; `notes/integral.md`, Theorem Z1). Under the hypotheses of `integralTheoremD`, there
are a field isomorphism `τ : K^i ≅ L^i` and `r ∈ ℚ`, `r ≠ 0`, such that `[φ₁ x] = r • [τ x]` in
`(L^i)^× ⊗ ℚ` for all `x ∈ K^×`, where `φ₁ : K^× → L^×` is the degree one part of `φ`
(`φ {x} = {φ₁ x}`). -/
theorem integralTheoremD_degOne
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L))
    (pK : ℕ) [ExpChar K pK] (Ki : Type*) [Field Ki] [Algebra K Ki] [ExpChar Ki pK]
    [PerfectRing Ki pK] [IsPerfectClosure (algebraMap K Ki) pK]
    (pL : ℕ) [ExpChar L pL] (Li : Type*) [Field Li] [Algebra L Li] [ExpChar Li pL]
    [PerfectRing Li pL] [IsPerfectClosure (algebraMap L Li) pL] :
    ∃ (τ : Ki ≃+* Li) (r : ℚ), r ≠ 0 ∧ ∀ x : Kˣ,
      cls (⊥ : Subgroup Liˣ) (.ofMul (Units.map (algebraMap L Li : L →* Li)
          (Additive.toMul (degOne (φ : MilnorK K →+* MilnorK L) (.ofMul x))))) =
        r • cls ⊥ (.ofMul (Units.map ((τ : Ki →+* Li) : Ki →* Li)
          (Units.map (algebraMap K Ki : K →* Ki) x))) := by
  obtain ⟨τ, r, hr, h⟩ := integralTheoremD hK hL φ hφ pK Ki pL Li
  exact ⟨τ, r, hr, cls_degOne_eq_smul_of_comp_eq hφ h⟩

end MilnorK

end MilnorAlgDep
