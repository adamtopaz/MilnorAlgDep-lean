module

public import MilnorAlgDep.Kronecker.Rational.Higher
public import MilnorAlgDep.Kronecker.Rational.Milnor
public import MilnorAlgDep.Kronecker.Integral.Main
public import MilnorAlgDep.Milnor.DegOne
public import TauCeti.FieldTheory.RatFunc.Map
public import TauCeti.FieldTheory.RatFunc.Automorphism

/-!
# The rational theorem for rational function fields

**Theorem.** Let `k`, `l` be fields of characteristic `0`, `k` algebraic over `ℚ`. Every
isomorphism of graded `ℚ`-algebras `φ : 𝒦_*(k(t)) ≃ 𝒦_*(l(t))` of rational Milnor rings
(`𝒦_* = MilnorKQ ⊥ = ℚ ⊗ K^M_*`) is `r^deg ∘ τ_*` for a field isomorphism `τ : k(t) ≃ l(t)` and
some `r ∈ ℚ`, `r ≠ 0` (`MilnorKQ.exists_eq_degScale_comp_map_ratFunc`).

This is Theorem `thm:genus0` of the working notes (branch `kronecker`), the rational analogue of
Blueprint Remark 9.28, without the hypothesis that `φ` maps constants to constants: that is the
rational form of Blueprint Proposition 9.14 (`Kronecker/Rational/Constants.lean`). Only `k` has to
be algebraic over `ℚ`.

## Proof

* The degree-one part `ψ : k(t)^×_ℚ ≃ l(t)^×_ℚ` of `φ` (`MilnorKQ.degOneEquiv`) and its inverse are
  rationally tame-compatible (`MilnorKQ.isRatTameCompatible_degOne`, rational Lemma 9.6).
* Constants correspond: `ψ (C_K) = C_L` (rational Proposition 9.14).
* Points correspond, with weights in `ℚ ∖ 0` (rational Proposition 9.19).
* Coordinates (steps 3–5 of the notes, `Kronecker.RatLocalCorrespondence.exists_coordinates`): there
  are `σ : k ≃+* l` and a generator `y'` of `l(t)` with `ψ [t - a] = c [y' - σ a]` and
  `ψ [a] = c [σ a]`. Let `τ : k(t) ≃ l(t)` be `σ` on the coefficients and `t ↦ y'`.
* The automorphism `B = c⁻¹^deg ∘ τ⁻¹_* ∘ φ` of `𝒦_*(k(t))` fixes the constants and all `[t - a]`,
  so it is the identity (step 6, `Kronecker.eq_self_of_forall_map_C_eq`).

## Main statements

* `MilnorKQ.exists_eq_degScale_comp_map_ratFunc`: the theorem.
* `MilnorKQ.eq_of_degScale_comp_map_eq`, `MilnorKQ.existsUnique_eq_degScale_comp_map_ratFunc`:
  `τ` and `r` are unique.
* `MilnorKQ.nonempty_algEquiv_ratFunc_iff`: `𝒦_*(k(t)) ≅ 𝒦_*(l(t))` as graded `ℚ`-algebras if and
  only if `k(t) ≅ l(t)`.
* `MilnorKQ.isGraded_iff_ratFunc_rat`: the graded automorphisms of `𝒦_*(ℚ(t))` are exactly the
  `r^deg ∘ τ_*`, `r ≠ 0`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep

open VOf MilnorAlgDep.Kronecker MilnorAlgDep.Kronecker.RatFuncCurve

namespace MilnorKQ

variable {K L : Type*} [Field K] [Field L]

/-! ### Degree-one parts and functoriality for isomorphisms -/

/-- The degree-one part of a graded algebra isomorphism `φ : 𝒦_*(K) ≃ 𝒦_*(L)`, as a `ℚ`-linear
isomorphism `K^×_ℚ ≃ L^×_ℚ`; its inverse is the degree-one part of `φ⁻¹`. -/
def degOneEquiv {H : Subgroup Kˣ} {H' : Subgroup Lˣ} (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H')
    (hφ : IsGraded φ.toAlgHom) : VOf H ≃ₗ[ℚ] VOf H' :=
  LinearEquiv.ofLinearMap (degOne φ.toAlgHom) (degOne φ.symm.toAlgHom)
    (by
      rw [← degOne_comp _ hφ.symm]
      convert degOne_id (H := H')
      ext v
      simp)
    (by
      rw [← degOne_comp _ hφ]
      convert degOne_id (H := H)
      ext v
      simp)

/-- The forward linear map is the degree-one part of the graded isomorphism. -/
theorem degOneEquiv_toLinearMap {H : Subgroup Kˣ} {H' : Subgroup Lˣ}
    (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : IsGraded φ.toAlgHom) :
    (degOneEquiv φ hφ).toLinearMap = degOne φ.toAlgHom :=
  rfl

/-- The inverse linear map is the degree-one part of the inverse graded isomorphism. -/
theorem degOneEquiv_symm_toLinearMap {H : Subgroup Kˣ} {H' : Subgroup Lˣ}
    (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : IsGraded φ.toAlgHom) :
    (degOneEquiv φ hφ).symm.toLinearMap = degOne φ.symm.toAlgHom :=
  rfl

/-- The isomorphism `τ_* : 𝒦_*(K) ≃ 𝒦_*(L)` induced by a field isomorphism `τ`. -/
def mapAlgEquiv (τ : K ≃+* L) :
    MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ) :=
  AlgEquiv.ofAlgHom (map (τ : K →+* L) bot_le) (map (τ.symm : L →+* K) bot_le)
    (algHom_ext_cls fun a ↦ by
      rw [AlgHom.comp_apply, map_ι, map_ι, mapRingHom_cls, mapRingHom_cls, AlgHom.id_apply]
      congr 2
      ext
      simp)
    (algHom_ext_cls fun a ↦ by
      rw [AlgHom.comp_apply, map_ι, map_ι, mapRingHom_cls, mapRingHom_cls, AlgHom.id_apply]
      congr 2
      ext
      simp)

/-- The Milnor algebra equivalence acts by functoriality of the field map. -/
theorem mapAlgEquiv_apply (τ : K ≃+* L) (x : MilnorKQ (⊥ : Subgroup Kˣ)) :
    mapAlgEquiv τ x = map (τ : K →+* L) bot_le x :=
  rfl

/-- `τ_* ∘ τ⁻¹_* = id` on `L^×_ℚ`. -/
theorem mapRingHom_mapRingHom_symm (τ : K ≃+* L) (w : VOf (⊥ : Subgroup Lˣ)) :
    mapRingHom (τ : K →+* L) bot_le (mapRingHom (τ.symm : L →+* K) bot_le w) = w := by
  have : (mapRingHom (τ : K →+* L) bot_le).comp (mapRingHom (τ.symm : L →+* K) bot_le) =
      LinearMap.id := VOf.linearMap_ext fun a ↦ by
    rw [LinearMap.comp_apply, mapRingHom_cls, mapRingHom_cls, LinearMap.id_apply]
    congr 2
    ext
    simp
  exact LinearMap.congr_fun this w

/-- `[τ⁻¹ (τ x)] = [x]`. -/
theorem mapRingHom_symm_ratCls (τ : K ≃+* L) (x : K) :
    mapRingHom (τ.symm : L →+* K) (bot_le : (⊥ : Subgroup Lˣ) ≤ _) (ratCls (τ x)) = ratCls x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hτx : τ x ≠ 0 := (map_ne_zero τ).2 hx
  rw [ratCls_of_ne_zero hτx, mapRingHom_cls, ratCls_of_ne_zero hx]
  congr 2
  ext
  simp

/-- `[τ x]` in terms of `mapRingHom`. -/
theorem mapRingHom_ratCls (τ : K ≃+* L) (x : K) :
    mapRingHom (τ : K →+* L) (bot_le : (⊥ : Subgroup Kˣ) ≤ _) (ratCls x) = ratCls (τ x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ratCls_zero, map_zero, map_zero, ratCls_zero]
  have hτx : τ x ≠ 0 := (map_ne_zero τ).2 hx
  rw [ratCls_of_ne_zero hτx, ratCls_of_ne_zero hx, mapRingHom_cls]
  congr 2
  ext
  simp

/-! ### The theorem -/

variable {k l : Type*} [Field k] [Field l] [CharZero k] [CharZero l]

/-- **The rational theorem for rational function fields** (Theorem `thm:genus0` of the working
notes; the rational analogue of Blueprint Remark 9.28, in the conventions of `theoremD`). Let
`k`, `l` be fields of characteristic `0`, with `k` algebraic over `ℚ`. Every isomorphism of
graded `ℚ`-algebras `φ : 𝒦_*(k(t)) ≃ 𝒦_*(l(t))` of rational Milnor rings is `r^deg ∘ τ_*` for a
field isomorphism `τ : k(t) ≃ l(t)` and some `r ∈ ℚ`, `r ≠ 0`.

See also `MilnorKQ.existsUnique_eq_degScale_comp_map_functionField'` in
`Kronecker/Rational/CurveTheorem.lean` for curves of every genus when both bases are algebraic
over `ℚ`. For such bases, the result here is its rational function field case. -/
theorem exists_eq_degScale_comp_map_ratFunc [Algebra.IsAlgebraic ℚ k]
    (φ : MilnorKQ (⊥ : Subgroup (RatFunc k)ˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup (RatFunc l)ˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃ (τ : RatFunc k ≃+* RatFunc l) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom =
        (degScale (⊥ : Subgroup (RatFunc l)ˣ) r).comp
          (map (τ : RatFunc k →+* RatFunc l) bot_le) := by
  set ψ := degOneEquiv φ hφ
  have hψ : IsRatTameCompatible (ratFuncCurveData l) ψ.toLinearMap :=
    isRatTameCompatible_degOne hφ _
  have hψ' : IsRatTameCompatible (ratFuncCurveData k) ψ.symm.toLinearMap :=
    isRatTameCompatible_degOne hφ.symm _
  have hconst : ∀ v, ψ v ∈ constSubmodule (constants l) ↔ v ∈ constSubmodule (constants k) :=
    map_mem_constSubmodule_iff_mem_of_bijective (ratFuncCurveData l) ψ (ratFuncCurveData k) hψ
      fun _ ↦ isAlgebraic_of_mem_constants
  obtain ⟨C⟩ := exists_ratLocalCorrespondence (ratFuncCurveData k) (ratFuncCurveData l)
    (ratFuncCurveData_allPlaces k) (ratFuncCurveData_allPlaces l) ψ hψ hψ' hconst
  obtain ⟨σ, y', hy', hXa, hCa⟩ := C.exists_coordinates hconst
  set c := C.weight
  have hc : c ≠ 0 := C.weight_ne_zero
  -- the field isomorphism `τ`
  set τ : RatFunc k ≃+* RatFunc l :=
    (TauCeti.RatFunc.mapRingEquiv σ).trans (RatFunc.algEquivOfAdjoinEqTop hy').toRingEquiv
  have hτC (a : k) : τ (RatFunc.C a) = RatFunc.C (σ a) := by
    change RatFunc.algEquivOfAdjoinEqTop hy' (TauCeti.RatFunc.mapRingEquiv σ (RatFunc.C a)) = _
    rw [TauCeti.RatFunc.mapRingEquiv_C, ← RatFunc.algebraMap_eq_C, AlgEquiv.commutes]
  have hτX : τ RatFunc.X = y' := by
    change RatFunc.algEquivOfAdjoinEqTop hy' (TauCeti.RatFunc.mapRingEquiv σ RatFunc.X) = _
    rw [TauCeti.RatFunc.mapRingEquiv_X, RatFunc.algEquivOfAdjoinEqTop_X]
  -- the automorphism `B = c⁻¹^deg ∘ τ⁻¹_* ∘ φ`
  set B := (φ.trans (mapAlgEquiv τ.symm)).trans (degScaleEquiv c⁻¹ (inv_ne_zero hc))
  have hBalg : B.toAlgHom = (degScale ⊥ c⁻¹).comp ((map (τ.symm : _ →+* _) bot_le).comp
      φ.toAlgHom) := AlgHom.ext fun x ↦ by
    change B x = _
    rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, degScaleEquiv_apply, mapAlgEquiv_apply]
    rfl
  have hB : IsGraded B.toAlgHom := by
    rw [hBalg]
    exact (isGraded_degScale _).comp ((isGraded_map _ _).comp hφ)
  set β := degOneEquiv B hB
  have hβv (v : VOf (⊥ : Subgroup (RatFunc k)ˣ)) :
      β v = c⁻¹ • mapRingHom (τ.symm : _ →+* _) bot_le (ψ v) := by
    change degOne B.toAlgHom v = _
    rw [hBalg, degOne_comp _ ((isGraded_map _ _).comp hφ), degOne_comp _ hφ, degOne_degScale,
      degOne_map]
    rfl
  have hβ : IsRatTameCompatible (ratFuncCurveData k) β.toLinearMap :=
    isRatTameCompatible_degOne hB _
  have hβ' : IsRatTameCompatible (ratFuncCurveData k) β.symm.toLinearMap :=
    isRatTameCompatible_degOne hB.symm _
  have hβτ (x : RatFunc k) (h : ψ (ratCls x) = c • ratCls (τ x)) : β (ratCls x) = ratCls x := by
    rw [hβv, h, map_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, mapRingHom_symm_ratCls]
  have hβC (a : k) : β (ratCls (RatFunc.C a)) = ratCls (RatFunc.C a) :=
    hβτ _ (by rw [hτC]; exact hCa a)
  have hβX (a : k) : β (ratCls (RatFunc.X - RatFunc.C a)) = ratCls (RatFunc.X - RatFunc.C a) :=
    hβτ _ (by rw [map_sub, hτX, hτC]; exact hXa a)
  have hβid := eq_self_of_forall_map_C_eq hβ hβ' hβC hβX
  -- conclusion: `ψ = c • τ_*`
  refine ⟨τ, c, hc, eq_degScale_comp_map hφ _ bot_le c fun x ↦ ?_⟩
  have h1 := hβid (cls ⊥ (.ofMul x))
  rw [hβv] at h1
  have h2 : mapRingHom (τ.symm : RatFunc l →+* RatFunc k) bot_le (ψ (cls ⊥ (.ofMul x))) =
      c • cls ⊥ (.ofMul x) := by
    conv_rhs => rw [← h1]
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have h3 := congrArg (mapRingHom (H' := (⊥ : Subgroup (RatFunc l)ˣ))
    (τ : RatFunc k →+* RatFunc l) bot_le) h2
  rw [mapRingHom_mapRingHom_symm, map_smul, mapRingHom_cls] at h3
  exact h3

/-- Roots of unity of `l(t)` are constants. -/
theorem mem_constants_of_pow_eq_one {ζ : RatFunc l} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    ζ ∈ constants l := by
  refine (ratFuncCurveData l).mem_of_isAlgebraic (IsIntegral.isAlgebraic ?_)
  exact ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn, by simp [h]⟩

omit [CharZero k] in
/-- **Uniqueness**: for `r ≠ 0`, `r^deg ∘ τ_* = r'^deg ∘ τ'_*` implies `τ = τ'` and `r = r'`. On
degree one `r [τ x] = r' [τ' x]`; `x = 2` gives `r = r'`, and then `ρ = τ ∘ τ'⁻¹` multiplies every
element by a root of unity, which is a constant; comparing `ρ t`, `ρ (t + 1)`, `ρ (c + t)` shows
that `ρ` fixes `t` and the constants. -/
theorem eq_of_degScale_comp_map_eq {τ τ' : RatFunc k ≃+* RatFunc l} {r r' : ℚ} (hr : r ≠ 0)
    (h : (degScale (⊥ : Subgroup (RatFunc l)ˣ) r).comp (map (τ : RatFunc k →+* RatFunc l) bot_le) =
      (degScale (⊥ : Subgroup (RatFunc l)ˣ) r').comp
        (map (τ' : RatFunc k →+* RatFunc l) bot_le)) :
    τ = τ' ∧ r = r' := by
  have h1 (x : RatFunc k) : r • ratCls (τ x) = r' • ratCls (τ' x) := by
    have := LinearMap.congr_fun (congrArg degOne h) (ratCls x)
    rwa [degOne_degScale_comp_map, degOne_degScale_comp_map, LinearMap.smul_apply,
      LinearMap.smul_apply, mapRingHom_ratCls, mapRingHom_ratCls] at this
  have hrr' : r = r' := by
    have h2 := h1 2
    rw [map_ofNat, map_ofNat, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h2
    refine h2.resolve_right fun h0 ↦ ?_
    obtain ⟨n, hn, h2n⟩ := (ratCls_eq_zero_iff two_ne_zero).1 h0
    exact notTorsion_two n hn h2n
  subst hrr'
  set ρ : RatFunc l ≃+* RatFunc l := τ'.symm.trans τ
  have hρ (y : RatFunc l) : ρ y = τ (τ'.symm y) := rfl
  -- `ρ` multiplies every element by a constant root of unity
  have hζ (y : RatFunc l) (hy : y ≠ 0) : ∃ z : l, ρ y = RatFunc.C z * y := by
    have h3 := h1 (τ'.symm y)
    rw [RingEquiv.apply_symm_apply] at h3
    have h4 := smul_right_injective _ hr h3
    obtain ⟨ζ, ⟨n, hn, hζn⟩, h5⟩ := (ratCls_eq_ratCls_iff ((map_ne_zero ρ).2 hy) hy).1 h4
    obtain ⟨z, hz⟩ := mem_constants.mp (mem_constants_of_pow_eq_one hn hζn)
    exact ⟨z, by rw [h5, ← hz, RatFunc.algebraMap_eq_C]⟩
  have hlin {a b : l} (h' : RatFunc.C a * RatFunc.X + RatFunc.C b = 0) : a = 0 ∧ b = 0 :=
    _root_.RatFunc.C_mul_X_add_C_eq_zero_iff.1 h'
  -- `ρ` fixes `t`
  have hX : ρ RatFunc.X = RatFunc.X := by
    obtain ⟨a, ha⟩ := hζ RatFunc.X RatFunc.X_ne_zero
    obtain ⟨b, hb⟩ := hζ (RatFunc.X + 1) (by
      rw [← map_one RatFunc.C, ← sub_neg_eq_add, ← map_neg]
      exact TauCeti.RatFunc.X_sub_C_ne_zero _)
    rw [map_add, map_one, ha] at hb
    have := hlin (a := a - b) (b := 1 - b) (by
      rw [map_sub, map_sub, map_one]
      linear_combination hb)
    rw [ha, show a = 1 by linear_combination this.1 - this.2, map_one, one_mul]
  -- `ρ` fixes the constants
  have hC (c : l) : ρ (RatFunc.C c) = RatFunc.C c := by
    rcases eq_or_ne c 0 with rfl | hc
    · rw [map_zero, map_zero]
    obtain ⟨z, hz⟩ := hζ (RatFunc.C c) (C_ne_zero hc)
    obtain ⟨z', hz'⟩ := hζ (RatFunc.C c + RatFunc.X) (by
      rw [add_comm, ← sub_neg_eq_add, ← map_neg]
      exact TauCeti.RatFunc.X_sub_C_ne_zero _)
    rw [map_add, hX, hz] at hz'
    have := hlin (a := 1 - z') (b := z * c - z' * c) (by
      rw [map_sub, map_sub, map_one, map_mul, map_mul]
      linear_combination hz')
    have hz'1 : z' = 1 := by linear_combination -this.1
    have hz1 : z = 1 := by
      have h6 : (z - 1) * c = 0 := by linear_combination this.2 + c * hz'1
      exact sub_eq_zero.1 ((mul_eq_zero.1 h6).resolve_right hc)
    rw [hz, hz1, map_one, one_mul]
  -- so `ρ` is the identity
  set ρa : RatFunc l ≃ₐ[l] RatFunc l :=
    { ρ with commutes' := fun c ↦ by rw [RatFunc.algebraMap_eq_C]; exact hC c }
  have hρa : ρa = AlgEquiv.refl := RatFunc.algEquiv_ext hX
  refine ⟨RingEquiv.ext fun x ↦ ?_, rfl⟩
  have := congrArg (fun e : RatFunc l ≃ₐ[l] RatFunc l ↦ e (τ' x)) hρa
  change ρ (τ' x) = τ' x at this
  rwa [hρ, RingEquiv.symm_apply_apply] at this

/-- **Existence and uniqueness**: the field isomorphism `τ` and the factor `r` of
`MilnorKQ.exists_eq_degScale_comp_map_ratFunc` are unique. -/
theorem existsUnique_eq_degScale_comp_map_ratFunc [Algebra.IsAlgebraic ℚ k]
    (φ : MilnorKQ (⊥ : Subgroup (RatFunc k)ˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup (RatFunc l)ˣ))
    (hφ : IsGraded φ.toAlgHom) :
    ∃! p : (RatFunc k ≃+* RatFunc l) × ℚ, p.2 ≠ 0 ∧
      φ.toAlgHom =
        (degScale (⊥ : Subgroup (RatFunc l)ˣ) p.2).comp
          (map (p.1 : RatFunc k →+* RatFunc l) bot_le) := by
  obtain ⟨τ, r, hr, h⟩ := exists_eq_degScale_comp_map_ratFunc φ hφ
  refine ⟨(τ, r), ⟨hr, h⟩, fun ⟨τ', r'⟩ ⟨_, h'⟩ ↦ ?_⟩
  obtain ⟨hτ, hr'⟩ := eq_of_degScale_comp_map_eq hr (h.symm.trans h')
  rw [hτ, hr']

/-- **Rational function fields are determined by their rational Milnor rings**: for fields `k`, `l`
of characteristic `0` with `k` algebraic over `ℚ`, `𝒦_*(k(t))` and `𝒦_*(l(t))` are isomorphic as
graded `ℚ`-algebras if and only if `k(t)` and `l(t)` are isomorphic fields. -/
theorem nonempty_algEquiv_ratFunc_iff [Algebra.IsAlgebraic ℚ k] :
    (∃ φ : MilnorKQ (⊥ : Subgroup (RatFunc k)ˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup (RatFunc l)ˣ),
        IsGraded φ.toAlgHom) ↔ Nonempty (RatFunc k ≃+* RatFunc l) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun ⟨τ⟩ ↦ ⟨mapAlgEquiv τ, isGraded_map _ _⟩⟩
  obtain ⟨τ, -⟩ := exists_eq_degScale_comp_map_ratFunc φ hφ
  exact ⟨τ⟩

/-- **The graded automorphisms of `𝒦_*(ℚ(t))`**: an algebra automorphism `φ` of the rational
Milnor ring of `ℚ(t)` is graded if and only if `φ = r^deg ∘ τ_*` for a field automorphism `τ` of
`ℚ(t)` and some `r ∈ ℚ`, `r ≠ 0`. -/
theorem isGraded_iff_ratFunc_rat
    (φ : MilnorKQ (⊥ : Subgroup (RatFunc ℚ)ˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup (RatFunc ℚ)ˣ)) :
    IsGraded φ.toAlgHom ↔ ∃ (τ : RatFunc ℚ ≃+* RatFunc ℚ) (r : ℚ), r ≠ 0 ∧
      φ.toAlgHom =
        (degScale (⊥ : Subgroup (RatFunc ℚ)ˣ) r).comp
          (map (τ : RatFunc ℚ →+* RatFunc ℚ) bot_le) := by
  refine ⟨exists_eq_degScale_comp_map_ratFunc φ, fun ⟨τ, r, _, h⟩ ↦ ?_⟩
  rw [h]
  exact isGraded_degScale_comp_map _ _ _

end MilnorKQ

end MilnorAlgDep
