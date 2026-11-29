module

public import MilnorAlgDep.Kronecker.Rational.Constants

/-!
# The rational local theory: points correspond

Rational form of Blueprint Lemma 9.17 and Proposition 9.19 (step 3 of the proof of the theorem for
rational function fields in the working notes), and the weight identity used in step 4.

Let `DK`, `DL` be curve data for `(K, k)` and `(L, l)` such that every valuation ring containing
the constants is the ring of a point (`CurveData.AllPlaces`), and `ψ : K^×_ℚ → L^×_ℚ` rationally
tame-compatible, torsion-injective, with `ψ [kˣ] ⊆ C_L`.

* Rational form of Blueprint Lemma 9.17 (`Kronecker.exists_ordQ_map_eq_mul`): for every point `P`
  of `L` at which `m_P ∘ ψ ≠ 0` there are a point `Q` of `K` and `r ∈ ℚ ∖ 0` with
  `m_P ∘ ψ = r · ord_Q`, and `u_P ∘ ψ` vanishes on the principal units `1 + 𝔪_Q`.
* Rational form of Blueprint Proposition 9.19 (`Kronecker.RatLocalCorrespondence`,
  `Kronecker.exists_ratLocalCorrespondence`): if `ψ` is a `ℚ`-linear isomorphism, `ψ` and `ψ⁻¹`
  are rationally tame-compatible and `ψ (C_K) = C_L`, there are a bijection `π` from the points of
  `L` to the points of `K` and weights `r_P ∈ ℚ ∖ 0` with `m_P ∘ ψ = r_P · m_{π P}`, and
  `u_P (ψ v) = 0 ↔ u_{π P} v = 0`.
* The weight identity (`Kronecker.RatLocalCorrespondence.finsum_deg_mul_r_mul_ord`): for every
  `x ∈ Kˣ`, `∑_P deg P · r_P · ord_{π P} x = 0` (the product formula on `L` applied to `ψ [x]`).

Unlike the integral case, the weights `r_P` need not be `±1`: `r^deg ∘ φ` multiplies them by `r`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function VOf CurveData

variable {K L : Type*} [Field K] [Field L] {k : Subfield K} {l : Subfield L} {X Y : Type*}

/-- Two normalized valuations which are proportional (with a rational factor) are equal. -/
theorem eq_of_ord_eq_mul_rat (D : CurveData K k X) {Q Q₀ : X} {t : ℚ}
    (h : ∀ x : Kˣ, (D.ord Q x : ℚ) = t * D.ord Q₀ x) : t = 1 ∧ Q = Q₀ := by
  obtain ⟨ϖ₀, hϖ₀0, hϖ₀⟩ := exists_ord_eq_one (D := D) Q₀
  have ht : t = (D.ord Q ϖ₀ : ℚ) := by
    have := h (Units.mk0 ϖ₀ hϖ₀0)
    rw [Units.val_mk0, hϖ₀, Int.cast_one, mul_one] at this
    exact this.symm
  have h' : ∀ x : K, x ≠ 0 → D.ord Q x = D.ord Q ϖ₀ * D.ord Q₀ x := fun x hx ↦ by
    have := h (Units.mk0 x hx)
    rw [ht, Units.val_mk0] at this
    exact_mod_cast this
  obtain ⟨h1, h2⟩ := eq_of_ord_eq_mul h'
  exact ⟨by rw [ht, h1, Int.cast_one], h2⟩

/-! ### Rational form of Blueprint Lemma 9.17: the point under a point -/

section E8

variable (DK : CurveData K k X) {DL : CurveData L l Y}
  {ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}

/-- **Rational form of Blueprint Lemma 9.17** (The point under a point). Let `ψ` be rationally
tame-compatible and torsion-injective with `ψ [kˣ] ⊆ C_L`, `DK` with `AllPlaces`, and `P` a point
of `L` at which `m_P ∘ ψ ≠ 0`. Then there are a point `Q` of `K` and `r ∈ ℚ ∖ 0` with
`m_P (ψ [x]) = r · ord_Q x` for all `x`, and `u_P (ψ [w]) = 0` for all principal units `w` at `Q`.

Proof: the tame pair `(m_P ∘ ψ, u_P ∘ ψ)` for `k ⊆ K` has a valuation ring `O ≠ K` containing `k`
whose units are the kernel of `m = m_P ∘ ψ`, and `u` vanishes on `1 + 𝔪_O` (places theorem,
Blueprint Theorem 9.12 (b); `trdeg (K | k) ≤ 1`). By `AllPlaces`, `O = O_Q`; if `ϖ` is a
uniformizer at `Q`, every `x` is `ϖ ^ ord_Q x` times a unit, so `m x = ord_Q x · m ϖ`. -/
theorem exists_ordQ_map_eq_mul [CharZero K] (hAll : DK.AllPlaces) (hψ : IsRatTameCompatible DL ψ)
    (hT1 : ∀ c : Kˣ, (c : K) ∈ k → ψ (cls ⊥ (.ofMul c)) ∈ constSubmodule l)
    (hinj : ∀ c : Kˣ, ψ (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
    (P : Y) (hP : ∃ x : Kˣ, DL.ordQ P (ψ (cls ⊥ (.ofMul x))) ≠ 0) :
    ∃ Q : X, ∃ r : ℚ, r ≠ 0 ∧
      (∀ x : Kˣ, DL.ordQ P (ψ (cls ⊥ (.ofMul x))) = r * DK.ord Q x) ∧
      ∀ w : Kˣ, w ∈ DK.oneUnits Q → DL.unitQ P (ψ (cls ⊥ (.ofMul w))) = 0 := by
  set T := ratTamePair DL hψ P k hT1 (fun c _ h ↦ hinj c h)
  have hm (x : Kˣ) : T.m x = DL.ordQ P (ψ (cls ⊥ (.ofMul x))) := ratTamePair_m_units hψ x
  have hu (x : Kˣ) : T.u x = DL.unitQ P (ψ (cls ⊥ (.ofMul x))) := ratTamePair_u_units hψ x
  have halg := DK.not_algebraicIndependent
  have hm0 : ∃ z, z ≠ 0 ∧ T.m z ≠ 0 := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨x, x.ne_zero, by rw [hm]; exact hx⟩
  set O := T.valuationSubring
  have hO : O ≠ ⊤ := by
    rw [Ne, TamePair.valuationSubring_eq_top_iff]
    push Not
    exact hm0
  have hk : ∀ c ∈ k, c ∈ O := fun c hc ↦ TamePair.mem_valuationSubring_of_mem hc
  obtain ⟨Q, hQ⟩ := hAll O hO hk
  have heq := (DK.v Q).isEquiv_valuation_valuationSubring
  rw [hQ] at heq
  have hunit (x : Kˣ) : DK.v Q x = 1 ↔ DL.ordQ P (ψ (cls ⊥ (.ofMul x))) = 0 := by
    rw [heq.eq_one_iff_eq_one, TamePair.valuation_eq_one_iff halg x.ne_zero, hm]
  obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DK) Q
  set ϖu := Units.mk0 ϖ hϖ0
  refine ⟨Q, DL.ordQ P (ψ (cls ⊥ (.ofMul ϖu))), fun h ↦ ?_, fun x ↦ ?_, fun w hw ↦ ?_⟩
  · have := (hunit ϖu).2 h
    rw [← ord_eq_zero_iff ϖu.ne_zero, Units.val_mk0, hϖ] at this
    exact one_ne_zero this
  · set n := DK.ord Q x
    have h1 : DK.v Q ((x / ϖu ^ n : Kˣ) : K) = 1 := by
      rw [← ord_eq_zero_iff (Units.ne_zero _), Units.val_div_eq_div_val,
        Units.val_zpow_eq_zpow_val, ord_div x.ne_zero (zpow_ne_zero _ ϖu.ne_zero), ord_zpow,
        Units.val_mk0, hϖ, mul_one, sub_self]
    have h2 := (hunit _).1 h1
    rw [cls_div, cls_zpow, map_sub, map_zsmul, map_sub, map_zsmul, sub_eq_zero, zsmul_eq_mul]
      at h2
    rw [h2, mul_comm]
  · have hv : O.valuation ((w : K) - 1) < 1 := heq.lt_one_iff_lt_one.1 hw
    have := TamePair.u_one_add_of_valuation_lt_one (P := T) halg hv
    rwa [add_sub_cancel, hu] at this

variable {DK}

/-- `m_P ∘ ψ = r · m_Q` on all of `K^×_ℚ` once it holds on classes. -/
theorem ordQ_map_eq_mul_of_cls {P : Y} {Q : X} {r : ℚ}
    (h : ∀ x : Kˣ, DL.ordQ P (ψ (cls ⊥ (.ofMul x))) = r * DK.ord Q x)
    (v : VOf (⊥ : Subgroup Kˣ)) : DL.ordQ P (ψ v) = r * DK.ordQ Q v := by
  have : DL.ordQ P ∘ₗ ψ = r • DK.ordQ Q :=
    linearMap_ext fun x ↦ by
      rw [LinearMap.comp_apply, h, LinearMap.smul_apply, ordQ_cls, smul_eq_mul]
  have := LinearMap.congr_fun this v
  rwa [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at this

/-- `u_P ∘ ψ` vanishes on the kernel of `u_Q` once it vanishes on the classes of the principal
units at `Q`. -/
theorem unitQ_map_eq_zero_of_unitQ_eq_zero {P : Y} {Q : X}
    (h : ∀ w : Kˣ, w ∈ DK.oneUnits Q → DL.unitQ P (ψ (cls ⊥ (.ofMul w))) = 0)
    {v : VOf (⊥ : Subgroup Kˣ)} (hv : DK.unitQ Q v = 0) : DL.unitQ P (ψ v) = 0 := by
  obtain ⟨n, a, hn, rfl⟩ := exists_eq_inv_smul_cls v
  rw [map_smul, unitQ_cls, smul_eq_zero] at hv
  rcases hv with hv | hv
  · exact absurd hv (inv_ne_zero (by exact_mod_cast hn.ne'))
  obtain ⟨m, hm, hmem⟩ := (cls_eq_zero_iff _).1 hv
  have := h _ hmem
  rw [cls_pow, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at this
  rw [map_smul, map_smul, this.resolve_left (by exact_mod_cast hm.ne'), smul_zero]

end E8

/-! ### Rational form of Blueprint Proposition 9.19: the correspondence of points -/

/-- The output of the rational form of Blueprint Proposition 9.19 (Local correspondence): a
bijection `π` from the points of `L` to the points of `K` and weights `r_P ∈ ℚ ∖ 0` with
`m_P ∘ ψ = r_P · m_{π P}`, such that `u_P (ψ v) = 0` if and only if `u_{π P} v = 0`. -/
structure RatLocalCorrespondence (DK : CurveData K k X) (DL : CurveData L l Y)
    (ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)) where
  /-- The point of `K` under a point of `L`. -/
  π : Y → X
  /-- The weight `r_P`. -/
  r : Y → ℚ
  /-- `π` is a bijection from the points of `L` to the points of `K`. -/
  bijective : Bijective π
  /-- The weights are non-zero. -/
  r_ne_zero : ∀ P, r P ≠ 0
  /-- `m_P ∘ ψ = r_P · m_{π P}`. -/
  ordQ_map : ∀ (P : Y) (v : VOf (⊥ : Subgroup Kˣ)), DL.ordQ P (ψ v) = r P * DK.ordQ (π P) v
  /-- Exactness: `u_P (ψ v) = 0` if and only if `u_{π P} v = 0`. -/
  unitQ_map_eq_zero_iff : ∀ (P : Y) (v : VOf (⊥ : Subgroup Kˣ)),
    DL.unitQ P (ψ v) = 0 ↔ DK.unitQ (π P) v = 0

namespace RatLocalCorrespondence

variable {DK : CurveData K k X} {DL : CurveData L l Y}
  {ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)} (C : RatLocalCorrespondence DK DL ψ)

theorem ordQ_map_cls (P : Y) (x : Kˣ) :
    DL.ordQ P (ψ (cls ⊥ (.ofMul x))) = C.r P * DK.ord (C.π P) x := by
  rw [C.ordQ_map, ordQ_cls]

/-- `u_P ∘ ψ` and `u_{π P}` agree up to `ψ`: `u_P (ψ v) = u_P (ψ w) ↔ u_{π P} v = u_{π P} w`. -/
theorem unitQ_map_eq_iff (P : Y) (v w : VOf (⊥ : Subgroup Kˣ)) :
    DL.unitQ P (ψ v) = DL.unitQ P (ψ w) ↔ DK.unitQ (C.π P) v = DK.unitQ (C.π P) w := by
  rw [← sub_eq_zero, ← map_sub, ← map_sub, C.unitQ_map_eq_zero_iff, map_sub, sub_eq_zero]

/-- **The weight identity** (step 4 of the proof in the working notes): the product formula on
`L` applied to `ψ [x]` gives `∑_P deg P · r_P · ord_{π P} x = 0` for every `x ∈ Kˣ`. -/
theorem finsum_deg_mul_r_mul_ord (x : Kˣ) :
    ∑ᶠ P, (DL.deg P : ℚ) * (C.r P * DK.ord (C.π P) x) = 0 := by
  have := finsum_deg_mul_ordQ (D := DL) (ψ (cls ⊥ (.ofMul x)))
  simp_rw [C.ordQ_map_cls] at this
  exact this

/-- The bijection `π` as an equivalence. -/
noncomputable def equiv : Y ≃ X := Equiv.ofBijective C.π C.bijective

@[simp]
theorem equiv_apply (P : Y) : C.equiv P = C.π P := rfl

@[simp]
theorem π_equiv_symm (Q : X) : C.π (C.equiv.symm Q) = Q := C.equiv.apply_symm_apply Q

@[simp]
theorem equiv_symm_π (P : Y) : C.equiv.symm (C.π P) = P := C.equiv.symm_apply_apply P

/-- The weight identity, indexed by the points of `K`: `∑_Q deg (π⁻¹ Q) · r_{π⁻¹ Q} · ord_Q x = 0`,
where `π⁻¹ Q` is the point of `L` over `Q`. -/
theorem finsum_deg_mul_r_mul_ord' (x : Kˣ) :
    ∑ᶠ Q, (DL.deg (C.equiv.symm Q) : ℚ) * (C.r (C.equiv.symm Q) * DK.ord Q x) = 0 := by
  rw [← finsum_comp_equiv C.equiv]
  simpa using C.finsum_deg_mul_r_mul_ord x

end RatLocalCorrespondence

/-- **Rational form of Blueprint Proposition 9.19** (Local correspondence). Let
`ψ : K^×_ℚ ≃ L^×_ℚ` be a `ℚ`-linear isomorphism such that `ψ` and `ψ⁻¹` are rationally
tame-compatible and `ψ (C_K) = C_L`, in characteristic `0`, and suppose both curve data satisfy
`AllPlaces`. Then there are a bijection `π` from the points of `L` to the points of `K` and
weights `r_P ∈ ℚ ∖ 0` with `m_P ∘ ψ = r_P · m_{π P}`, and `u_P (ψ v) = 0 ↔ u_{π P} v = 0`.

Proof: the rational form of Blueprint Lemma 9.17 for `ψ` and for `ψ⁻¹` gives `π`, `π'`, `r`, `r'`;
then `ord_Q = r'_Q r_{π' Q} ord_{π π' Q}`, and proportional normalized valuations are equal, so
`π π' = id`; likewise `π' π = id`. Exactness: the principal units statements for `ψ` and `ψ⁻¹`. -/
theorem exists_ratLocalCorrespondence [CharZero K] [CharZero L] (DK : CurveData K k X)
    (DL : CurveData L l Y) (hAllK : DK.AllPlaces) (hAllL : DL.AllPlaces)
    (ψ : VOf (⊥ : Subgroup Kˣ) ≃ₗ[ℚ] VOf (⊥ : Subgroup Lˣ))
    (hψ : IsRatTameCompatible DL ψ.toLinearMap) (hψ' : IsRatTameCompatible DK ψ.symm.toLinearMap)
    (hT1 : ∀ v, ψ v ∈ constSubmodule l ↔ v ∈ constSubmodule k) :
    Nonempty (RatLocalCorrespondence DK DL ψ.toLinearMap) := by
  have hT1K : ∀ c : Kˣ, (c : K) ∈ k → ψ.toLinearMap (cls ⊥ (.ofMul c)) ∈ constSubmodule l :=
    fun c hc ↦ (hT1 _).2 (cls_mem_constSubmodule hc)
  have hT1L : ∀ c : Lˣ, (c : L) ∈ l → ψ.symm.toLinearMap (cls ⊥ (.ofMul c)) ∈ constSubmodule k :=
    fun c hc ↦ (hT1 _).1 (by
      change ψ (ψ.symm _) ∈ _
      rw [LinearEquiv.apply_symm_apply]
      exact cls_mem_constSubmodule hc)
  have hinj : ∀ c : Kˣ, ψ.toLinearMap (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1 :=
    fun c hc ↦ (cls_bot_eq_zero_iff c).1 (ψ.map_eq_zero_iff.1 hc)
  have hinj' : ∀ c : Lˣ, ψ.symm.toLinearMap (cls ⊥ (.ofMul c)) = 0 →
      ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1 :=
    fun c hc ↦ (cls_bot_eq_zero_iff c).1 (ψ.symm.map_eq_zero_iff.1 hc)
  have hP (P : Y) : ∃ x : Kˣ, DL.ordQ P (ψ.toLinearMap (cls ⊥ (.ofMul x))) ≠ 0 := by
    obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DL) P
    obtain ⟨n, x, hn, hx⟩ := exists_nsmul_eq_cls (ψ.symm (cls ⊥ (.ofMul (Units.mk0 ϖ hϖ0))))
    refine ⟨x, ?_⟩
    change DL.ordQ P (ψ _) ≠ 0
    rw [← hx, map_nsmul, LinearEquiv.apply_symm_apply, map_nsmul, ordQ_cls, Units.val_mk0, hϖ]
    simpa using hn.ne'
  have hQ (Q : X) : ∃ y : Lˣ, DK.ordQ Q (ψ.symm.toLinearMap (cls ⊥ (.ofMul y))) ≠ 0 := by
    obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DK) Q
    obtain ⟨n, y, hn, hy⟩ := exists_nsmul_eq_cls (ψ (cls ⊥ (.ofMul (Units.mk0 ϖ hϖ0))))
    refine ⟨y, ?_⟩
    change DK.ordQ Q (ψ.symm _) ≠ 0
    rw [← hy, map_nsmul, LinearEquiv.symm_apply_apply, map_nsmul, ordQ_cls, Units.val_mk0, hϖ]
    simpa using hn.ne'
  choose π r hr0 hord hunit using fun P ↦ exists_ordQ_map_eq_mul DK hAllK hψ hT1K hinj P (hP P)
  choose π' r' hr0' hord' hunit' using
    fun Q ↦ exists_ordQ_map_eq_mul DL hAllL hψ' hT1L hinj' Q (hQ Q)
  have hordv (P : Y) (v : VOf (⊥ : Subgroup Kˣ)) : DL.ordQ P (ψ v) = r P * DK.ordQ (π P) v :=
    ordQ_map_eq_mul_of_cls (hord P) v
  have hordv' (Q : X) (w : VOf (⊥ : Subgroup Lˣ)) :
      DK.ordQ Q (ψ.symm w) = r' Q * DL.ordQ (π' Q) w :=
    ordQ_map_eq_mul_of_cls (hord' Q) w
  -- `π ∘ π' = id` and `π' ∘ π = id`
  have h1 (Q : X) : Q = π (π' Q) := by
    refine (eq_of_ord_eq_mul_rat DK (t := r' Q * r (π' Q)) fun x ↦ ?_).2
    have := hordv' Q (ψ (cls ⊥ (.ofMul x)))
    rw [LinearEquiv.symm_apply_apply, ordQ_cls, hordv, ordQ_cls] at this
    rw [this, mul_assoc]
  have h2 (P : Y) : P = π' (π P) := by
    refine (eq_of_ord_eq_mul_rat DL (t := r P * r' (π P)) fun y ↦ ?_).2
    have := hordv P (ψ.symm (cls ⊥ (.ofMul y)))
    rw [LinearEquiv.apply_symm_apply, ordQ_cls, hordv', ordQ_cls] at this
    rw [this, mul_assoc]
  refine ⟨⟨π, r, ⟨fun P₁ P₂ h ↦ ?_, fun Q ↦ ⟨π' Q, (h1 Q).symm⟩⟩, hr0, hordv,
    fun P v ↦ ⟨fun h ↦ ?_, fun h ↦ unitQ_map_eq_zero_of_unitQ_eq_zero (hunit P) h⟩⟩⟩
  · rw [h2 P₁, h2 P₂, h]
  · have h' : DL.unitQ (π' (π P)) (ψ v) = 0 := by rwa [← h2 P]
    have := unitQ_map_eq_zero_of_unitQ_eq_zero (hunit' (π P)) h'
    rwa [LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at this

end Kronecker

end MilnorAlgDep
