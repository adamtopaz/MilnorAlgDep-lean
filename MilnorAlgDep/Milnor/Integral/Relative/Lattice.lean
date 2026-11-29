module

public import MilnorAlgDep.Milnor.Integral.Relative.Comparison
public import MilnorAlgDep.Milnor.Integral.Sharp
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# The lattice lemma and uniqueness for relative integral Milnor rings

The lattice argument used in Blueprint Theorems 11.11 and 11.18. See `notes/integral.md`,
section "Relative integral Milnor rings". This is
the general form of the argument of `MilnorAlgDep.Milnor.Integral.Sharp` (Theorem Z2), for the
rings `MilnorKRel H` (`MilnorAlgDep.Milnor.Integral.Relative.Defs`).

For a subgroup `H ≤ Lˣ` let `A ⊆ VOf H = (Lˣ ⧸ H) ⊗ ℚ` be the image of `Lˣ`, a lattice isomorphic
to `Lˣ ⧸ H` modulo torsion.

## Main statements

* `AddSubgroup.eq_one_or_eq_neg_one_of_smul_mem`: if `r ≠ 0`, `r A ⊆ A`, `r⁻¹ A ⊆ A` and `A` is
  not `ℓ`-divisible for any prime `ℓ`, then `r = ±1`.
* `MilnorKRel.eq_of_ratHom_eq` (lattice lemma, part (a)): if `Lˣ ⧸ H` is torsion-free, a graded
  homomorphism `MilnorKRel H₀ → MilnorKRel H` is determined by its rationalization.
* `MilnorKRel.eq_one_or_eq_neg_one_of_ofQuot_eq_smul` (lattice lemma, part (b)): if
  `[ψ x] = r • [τ x]` in `VOf H` for all `x ∈ Kˣ`, with a surjective map
  `ψ : Kˣ ⧸ H₀ → Lˣ ⧸ H` and a surjective field homomorphism `τ : K → L`, and `A` is not
  `ℓ`-divisible for any prime `ℓ`, then `r = ±1`.
* `MilnorKRel.exists_forall_cls_ne_nsmul_of_surjective`: the non-divisibility hypothesis holds as
  soon as some surjective homomorphism `Lˣ → ℤ` (for instance a discrete valuation) kills `H`.
* `RingHom.eq_of_forall_div_mem`: field embeddings that agree up to factors in a subfield `F`
  are equal if the image of the second embedding is not contained in `F`.
* `RingHom.false_of_forall_mul_mem`: field embeddings cannot be pointwise inverse up to factors
  in `F` if the image of the second embedding contains an element transcendental over `F`.
* When `H ≤ Fˣ`, these give `MilnorKRel.eq_of_mapEquiv_eq` (equality of field isomorphisms
  inducing the same map) and `MilnorKRel.mapEquiv_ne_trans_negDeg` (exclusion of opposite signs)
  under the corresponding hypotheses. If both field isomorphisms have a transcendental image
  over `F`, `MilnorKRel.eq_of_eq_mapEquiv_or` gives uniqueness when signs may differ.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf

variable {K L : Type*} [Field K] [Field L]

/-! ### Lattices in `ℚ`-vector spaces -/

section Divisibility

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- If a subgroup `A` of a `ℚ`-vector space is not `ℓ`-divisible for any prime `ℓ` and is
divisible by `d ≥ 1`, then `d = 1`. -/
theorem AddSubgroup.eq_one_of_inv_smul_mem {A : AddSubgroup W}
    (hND : ∀ ℓ : ℕ, ℓ.Prime → ∃ a ∈ A, ∀ b ∈ A, a ≠ (ℓ : ℚ) • b) {d : ℕ} (hd0 : d ≠ 0)
    (hd : ∀ a ∈ A, (d : ℚ)⁻¹ • a ∈ A) : d = 1 := by
  by_contra hd1
  obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd hd1
  obtain ⟨a, ha, hne⟩ := hND ℓ hℓ
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  exact hne _ (AddSubgroup.inv_smul_mem_of_dvd hd hd0 hℓd ha) (smul_inv_smul₀ hℓ0 a).symm

/-- **The lattice lemma, abstract form.** If a subgroup `A` of a `ℚ`-vector space satisfies
`r • A ⊆ A` and `r⁻¹ • A ⊆ A` for some `r ≠ 0`, and `A` is not `ℓ`-divisible for any prime `ℓ`,
then `r = ±1`. -/
theorem AddSubgroup.eq_one_or_eq_neg_one_of_smul_mem {A : AddSubgroup W}
    (hND : ∀ ℓ : ℕ, ℓ.Prime → ∃ a ∈ A, ∀ b ∈ A, a ≠ (ℓ : ℚ) • b) {r : ℚ} (hr0 : r ≠ 0)
    (hr : ∀ a ∈ A, r • a ∈ A) (hr' : ∀ a ∈ A, r⁻¹ • a ∈ A) : r = 1 ∨ r = -1 := by
  have hden : r.den = 1 :=
    AddSubgroup.eq_one_of_inv_smul_mem hND r.den_nz fun _ ha ↦ AddSubgroup.inv_den_smul_mem hr ha
  have hnum : r.num.natAbs = 1 := by
    refine AddSubgroup.eq_one_of_inv_smul_mem hND (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr0))
      fun _ ha ↦ ?_
    have := AddSubgroup.inv_den_smul_mem hr' ha
    rwa [Rat.den_inv_of_ne_zero hr0] at this
  rw [← (Rat.den_eq_one_iff r).1 hden]
  rcases Int.natAbs_eq_iff.1 hnum with h | h
  · left; rw [h]; rfl
  · right; rw [h]; rfl

end Divisibility

namespace MilnorKRel

variable {H₀ : Subgroup Kˣ} {H : Subgroup Lˣ}

/-! ### The lattice lemma -/

/-- **The lattice lemma, part (a).** If `Lˣ ⧸ H` is torsion-free, a graded homomorphism
`MilnorKRel H₀ → MilnorKRel H` is determined by its rationalization
`MilnorKQ H₀ → MilnorKQ H`: the degree one parts agree after `⊗ ℚ`, and `Lˣ ⧸ H` embeds into
`(Lˣ ⧸ H) ⊗ ℚ`. -/
theorem eq_of_ratHom_eq (htf : ∀ (y : Lˣ) (n : ℕ), 0 < n → y ^ n ∈ H → y ∈ H)
    {φ φ' : MilnorKRel H₀ →+* MilnorKRel H} (hφ : IsGraded φ) (hφ' : IsGraded φ')
    (h : ratHom φ = ratHom φ') : φ = φ' := by
  refine hφ.ext hφ' (AddMonoidHom.ext fun q ↦ VOf.ofQuot_injective htf ?_)
  have h1 := congrArg MilnorKQ.degOne h
  rw [degOne_ratHom hφ, degOne_ratHom hφ'] at h1
  have h2 := LinearMap.congr_fun h1 (VOf.ofQuot H₀ q)
  rwa [VOf.mapQuot_ofQuot, VOf.mapQuot_ofQuot] at h2

/-- **The lattice lemma, part (a), for isomorphisms.** If `Lˣ ⧸ H` is torsion-free, a graded
ring isomorphism `MilnorKRel H₀ ≃+* MilnorKRel H` is determined by its rationalization. -/
theorem eq_of_ratAlgEquiv_eq (htf : ∀ (y : Lˣ) (n : ℕ), 0 < n → y ^ n ∈ H → y ∈ H)
    {φ φ' : MilnorKRel H₀ ≃+* MilnorKRel H} (hφ : IsGraded (φ : MilnorKRel H₀ →+* MilnorKRel H))
    (hφ' : IsGraded (φ' : MilnorKRel H₀ →+* MilnorKRel H))
    (h : ratAlgEquiv φ = ratAlgEquiv φ') : φ = φ' := by
  have h' : (φ : MilnorKRel H₀ →+* MilnorKRel H) = φ' :=
    eq_of_ratHom_eq htf hφ hφ' (congrArg AlgEquiv.toAlgHom h)
  exact RingEquiv.ext (RingHom.congr_fun h')

/-- **The lattice lemma, part (b).** Let `ψ : Kˣ ⧸ H₀ → Lˣ ⧸ H` be surjective (for instance the
degree one part of a graded isomorphism `MilnorKRel H₀ ≃+* MilnorKRel H`; no homomorphism property
is needed), `τ : K →+* L` surjective, and `r ∈ ℚ` with `[ψ x] = r • [τ x]` in `VOf H` for all
`x ∈ Kˣ`. If the image `A` of `Lˣ` in `VOf H` is not `ℓ`-divisible for any prime `ℓ`, then
`r = ±1`. -/
theorem eq_one_or_eq_neg_one_of_ofQuot_eq_smul {ψ : Kˣ ⧸ H₀ → Lˣ ⧸ H}
    (hψ : Function.Surjective ψ) {τ : K →+* L} (hτ : Function.Surjective τ) {r : ℚ}
    (h : ∀ x : Kˣ, VOf.ofQuot H (.ofMul (ψ x)) = r • cls H (.ofMul (Units.map (τ : K →* L) x)))
    (hND : ∀ ℓ : ℕ, ℓ.Prime → ∃ y : Lˣ, ∀ z : Lˣ, cls H (.ofMul y) ≠ ℓ • cls H (.ofMul z)) :
    r = 1 ∨ r = -1 := by
  set A := (cls H).range
  have hofQuot : ∀ q, VOf.ofQuot H (.ofMul q) ∈ A := fun q ↦ by
    induction q using QuotientGroup.induction_on with
    | H y => exact ⟨.ofMul y, rfl⟩
  -- every unit of `L` is `τ x`
  have hτu : ∀ y : Lˣ, ∃ x : Kˣ, Units.map (τ : K →* L) x = y := fun y ↦ by
    obtain ⟨x, hx⟩ := hτ y
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact y.ne_zero hx.symm
    exact ⟨Units.mk0 x hx0, Units.ext hx⟩
  -- every class `[y]` is `[ψ x]` for some `x ∈ Kˣ`
  have hψu : ∀ y : Lˣ, ∃ x : Kˣ, cls H (.ofMul y) = VOf.ofQuot H (.ofMul (ψ x)) := fun y ↦ by
    obtain ⟨q, hq⟩ := hψ y
    induction q using QuotientGroup.induction_on with
    | H x => exact ⟨x, by rw [hq, VOf.ofQuot_mk]⟩
  have hND' : ∀ ℓ : ℕ, ℓ.Prime → ∃ a ∈ A, ∀ b ∈ A, a ≠ (ℓ : ℚ) • b := by
    intro ℓ hℓ
    obtain ⟨y, hy⟩ := hND ℓ hℓ
    refine ⟨_, ⟨.ofMul y, rfl⟩, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Nat.cast_smul_eq_nsmul]
    exact hy z.toMul
  have hr0 : r ≠ 0 := by
    rintro rfl
    obtain ⟨y, hy⟩ := hND 2 Nat.prime_two
    obtain ⟨x, hx⟩ := hψu y
    exact hy 1 (by rw [hx, h, zero_smul, ofMul_one, map_zero, smul_zero])
  refine AddSubgroup.eq_one_or_eq_neg_one_of_smul_mem hND' hr0 ?_ ?_
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hτu y.toMul
    rw [show y = .ofMul (Units.map (τ : K →* L) x) by rw [hx]; rfl, ← h]
    exact hofQuot _
  · rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hψu y.toMul
    rw [show y = .ofMul y.toMul from rfl, hx, h, inv_smul_smul₀ hr0]
    exact ⟨_, rfl⟩

/-- **Non-divisibility from a valuation.** If some surjective homomorphism `v : Lˣ → ℤ` (for
instance a discrete valuation) vanishes on `H`, then the image of `Lˣ` in `VOf H` is not
`ℓ`-divisible for any `ℓ ≥ 2`: if `v y = 1`, then `[y] = ℓ [z]` would give
`n (v y - ℓ v z) = 0` for some `n ≥ 1`. -/
theorem exists_forall_cls_ne_nsmul_of_surjective (v : Additive Lˣ →+ ℤ)
    (hv : Function.Surjective v) (hvH : ∀ c ∈ H, v (.ofMul c) = 0) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ y : Lˣ, ∀ z : Lˣ, cls H (.ofMul y) ≠ ℓ • cls H (.ofMul z) := by
  obtain ⟨y, hy⟩ := hv 1
  refine ⟨y.toMul, fun z hz ↦ ?_⟩
  rw [← sub_eq_zero, ← cls_pow, ← cls_div, cls_eq_zero_iff] at hz
  obtain ⟨n, hn, hmem⟩ := hz
  have h0 := hvH _ hmem
  rw [ofMul_pow, map_nsmul, ofMul_div, map_sub, ofMul_pow, map_nsmul, ofMul_toMul, hy,
    smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · exact hn.ne' h0
  · have h1 : (ℓ : ℤ) * v (.ofMul z) = 1 := by
      rw [nsmul_eq_mul] at h0
      linarith
    have := Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg ℓ) h1
    omega

/-! ### Uniqueness -/

end MilnorKRel

/-- Two field embeddings `τ, τ' : K → L` which agree up to a factor in a subfield `F ⊆ L`
(`τ x / τ' x ∈ F` for `x ≠ 0`) are equal, provided some `τ' t` is not in `F`: from
`τ x = c τ' x` and `τ (x + 1) = d τ' (x + 1)` with `c, d ∈ F` and `τ' x ∉ F` one gets
`c = d = 1`. -/
theorem RingHom.eq_of_forall_div_mem {τ τ' : K →+* L} {F : Subfield L} (ht : ∃ t : K, τ' t ∉ F)
    (h : ∀ x : K, x ≠ 0 → τ x / τ' x ∈ F) : τ = τ' := by
  -- the elements with `τ' x ∉ F`
  have key : ∀ x : K, τ' x ∉ F → τ x = τ' x := by
    intro x hx
    have hx0 : x ≠ 0 := fun h0 ↦ hx (by rw [h0, map_zero]; exact F.zero_mem)
    have hx1 : x + 1 ≠ 0 := fun h0 ↦ hx (by
      rw [show x = -1 by linear_combination h0, map_neg, map_one]
      exact F.neg_mem F.one_mem)
    have hu0 : τ' x ≠ 0 := (map_ne_zero _).2 hx0
    have hu1 : τ' x + 1 ≠ 0 := by rw [← map_one τ', ← map_add]; exact (map_ne_zero _).2 hx1
    set c := τ x / τ' x with hc
    set d := τ (x + 1) / τ' (x + 1) with hd
    have hcF : c ∈ F := h x hx0
    have hdF : d ∈ F := h (x + 1) hx1
    have hτx : τ x = c * τ' x := by rw [hc, div_mul_cancel₀ _ hu0]
    have hτx1 : τ x + 1 = d * (τ' x + 1) := by
      have h1 : τ (x + 1) = d * τ' (x + 1) := by
        rw [hd, div_mul_cancel₀ _ ((map_ne_zero _).2 hx1)]
      rwa [map_add, map_add, map_one, map_one] at h1
    have hcd : c = d := by
      by_contra hne
      have hsub : c - d ≠ 0 := sub_ne_zero.2 hne
      have hu : τ' x = (d - 1) / (c - d) := by
        rw [eq_div_iff hsub]
        linear_combination hτx1 - hτx
      exact hx (hu ▸ F.div_mem (F.sub_mem hdF F.one_mem) (F.sub_mem hcF hdF))
    have hd1 : d = 1 := by
      have : (c - d) * τ' x = d - 1 := by linear_combination hτx1 - hτx
      rw [hcd, sub_self, zero_mul] at this
      linear_combination -this
    rw [hτx, hcd, hd1, one_mul]
  obtain ⟨t, ht⟩ := ht
  ext x
  by_cases hx : τ' x ∈ F
  · have hxt : τ' (x + t) ∉ F := fun h' ↦ ht (by
      have := F.sub_mem h' hx
      rwa [map_add, add_sub_cancel_left] at this)
    have h1 := key (x + t) hxt
    rw [map_add, map_add, key t ht] at h1
    exact add_right_cancel h1
  · exact key x hx

/-- A field embedding `τ : K → L` is never inverse to another one `τ'` up to a factor in a
subfield `F ⊆ L` (`τ x · τ' x ∈ F` for `x ≠ 0`) if some `τ' t` is transcendental over `F`:
otherwise `u = τ' t` would satisfy `u² + (1 + c - d) u + c = 0` with `c, d ∈ F`. -/
theorem RingHom.false_of_forall_mul_mem {τ τ' : K →+* L} {F : Subfield L}
    (ht : ∃ t : K, Transcendental F (τ' t)) (h : ∀ x : K, x ≠ 0 → τ x * τ' x ∈ F) : False := by
  obtain ⟨t, ht⟩ := ht
  set u := τ' t
  have hnF : ∀ a ∈ F, u ≠ a := fun a ha hua ↦
    ht (hua ▸ isAlgebraic_algebraMap (⟨a, ha⟩ : F))
  have ht0 : t ≠ 0 := fun h0 ↦ hnF 0 F.zero_mem (by change τ' t = 0; rw [h0, map_zero])
  have ht1 : t + 1 ≠ 0 := fun h0 ↦ hnF (-1) (F.neg_mem F.one_mem)
    (by change τ' t = -1; rw [show t = -1 by linear_combination h0, map_neg, map_one])
  have hu0 : u ≠ 0 := (map_ne_zero _).2 ht0
  have hu1 : u + 1 ≠ 0 := by rw [← map_one τ', ← map_add]; exact (map_ne_zero _).2 ht1
  set c := τ t * u
  set d := τ (t + 1) * τ' (t + 1)
  have hcF : c ∈ F := h t ht0
  have hdF : d ∈ F := h (t + 1) ht1
  have hd : d = (τ t + 1) * (u + 1) := by
    simp only [d, u, map_add, map_one]
  -- `u ^ 2 + (1 + c - d) * u + c = 0`
  have hrel : u ^ 2 + (1 + c - d) * u + c = 0 := by
    have hc : τ t = c / u := by rw [eq_div_iff hu0]
    rw [hd, hc]
    field_simp
    ring
  apply ht
  refine ⟨Polynomial.C 1 * Polynomial.X ^ 2 + Polynomial.C (⟨1 + c - d, F.sub_mem
    (F.add_mem F.one_mem hcF) hdF⟩ : F) * Polynomial.X + Polynomial.C (⟨c, hcF⟩ : F), ?_, ?_⟩
  · intro h0
    have := Polynomial.natDegree_quadratic (R := F) (a := 1) (b := ⟨1 + c - d, F.sub_mem
      (F.add_mem F.one_mem hcF) hdF⟩) (c := ⟨c, hcF⟩) one_ne_zero
    rw [h0, Polynomial.natDegree_zero] at this
    exact absurd this (by norm_num)
  · simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_pow, map_one,
      one_mul]
    exact hrel

namespace MilnorKRel

variable {H₀ : Subgroup Kˣ} {H : Subgroup Lˣ}

/-- If `H` consists of elements of a subfield `F ⊆ L`, then `τ_* = τ'_*` on `MilnorKRel H₀`
implies `τ = τ'`, provided some `τ' t` is not in `F`. -/
theorem eq_of_mapEquiv_eq {F : Subfield L} (hHF : ∀ c ∈ H, (c : L) ∈ F) {τ τ' : K ≃+* L}
    {h : H.comap (Units.map ((τ : K →+* L) : K →* L)) = H₀}
    {h' : H.comap (Units.map ((τ' : K →+* L) : K →* L)) = H₀} (ht : ∃ t : K, τ' t ∉ F)
    (heq : mapEquiv τ h = mapEquiv τ' h') : τ = τ' := by
  have key : (τ : K →+* L) = τ' := by
    refine RingHom.eq_of_forall_div_mem ht fun x hx ↦ ?_
    have h1 := RingEquiv.congr_fun heq (ι H₀ (.ofMul ((Units.mk0 x hx : Kˣ) : Kˣ ⧸ H₀)))
    rw [mapEquiv_ι, mapEquiv_ι, ι_inj, Additive.ofMul.injective.eq_iff, QuotientGroup.eq] at h1
    have h2 := F.inv_mem (hHF _ h1)
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.coe_coe, Units.val_mk0, mul_inv, inv_inv] at h2
    rw [div_eq_mul_inv]
    exact h2
  exact RingEquiv.ext (RingHom.congr_fun key)

/-- If `H` consists of elements of a subfield `F ⊆ L`, then `τ_*` is never `(-1)^deg ∘ τ'_*` on
`MilnorKRel H₀`, provided some `τ' t` is transcendental over `F`. -/
theorem mapEquiv_ne_trans_negDeg {F : Subfield L} (hHF : ∀ c ∈ H, (c : L) ∈ F) {τ τ' : K ≃+* L}
    (h : H.comap (Units.map ((τ : K →+* L) : K →* L)) = H₀)
    (h' : H.comap (Units.map ((τ' : K →+* L) : K →* L)) = H₀)
    (ht : ∃ t : K, Transcendental F (τ' t)) :
    mapEquiv τ h ≠ (mapEquiv τ' h').trans (negDeg H) := by
  intro heq
  refine RingHom.false_of_forall_mul_mem (τ := (τ : K →+* L)) (τ' := (τ' : K →+* L)) ht
    fun x hx ↦ ?_
  have h1 := RingEquiv.congr_fun heq (ι H₀ (.ofMul ((Units.mk0 x hx : Kˣ) : Kˣ ⧸ H₀)))
  rw [mapEquiv_ι, trans_negDeg_mapEquiv_ι, ι_inj, Additive.ofMul.injective.eq_iff,
    QuotientGroup.eq] at h1
  have h2 := F.inv_mem (hHF _ h1)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.coe_map, MonoidHom.coe_ofClass,
    RingHom.coe_coe, Units.val_mk0, mul_inv, inv_inv] at h2
  exact h2

/-- `(-1)^deg ∘ τ_* = (-1)^deg ∘ τ'_*` implies `τ_* = τ'_*`. -/
theorem mapEquiv_eq_of_trans_negDeg_eq {τ τ' : K ≃+* L}
    {h : H.comap (Units.map ((τ : K →+* L) : K →* L)) = H₀}
    {h' : H.comap (Units.map ((τ' : K →+* L) : K →* L)) = H₀}
    (heq : (mapEquiv τ h).trans (negDeg H) = (mapEquiv τ' h').trans (negDeg H)) :
    mapEquiv τ h = mapEquiv τ' h' := by
  ext x
  have h1 := RingEquiv.congr_fun heq x
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply] at h1
  exact (negDeg H).injective h1

/-- **Uniqueness of the field isomorphism and the sign.** If `H` consists of elements of a
subfield `F ⊆ L` and `τ t`, `τ' t'` are transcendental over `F` for some `t, t'`, then a ring
isomorphism `φ : MilnorKRel H₀ ≃+* MilnorKRel H` is of the form `τ_*` or `(-1)^deg ∘ τ_*` for at
most one `τ`, and the two cases exclude each other (`mapEquiv_ne_trans_negDeg`). -/
theorem eq_of_eq_mapEquiv_or {F : Subfield L} (hHF : ∀ c ∈ H, (c : L) ∈ F)
    {φ : MilnorKRel H₀ ≃+* MilnorKRel H} {τ τ' : K ≃+* L}
    {h : H.comap (Units.map ((τ : K →+* L) : K →* L)) = H₀}
    {h' : H.comap (Units.map ((τ' : K →+* L) : K →* L)) = H₀}
    (ht : ∃ t : K, Transcendental F (τ t)) (ht' : ∃ t : K, Transcendental F (τ' t))
    (hφ : φ = mapEquiv τ h ∨ φ = (mapEquiv τ h).trans (negDeg H))
    (hφ' : φ = mapEquiv τ' h' ∨ φ = (mapEquiv τ' h').trans (negDeg H)) : τ = τ' := by
  have hnF : ∃ t : K, τ' t ∉ F := by
    obtain ⟨t, ht'⟩ := ht'
    exact ⟨t, fun hmem ↦ ht' (isAlgebraic_algebraMap (⟨_, hmem⟩ : F))⟩
  rcases hφ with rfl | rfl <;> rcases hφ' with h₂ | h₂
  · exact eq_of_mapEquiv_eq hHF hnF h₂
  · exact absurd h₂ (mapEquiv_ne_trans_negDeg hHF h h' ht')
  · exact absurd h₂.symm (mapEquiv_ne_trans_negDeg hHF h' h ht)
  · exact eq_of_mapEquiv_eq hHF hnF (mapEquiv_eq_of_trans_negDeg_eq h₂)

end MilnorKRel

end MilnorAlgDep
