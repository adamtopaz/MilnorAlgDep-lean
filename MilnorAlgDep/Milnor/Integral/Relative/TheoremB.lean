module

public import MilnorAlgDep.Milnor.Integral.Relative.Lattice
public import MilnorAlgDep.Milnor.TheoremB

/-!
# Theorem B for integral Milnor rings relative to the constants

Integral form of Blueprint Theorem B (Section 1.2, proved in Section 7.2) relative to the
constants (Blueprint Theorem 11.11 (a)). See `notes/integral.md`, section "Relative integral Milnor
rings".

Let `K`, `L` be fields of characteristic `0` with relatively algebraically closed subfields
`k ⊆ K`, `l ⊆ L`, such that `L` contains two elements algebraically independent over `l` and the
group `Lˣ ⧸ lˣ` is not `ℓ`-divisible for any prime `ℓ`. Then every graded ring isomorphism
`φ : K^M_*(K/kˣ) ≃ K^M_*(L/lˣ)` of integral Milnor rings relative to the constants
(`MilnorKRel (constUnits k K)`) is `τ₀_*` or `(-1)^deg ∘ τ₀_*` for a field isomorphism
`τ₀ : K ≃ L` with `τ₀(k) = l` (`MilnorKRel.integralTheoremB`); `τ₀` and the sign are unique
(`MilnorKRel.integralTheoremB_unique`, `MilnorKRel.mapEquiv_constUnits_ne_trans_negDeg`). Unlike
the absolute integral Theorem D (`MilnorK.integralTheoremD_sharp`), there is no twist by roots of
unity: they lie in `l`.

## Proof

1. The rationalization `Φ = ratAlgEquiv φ : 𝒦_*(K|k) ≃ 𝒦_*(L|l)` is a graded isomorphism of
   `ℚ`-algebras (`MilnorKRel.isGraded_ratAlgEquiv`), so `Φ₁` and `(Φ⁻¹)₁` are bijective.
2. (A3) for `Φ`: since `Φ₁` is onto, preimages of `[y₀], [y₁]` (with `y₀, y₁` independent over
   `l`) are rational multiples of classes `[x₀], [x₁]` with `Φ₁ [xᵢ] = Nᵢ [yᵢ]`, as in the proof
   of Theorem D (`TheoremD.exists_eq_of_degOne_bijective`). (A4) is empty in characteristic `0`.
3. `theoremB` gives `τ : K → L` with `τ⁻¹(l) = k` and `Φ = r^deg ∘ τ_*`. Then
   `τ x₀, τ x₁` are independent over `l`, so `x₀, x₁` are independent over `k`: this is (A3) for
   `Φ⁻¹`, and `theoremB` gives `σ : L → K` with `Φ⁻¹ = s^deg ∘ σ_*`.
4. `(s r)^deg ∘ (σ τ)_* = id`, so `σ τ = id` by `theoremB_unique`, and likewise `τ σ = id`:
   `τ` is an isomorphism `τ₀`.
5. The lattice lemma (`MilnorKRel.eq_one_or_eq_neg_one_of_ofQuot_eq_smul`) gives `r = ±1`; as
   `Lˣ ⧸ lˣ` is torsion-free, `φ₁ [x] = [τ₀ x]^{±1}`, i.e. `φ = τ₀_*` or `φ = (-1)^deg ∘ τ₀_*`.

The hypotheses are those of the route through Theorem B: the two independent elements are needed
for (A3), and only in `L` (they are transported to `K` in step 3). The characteristic `0`
assumption makes `L` perfect for this application of Theorem B.
`MilnorKRel.integralTheoremB_of_perfect` treats perfect constants in every characteristic. It
assumes two independent elements over the respective constant field on both sides and
nondivisibility of `Lˣ ⧸ lˣ` at every prime different from the characteristic of `L`. The
positive-characteristic case with imperfect constants remains open.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf MilnorKQ

variable {K L : Type*} [Field K] [Field L]

/-- A ring homomorphism `τ` with `τ⁻¹(l) = k` satisfies `τ⁻¹(lˣ) = kˣ` on units. -/
theorem comap_constUnits_eq {k : Subfield K} {l : Subfield L} {τ : K →+* L}
    (hτ : ∀ x : K, τ x ∈ l ↔ x ∈ k) :
    (constUnits l L).comap (Units.map (τ : K →* L)) = constUnits k K := by
  ext x
  rw [Subgroup.mem_comap, mem_constUnits_subfield, mem_constUnits_subfield]
  exact hτ x

namespace MilnorKQ

section Aux

variable {H₁ : Subgroup Kˣ} {H₂ : Subgroup Lˣ}

-- TODO(move): belongs to `Milnor/DegOne.lean`, next to `MilnorKQ.degOne_bijective`.
/-- The degree one part of the inverse of a graded algebra isomorphism of rational Milnor rings
is the inverse of its degree one part. -/
theorem degOne_symm_degOne (Φ : MilnorKQ H₁ ≃ₐ[ℚ] MilnorKQ H₂) (hΦ : IsGraded Φ.toAlgHom)
    (v : VOf H₁) : degOne Φ.symm.toAlgHom (degOne Φ.toAlgHom v) = v := by
  rw [← LinearMap.comp_apply, ← degOne_comp _ hΦ]
  have h : Φ.symm.toAlgHom.comp Φ.toAlgHom = AlgHom.id ℚ _ :=
    AlgHom.ext fun x ↦ Φ.symm_apply_apply x
  rw [h, degOne_id, LinearMap.id_apply]

-- TODO(move): belongs to `Milnor/TheoremD.lean`, as the generalization of
-- `TheoremD.smul_cls_comp_eq` to arbitrary subgroups.
/-- If `Φ = r^deg ∘ τ_*` and `Φ⁻¹ = s^deg ∘ σ_*`, then `(s r) [σ τ x] = [x]`. -/
theorem smul_cls_comp_eq_of_symm (Φ : MilnorKQ H₁ ≃ₐ[ℚ] MilnorKQ H₂) {τ : K →+* L}
    {σ : L →+* K} {hτ : H₁ ≤ H₂.comap (Units.map (τ : K →* L))}
    {hσ : H₂ ≤ H₁.comap (Units.map (σ : L →* K))} {r s : ℚ}
    (hΦ : Φ.toAlgHom = (degScale H₂ r).comp (map τ hτ))
    (hΦs : Φ.symm.toAlgHom = (degScale H₁ s).comp (map σ hσ)) (a : Kˣ) :
    (s * r) • cls H₁ (.ofMul (Units.map ((σ.comp τ : K →+* K) : K →* K) a)) =
      cls H₁ (.ofMul a) := by
  have h := Φ.symm_apply_apply (ι H₁ (cls H₁ (.ofMul a)))
  change Φ.symm.toAlgHom (Φ.toAlgHom _) = _ at h
  rw [hΦ, hΦs] at h
  simp only [AlgHom.comp_apply, map_ι, degScale_ι, map_smul, mapRingHom_cls, smul_smul] at h
  rw [← map_smul, ι_inj, mul_comm] at h
  exact h

end Aux

end MilnorKQ

namespace MilnorKRel

variable {k : Subfield K} {l : Subfield L}

/-- **The non-divisibility hypothesis of `MilnorKRel.integralTheoremB` from a valuation.** If some
surjective homomorphism `v : Lˣ → ℤ` (for instance a discrete valuation) vanishes on the
constants `lˣ`, then for every prime `ℓ` some `y ∈ Lˣ` is not of the form `c z ^ ℓ` with `c ∈ l`
(a special case of `MilnorKRel.exists_forall_cls_ne_nsmul_of_surjective`). -/
theorem forall_exists_div_pow_not_mem_of_surjective (v : Additive Lˣ →+ ℤ)
    (hv : Function.Surjective v) (hvl : ∀ c : Lˣ, (c : L) ∈ l → v (.ofMul c) = 0) :
    ∀ ℓ : ℕ, ℓ.Prime → ∃ y : Lˣ, ∀ z : Lˣ, ((y / z ^ ℓ : Lˣ) : L) ∉ l := fun ℓ hℓ ↦
  (exists_forall_cls_ne_nsmul_of_surjective (H := constUnits l L) v hv
    (fun c hc ↦ hvl c (mem_constUnits_subfield.1 hc)) hℓ.two_le).imp fun _ hy z hz ↦ hy z (by
      rw [← sub_eq_zero, ← cls_pow, ← cls_div]
      exact cls_eq_zero_of_mem (mem_constUnits_subfield.2 hz))

/-- **Integral form of Blueprint Theorem B relative to the constants** (Blueprint Theorem 11.11 (a);
`notes/integral.md`, section "Relative integral Milnor rings"). Let `K`, `L` be fields of
characteristic `0`, `k ⊆ K` and `l ⊆ L` relatively algebraically closed subfields, such that `L`
contains two elements algebraically independent over `l` and the group `Lˣ ⧸ lˣ` is not
`ℓ`-divisible for any prime `ℓ` (for every prime `ℓ` some `y ∈ Lˣ` is not of the form `c z ^ ℓ`
with `c ∈ l`; this holds for instance if `L` has a discrete valuation trivial on `l`, or more
generally a surjective homomorphism `Lˣ → ℤ` killing `lˣ`:
`MilnorKRel.forall_exists_div_pow_not_mem_of_surjective`). Then every graded ring isomorphism
`φ : K^M_*(K/kˣ) ≃ K^M_*(L/lˣ)` of the integral Milnor rings relative to the constants is
`τ₀_*` or `(-1)^deg ∘ τ₀_*` (multiplication by `(-1)^n` in degree `n`) for a field isomorphism
`τ₀ : K ≃ L` with `τ₀⁻¹(l) = k`. -/
theorem integralTheoremB [CharZero K] [CharZero L]
    (hk : ∀ x : K, IsAlgebraic k x → x ∈ k) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (hL : ∃ y : Fin 2 → L, AlgebraicIndependent l y)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → ∃ y : Lˣ, ∀ z : Lˣ, ((y / z ^ ℓ : Lˣ) : L) ∉ l)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded (φ : MilnorKRel (constUnits k K) →+* MilnorKRel (constUnits l L))) :
    ∃ (τ₀ : K ≃+* L) (hτ₀ : ∀ x : K, τ₀ x ∈ l ↔ x ∈ k),
      φ = mapEquiv τ₀ (comap_constUnits_eq hτ₀) ∨
        φ = (mapEquiv τ₀ (comap_constUnits_eq hτ₀)).trans (negDeg (constUnits l L)) := by
  have : IsRelAlgClosed k K := IsRelAlgClosed.of_subfield hk
  have : IsRelAlgClosed l L := IsRelAlgClosed.of_subfield hl
  have A4 : ringChar L ≠ 0 → ringChar K ≠ 0 := fun h ↦ absurd ringChar.eq_zero h
  have A4' : ringChar K ≠ 0 → ringChar L ≠ 0 := fun h ↦ absurd ringChar.eq_zero h
  -- Step 1: the rationalization `Φ`
  set Φ := ratAlgEquiv φ with hΦdef
  have hΦ : MilnorKQ.IsGraded Φ.toAlgHom := isGraded_ratAlgEquiv hφ
  have hΦs : MilnorKQ.IsGraded Φ.symm.toAlgHom := hΦ.symm
  have hΦ₁ := MilnorKQ.degOne_bijective Φ hΦ
  have hΦs₁ := MilnorKQ.degOne_bijective Φ.symm hΦs
  -- Step 2: (A3) for `Φ`
  obtain ⟨y, hy⟩ := hL
  let yu i := Units.mk0 (y i) (hy.ne_zero i)
  choose w hw using fun i ↦ hΦ₁.2 (cls (constUnits l L) (.ofMul (yu i)))
  choose N x hN hx using fun i ↦ exists_nsmul_eq_cls (w i)
  have hΦx (i : Fin 2) : MilnorKQ.degOne Φ.toAlgHom (cls (constUnits k K) (.ofMul (x i))) =
      (N i : ℚ) • cls (constUnits l L) (.ofMul (yu i)) := by
    rw [← hx i, map_nsmul, hw i, Nat.cast_smul_eq_nsmul]
  have hNq (i : Fin 2) : (N i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hN i).ne'
  have A3x : VAlgIndep l fun i ↦ MilnorKQ.degOne Φ.toAlgHom 〚x i〛 := by
    have hfun : (fun i ↦ MilnorKQ.degOne Φ.toAlgHom 〚x i〛) =
        fun i ↦ (N i : ℚ) • cls (constUnits l L) (.ofMul (yu i)) := funext hΦx
    rw [hfun, VAlgIndep.smul_iff hNq, VAlgIndep.cls_iff]
    exact hy
  -- Step 3: Theorem B for `Φ`
  obtain ⟨τ, hτ, r, hr, hΦτ⟩ := theoremB k l hk hl Φ.toAlgHom hΦ hΦ₁.1 ⟨x, A3x⟩ A4
  have hrel (a : Kˣ) : MilnorKQ.degOne Φ.toAlgHom (cls (constUnits k K) (.ofMul a)) =
      r • cls (constUnits l L) (.ofMul (Units.map (τ : K →* L) a)) := by
    rw [hΦτ, degOne_degScale_comp_map, LinearMap.smul_apply, mapRingHom_cls]
  -- `x₀, x₁` are algebraically independent over `k`
  have hτx : AlgebraicIndependent l (τ ∘ fun i ↦ (x i : K)) := by
    have h1 := A3x
    rw [funext fun i ↦ hrel (x i), VAlgIndep.smul_iff fun _ ↦ hr, VAlgIndep.cls_iff] at h1
    exact h1
  let τk : k →+* l := (τ.comp k.subtype).codRestrict l fun c ↦ (hτ c).2 c.property
  have hxk : AlgebraicIndependent k fun i ↦ (x i : K) :=
    hτx.of_ringHom_of_comp_eq τk τ (fun a b hab ↦ Subtype.ext (τ.injective
      (congrArg Subtype.val hab))) (RingHom.ext fun _ ↦ rfl)
  -- (A3) for `Φ⁻¹`, and Theorem B for `Φ⁻¹`
  have A3y : VAlgIndep k fun i ↦ MilnorKQ.degOne Φ.symm.toAlgHom 〚yu i〛 := by
    have hfun : (fun i ↦ MilnorKQ.degOne Φ.symm.toAlgHom 〚yu i〛) =
        fun i ↦ (N i : ℚ)⁻¹ • cls (constUnits k K) (.ofMul (x i)) := by
      funext i
      rw [← hw i, MilnorKQ.degOne_symm_degOne Φ hΦ, ← hx i, ← Nat.cast_smul_eq_nsmul ℚ,
        inv_smul_smul₀ (hNq i)]
    rw [hfun, VAlgIndep.smul_iff fun i ↦ inv_ne_zero (hNq i), VAlgIndep.cls_iff]
    exact hxk
  obtain ⟨σ, hσ, s, -, hΦσ⟩ := theoremB l k hl hk Φ.symm.toAlgHom hΦs hΦs₁.1 ⟨yu, A3y⟩ A4'
  -- Step 4: `σ ∘ τ` and `τ ∘ σ` are powers of the Frobenius, so `τ` is bijective
  have hkK : ∃ t : K, t ∉ k := ⟨_, fun h ↦ hxk.transcendental 0 (isAlgebraic_algebraMap
    (⟨_, h⟩ : k))⟩
  have hlL : ∃ t : L, t ∉ l := ⟨_, fun h ↦ hy.transcendental 0 (isAlgebraic_algebraMap
    (⟨_, h⟩ : l))⟩
  have hστ (t : K) : σ.comp τ t ∈ k ↔ t ∈ k := (hσ (τ t)).trans (hτ t)
  have hτσ (t : L) : τ.comp σ t ∈ l ↔ t ∈ l := (hτ (σ t)).trans (hσ t)
  have hcomp := MilnorKQ.smul_cls_comp_eq_of_symm Φ hΦτ hΦσ
  obtain ⟨j, hj, -⟩ := theoremB_unique k k hk hkK (RingHom.id K) (σ.comp τ) (fun _ ↦ Iff.rfl) hστ
    1 (s * r) one_ne_zero (MilnorKQ.algHom_ext_cls fun a ↦ by
      rw [degScale_comp_map_ι, degScale_comp_map_ι, mapRingHom_cls, mapRingHom_cls, hcomp,
        one_smul]
      rfl)
  have hcomp' : ∀ b : Lˣ, (r * s) • cls (constUnits l L)
      (.ofMul (Units.map ((τ.comp σ : L →+* L) : L →* L) b)) = cls (constUnits l L) (.ofMul b) := by
    have hΦ' : Φ.symm.symm.toAlgHom =
        (degScale (constUnits l L) r).comp
          (MilnorKQ.map τ (constUnits_le_comap fun x hx ↦ (hτ x).2 hx)) := by
      rw [AlgEquiv.symm_symm]
      exact hΦτ
    exact MilnorKQ.smul_cls_comp_eq_of_symm Φ.symm hΦσ hΦ'
  obtain ⟨j', hj', -⟩ := theoremB_unique l l hl hlL (RingHom.id L) (τ.comp σ) (fun _ ↦ Iff.rfl) hτσ
    1 (r * s) one_ne_zero (MilnorKQ.algHom_ext_cls fun b ↦ by
      rw [degScale_comp_map_ι, degScale_comp_map_ι, mapRingHom_cls, mapRingHom_cls, hcomp',
        one_smul]
      rfl)
  have hτσb : Function.Bijective (τ.comp σ) := by
    rw [hj', RingHom.comp_id]
    exact (frobeniusEquiv L (ringExpChar L) ^ j').bijective
  have hτsurj : Function.Surjective τ :=
    (show Function.Surjective (τ ∘ σ) from hτσb.2).of_comp
  let τ₀ : K ≃+* L := RingEquiv.ofBijective τ ⟨τ.injective, hτsurj⟩
  have hτ₀ : ∀ t : K, τ₀ t ∈ l ↔ t ∈ k := hτ
  -- Step 5: the lattice lemma gives `r = ±1`
  have hψ : ∀ a : Kˣ, VOf.ofQuot (constUnits l L) (.ofMul (degOneEquiv φ hφ (a : Kˣ ⧸ _))) =
      r • cls (constUnits l L) (.ofMul (Units.map (τ : K →* L) a)) := fun a ↦ by
    rw [← degOne_ratAlgEquiv_cls hφ, ← hΦdef, hrel]
  have hNDcls : ∀ ℓ : ℕ, ℓ.Prime → ∃ y : Lˣ, ∀ z : Lˣ,
      cls (constUnits l L) (.ofMul y) ≠ ℓ • cls (constUnits l L) (.ofMul z) := by
    intro ℓ hℓ
    obtain ⟨y, hy⟩ := hND ℓ hℓ
    refine ⟨y, fun z hz ↦ hy z ?_⟩
    rw [← sub_eq_zero, ← cls_pow, ← cls_div, V.cls_eq_zero_iff, mem_constUnits_subfield] at hz
    exact hz
  have hr1 : r = 1 ∨ r = -1 := eq_one_or_eq_neg_one_of_ofQuot_eq_smul
    (degOneEquiv φ hφ).surjective hτsurj hψ hNDcls
  -- `Lˣ ⧸ lˣ` is torsion-free
  have htf : ∀ (t : Lˣ) (n : ℕ), 0 < n → t ^ n ∈ constUnits l L → t ∈ constUnits l L :=
    fun t n hn ht ↦ mem_constUnits_subfield.2 (hl _ (V.isAlgebraic_of_pow_mem hn ht))
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, r = (ε : ℚ) := by
    rcases hr1 with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  refine ⟨τ₀, hτ₀, eq_mapEquiv_or_of_apply_ι (comap_constUnits_eq hτ₀) (ε := ε) fun a ↦ ?_⟩
  have key : degOneEquiv φ hφ (a : Kˣ ⧸ constUnits k K) =
      ((Units.map ((τ₀ : K →+* L) : K →* L) a ^ (ε : ℤ) : Lˣ) : Lˣ ⧸ constUnits l L) := by
    refine Additive.ofMul.injective (VOf.ofQuot_injective htf ?_)
    rw [hψ, VOf.ofQuot_mk, cls_zpow, hε, Int.cast_smul_eq_zsmul]
    rfl
  rw [apply_ι_ofMul φ hφ, key]

/-- **Uniqueness in the integral form of Theorem B relative to the constants.** If `L` contains an
element transcendental over `l`, the field isomorphism `τ₀` of `MilnorKRel.integralTheoremB` is
determined by `φ`. -/
theorem integralTheoremB_unique (hlL : ∃ y : L, Transcendental l y)
    {φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L)} {τ₀ τ₁ : K ≃+* L}
    (hτ₀ : ∀ x : K, τ₀ x ∈ l ↔ x ∈ k) (hτ₁ : ∀ x : K, τ₁ x ∈ l ↔ x ∈ k)
    (h₀ : φ = mapEquiv τ₀ (comap_constUnits_eq hτ₀) ∨
      φ = (mapEquiv τ₀ (comap_constUnits_eq hτ₀)).trans (negDeg (constUnits l L)))
    (h₁ : φ = mapEquiv τ₁ (comap_constUnits_eq hτ₁) ∨
      φ = (mapEquiv τ₁ (comap_constUnits_eq hτ₁)).trans (negDeg (constUnits l L))) :
    τ₀ = τ₁ := by
  obtain ⟨y, hy⟩ := hlL
  have ht (τ : K ≃+* L) : ∃ t : K, Transcendental l (τ t) := ⟨τ.symm y, by rwa [τ.apply_symm_apply]⟩
  exact eq_of_eq_mapEquiv_or (fun c hc ↦ mem_constUnits_subfield.1 hc) (ht τ₀) (ht τ₁) h₀ h₁

/-- **The two cases of the integral form of Theorem B relative to the constants exclude each
other**: if `L` contains an element transcendental over `l`, then `τ_*` is never
`(-1)^deg ∘ τ'_*`. -/
theorem mapEquiv_constUnits_ne_trans_negDeg (hlL : ∃ y : L, Transcendental l y)
    {τ τ' : K ≃+* L} (hτ : ∀ x : K, τ x ∈ l ↔ x ∈ k) (hτ' : ∀ x : K, τ' x ∈ l ↔ x ∈ k) :
    mapEquiv τ (comap_constUnits_eq hτ) ≠
      (mapEquiv τ' (comap_constUnits_eq hτ')).trans (negDeg (constUnits l L)) := by
  obtain ⟨y, hy⟩ := hlL
  exact mapEquiv_ne_trans_negDeg (fun c hc ↦ mem_constUnits_subfield.1 hc) _ _
    ⟨τ'.symm y, by rwa [τ'.apply_symm_apply]⟩

end MilnorKRel

end MilnorAlgDep
