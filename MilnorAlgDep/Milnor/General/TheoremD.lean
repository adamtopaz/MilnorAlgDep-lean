module

public import MilnorAlgDep.Milnor.General.PerfectClosure
public import MilnorAlgDep.Milnor.General.TheoremC
public import MilnorAlgDep.Milnor.TheoremD
public import MilnorAlgDep.Milnor.Integral.Relative.TheoremB

/-!
# Theorem D modulo an arbitrary subgroup of constants

Generalization of Blueprint Theorem D (Section 1.2, proved in Section 7.4), and of Blueprint
Theorem B for isomorphisms, to Milnor rings modulo an arbitrary subgroup of constants; the
generalization is not in the blueprint. See `notes/general-constants.md`, Theorem G2.

Let `K`, `L` be fields with relatively algebraically closed subfields `k ⊆ K`, `l ⊆ L`, each field
containing two elements algebraically independent over the subfield, and let `H ≤ kˣ`, `H' ≤ lˣ`
be any subgroups. Every isomorphism of graded `ℚ`-algebras `φ : MilnorKQ H ≅ MilnorKQ H'` is
`r^deg ∘ τ_*` for a field isomorphism `τ : K^i ≅ L^i` of perfect closures and `r ∈ ℚ^×`
(`theoremD_general`).

## Encoding

* Perfect closures `K^i`, `L^i` as in `theoremD`.
* On the perfect closures we use the saturations of the images of `H`, `H'`:
  `H^i = satImage (algebraMap K K^i) H`, the elements of `(K^i)ˣ` with a positive power in `H`.
  Then `MilnorKQ H ≅ MilnorKQ H^i` (`MilnorKQ.perfectClosureSatEquiv`), and `τ` maps `H^i` onto
  `H'^i` (it maps `H^i` into `H'^i`, and `τ⁻¹` maps `H'^i` into `H^i`). The saturation (rather
  than the image) is needed for `τ_*` to be defined: `φ₁ [x] = r [τ x]` only says that `τ`
  maps `H` into the saturation of `H'`; for `H = ⊥` the image would be `⊥`, but `τ` maps `⊥`
  into `⊥` anyway, and `theoremD` is recovered in `theoremD_of_general` (the groups of roots of
  unity `H^i = μ(K^i)` are invisible rationally).
* The conclusion: the square `MilnorKQ H → MilnorKQ H' → MilnorKQ H'^i` equals
  `MilnorKQ H → MilnorKQ H^i → MilnorKQ H'^i`, the last map `r^deg ∘ τ_*`; and in degree one,
  `[φ₁ x] = r [τ x]` in `VOf H'^i` for `x ∈ Kˣ`.

## Proof

As for Theorem D: replace `K`, `L` by `K^i`, `L^i` and `H`, `H'` by `H^i`, `H'^i`
(`H^i ≤ (k^i)ˣ`, `k^i` relatively algebraically closed in `K^i`); (A3) holds for `φ` and `φ⁻¹`
since their degree one parts are onto; (A4) is obtained as in `theoremD` (an embedding in either
direction forces equal characteristics); `theoremC_general` gives `τ : K^i → L^i` and
`τ' : L^i → K^i`; `τ ∘ τ'` satisfies `s [τ τ' y] = [y]`, so it is a power of the Frobenius by the
uniqueness in Theorem A (`GeneralD.bijective_of_smul_cls_map_eq`), and `τ` is an isomorphism.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf MilnorKQ GeneralC

variable {K L : Type*} [Field K] [Field L]

namespace GeneralD

/-- Generalization of `TheoremD.bijective_of_smul_cls_map_eq`: let `M` be a perfect field, `l ⊆ M`
relatively algebraically closed with `M ≠ l`, `H ≤ lˣ`. If `σ : M → M` is a field endomorphism
with `s [σ x] = [x]` in `VOf H` for all `x`, then `σ` is a power of the Frobenius (uniqueness in
Theorem A, applied to `M^× → V_{M|l}`), hence bijective. -/
theorem bijective_of_smul_cls_map_eq {M : Type*} [Field M] [PerfectField M] {l : Subfield M}
    (hl : ∀ x : M, IsAlgebraic l x → x ∈ l) (hlM : ∃ x : M, x ∉ l) {H : Subgroup Mˣ}
    (hH : H ≤ constUnits l M) (σ : M →+* M) (s : ℚ)
    (h : ∀ x : Mˣ, s • cls H (.ofMul (Units.map (σ : M →* M) x)) = cls H (.ofMul x)) :
    Function.Bijective σ := by
  have : IsRelAlgClosed l M := IsRelAlgClosed.of_subfield hl
  let ψ : Additive Mˣ →+ V l M := cls (constUnits l M)
  have h₁ (x : Mˣ) : ψ (.ofMul x) = (1 : ℚ) • 〚Units.map (RingHom.id M : M →* M) x〛 := by
    rw [show Units.map (RingHom.id M : M →* M) x = x from Units.ext rfl, one_smul]
  have h₂ (x : Mˣ) : ψ (.ofMul x) = s • 〚Units.map (σ : M →* M) x〛 := by
    change cls _ _ = _
    rw [← proj_cls hH, ← h x, map_smul, proj_cls]
  have hψ : ψ ≠ 0 := by
    obtain ⟨x, hx⟩ := hlM
    have hx0 : x ≠ 0 := fun h0 ↦ hx (h0 ▸ l.zero_mem)
    intro h0
    have h0x := DFunLike.congr_fun h0 (.ofMul (Units.mk0 x hx0))
    change cls _ _ = 0 at h0x
    rw [V.cls_eq_zero_iff, mem_constUnits_subfield, Units.val_mk0] at h0x
    exact hx h0x
  obtain ⟨j, hj, -⟩ := theoremA_perfect_unique l hl ψ hψ (RingHom.id M) σ 1 s h₁ h₂
  rw [hj, RingHom.comp_id]
  exact (frobeniusEquiv M (ringExpChar M) ^ j).bijective

/-- (A3) from surjectivity: if `φ₁` is onto and `y₀, y₁ ∈ L` are algebraically independent over
`l`, then preimages of `[y₀], [y₁]` give (A3) for `φ` (as in
`TheoremD.exists_eq_of_degOne_bijective`). -/
theorem exists_vAlgIndep_of_surjective {H : Subgroup Kˣ} {l : Subfield L} {H' : Subgroup Lˣ}
    (hH' : H' ≤ constUnits l L) {φ : MilnorKQ H →ₐ[ℚ] MilnorKQ H'}
    (hφ₁ : Function.Surjective (degOne φ)) {y : Fin 2 → L} (hy : AlgebraicIndependent l y) :
    ∃ x : Fin 2 → Kˣ, VAlgIndep l fun i ↦ VOf.proj hH' (degOne φ 〚x i〛) := by
  let yu i := Units.mk0 (y i) (hy.ne_zero i)
  choose w hw using fun i ↦ hφ₁ (cls H' (.ofMul (yu i)))
  choose N x hN hx using fun i ↦ exists_nsmul_eq_cls (w i)
  refine ⟨x, ?_⟩
  have hv : (fun i ↦ VOf.proj hH' (degOne φ 〚x i〛)) =
      fun i ↦ (N i : ℚ) • cls (constUnits l L) (.ofMul (yu i)) := by
    ext i
    rw [← hx i, map_nsmul, hw i, map_nsmul, proj_cls, Nat.cast_smul_eq_nsmul]
  rw [hv, VAlgIndep.smul_iff fun i ↦ Nat.cast_ne_zero.2 (hN i).ne', VAlgIndep.cls_iff]
  exact hy

-- TODO(move): belongs to `Foundations/PerfectClosure.lean`.
/-- Two elements of `L` algebraically independent over `l` stay algebraically independent over
`l^i` in a perfect closure. -/
theorem algebraicIndependent_perfectClosureIn {l : Subfield L} (M : Type*) [Field M]
    [Algebra L M] (p : ℕ) [ExpChar M p] {y : Fin 2 → L} (hy : AlgebraicIndependent l y) :
    AlgebraicIndependent (perfectClosureIn l M p) (algebraMap L M ∘ y) := by
  let yu i := Units.mk0 (y i) (hy.ne_zero i)
  have h := (V.vAlgIndep_toPerfectClosure_iff l M p
    fun i ↦ cls (constUnits l L) (.ofMul (yu i))).2 (VAlgIndep.cls_iff.2 hy)
  have h' : VAlgIndep (perfectClosureIn l M p) fun i ↦
      cls (constUnits (perfectClosureIn l M p) M)
        (.ofMul (Units.map (algebraMap L M : L →* M) (yu i))) := by
    convert h using 2 with i
    rw [V.toPerfectClosure_cls]
  have h'' := VAlgIndep.cls_iff.1 h'
  convert h'' using 1
  ext i
  simp [yu]

end GeneralD

open GeneralD

/-- **Theorem D modulo an arbitrary subgroup of constants** (generalization of Blueprint
Theorem D, and of Blueprint Theorem B for isomorphisms; not in the blueprint).

Let `K`, `L` be fields, `k ⊆ K` and `l ⊆ L` relatively algebraically closed subfields such that
`K` (resp. `L`) contains two elements algebraically independent over `k` (resp. `l`), and let
`H ≤ kˣ`, `H' ≤ lˣ` be any subgroups. Let `φ : MilnorKQ H ≅ MilnorKQ H'` be an isomorphism of
graded `ℚ`-algebras, and `K^i`, `L^i` perfect closures, on which we use the saturations
`H^i = satImage _ H`, `H'^i = satImage _ H'` of the images of `H`, `H'` (the units with a positive
power in `H`, resp. `H'`). Then there are a field isomorphism `τ : K^i ≅ L^i` mapping `H^i` into
`H'^i` and `r ∈ ℚ`, `r ≠ 0`, such that `φ` corresponds to `r^deg ∘ τ_*` under the isomorphisms
`MilnorKQ H ≅ MilnorKQ H^i` and `MilnorKQ H' ≅ MilnorKQ H'^i` induced by the inclusions; in degree
one, `[φ₁ x] = r [τ x]` in `VOf H'^i` for all `x ∈ Kˣ`. -/
theorem theoremD_general
    (k : Subfield K) (hk : ∀ x : K, IsAlgebraic k x → x ∈ k)
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent k x) (H : Subgroup Kˣ) (hH : H ≤ constUnits k K)
    (l : Subfield L) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (hL : ∃ y : Fin 2 → L, AlgebraicIndependent l y) (H' : Subgroup Lˣ)
    (hH' : H' ≤ constUnits l L)
    (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : IsGraded φ.toAlgHom)
    (pK : ℕ) [ExpChar K pK] (Ki : Type*) [Field Ki] [Algebra K Ki] [ExpChar Ki pK]
    [PerfectRing Ki pK] [IsPerfectClosure (algebraMap K Ki) pK]
    (pL : ℕ) [ExpChar L pL] (Li : Type*) [Field Li] [Algebra L Li] [ExpChar Li pL]
    [PerfectRing Li pL] [IsPerfectClosure (algebraMap L Li) pL] :
    ∃ (τ : Ki ≃+* Li) (r : ℚ) (hτ : satImage (algebraMap K Ki) H ≤
        (satImage (algebraMap L Li) H').comap (Units.map ((τ : Ki →+* Li) : Ki →* Li))),
      r ≠ 0 ∧
      (∀ x : Kˣ, VOf.mapRingHom (algebraMap L Li) (le_comap_satImage _ H')
          (degOne φ.toAlgHom 〚x〛) =
        r • 〚Units.map ((τ : Ki →+* Li) : Ki →* Li) (Units.map (algebraMap K Ki : K →* Ki) x)〛) ∧
      (map (algebraMap L Li) (le_comap_satImage _ H')).comp φ.toAlgHom =
        ((degScale (satImage (algebraMap L Li) H') r).comp (map (τ : Ki →+* Li) hτ)).comp
          (map (algebraMap K Ki) (le_comap_satImage _ H)) := by
  have : PerfectField Ki := PerfectRing.toPerfectField Ki pK
  have : PerfectField Li := PerfectRing.toPerfectField Li pL
  set Hs := satImage (algebraMap K Ki) H with hHsdef
  set H's := satImage (algebraMap L Li) H' with hH'sdef
  -- Replace `K`, `L`, `H`, `H'` by `K^i`, `L^i`, `H^i`, `H'^i`.
  let jK := MilnorKQ.perfectClosureSatEquiv K Ki pK H
  let jL := MilnorKQ.perfectClosureSatEquiv L Li pL H'
  let φ' : MilnorKQ Hs ≃ₐ[ℚ] MilnorKQ H's := (jK.symm.trans φ).trans jL
  have hφ' : IsGraded φ'.toAlgHom := (isGraded_perfectClosureSatEquiv L Li pL H').comp
    (hφ.comp (isGraded_perfectClosureSatEquiv_symm K Ki pK H))
  have hφ's : IsGraded φ'.symm.toAlgHom := hφ'.symm
  have hφ'₁ := degOne_bijective φ' hφ'
  have hφ's₁ := degOne_bijective φ'.symm hφ's
  -- the subfields `k^i`, `l^i`
  set ki := perfectClosureIn k Ki pK
  set li := perfectClosureIn l Li pL
  have hki : ∀ y : Ki, IsAlgebraic ki y → y ∈ ki := perfectClosureIn_isRelAlgClosed k Ki pK hk
  have hli : ∀ y : Li, IsAlgebraic li y → y ∈ li := perfectClosureIn_isRelAlgClosed l Li pL hl
  have hHs : Hs ≤ constUnits ki Ki := satImage_le_constUnits_perfectClosureIn k Ki pK hk hH
  have hH's : H's ≤ constUnits li Li := satImage_le_constUnits_perfectClosureIn l Li pL hl hH'
  obtain ⟨xK, hxK⟩ := hK
  obtain ⟨yL, hyL⟩ := hL
  have hkiK : ∃ x : Ki, x ∉ ki :=
    ⟨_, algebraMap_notMem_perfectClosureIn k Ki pK (hxK.transcendental 0)⟩
  have hliL : ∃ y : Li, y ∉ li :=
    ⟨_, algebraMap_notMem_perfectClosureIn l Li pL (hyL.transcendental 0)⟩
  -- (A3) for `φ'` and `φ'⁻¹`
  have A3 := exists_vAlgIndep_of_surjective hH's hφ'₁.2
    (algebraicIndependent_perfectClosureIn Li pL hyL)
  have A3' := exists_vAlgIndep_of_surjective hHs hφ's₁.2
    (algebraicIndependent_perfectClosureIn Ki pK hxK)
  -- characteristics: an embedding in either direction forces equal characteristics
  have hcK : ringChar Ki = ringChar K := (ringChar_eq_of_ringHom (algebraMap K Ki)).symm
  have hcL : ringChar Li = ringChar L := (ringChar_eq_of_ringHom (algebraMap L Li)).symm
  have hchar : ringChar K = 0 ↔ ringChar L = 0 := by
    constructor
    · intro hK0
      by_contra hL0
      obtain ⟨τ', -⟩ := theoremC_general li hli hliL H's hH's ki hki Hs hHs φ'.symm.toAlgHom hφ's
        hφ's₁.1 A3' fun h ↦ absurd (hcK.trans hK0) h
      exact hL0 (by rw [← hcL, ringChar_eq_of_ringHom τ', hcK, hK0])
    · intro hL0
      by_contra hK0
      obtain ⟨τ, -⟩ := theoremC_general ki hki hkiK Hs hHs li hli H's hH's φ'.toAlgHom hφ'
        hφ'₁.1 A3 fun h ↦ absurd (hcL.trans hL0) h
      exact hK0 (by rw [← hcK, ringChar_eq_of_ringHom τ, hcL, hL0])
  have A4 : ringChar Li ≠ 0 → ringChar Ki ≠ 0 := by
    rw [hcK, hcL]
    exact fun h h' ↦ h (hchar.1 h')
  have A4' : ringChar Ki ≠ 0 → ringChar Li ≠ 0 := by
    rw [hcK, hcL]
    exact fun h h' ↦ h (hchar.2 h')
  obtain ⟨τ, r, hr, hdeg, -⟩ :=
    theoremC_general ki hki hkiK Hs hHs li hli H's hH's φ'.toAlgHom hφ' hφ'₁.1 A3 A4
  obtain ⟨τ', r', -, hdeg', -⟩ :=
    theoremC_general li hli hliL H's hH's ki hki Hs hHs φ'.symm.toAlgHom hφ's hφ's₁.1 A3' A4'
  -- `τ ∘ τ'` is a power of the Frobenius, so `τ` is an isomorphism
  have hcomp (y : Liˣ) : (r * r') • cls H's (.ofMul (Units.map ((τ.comp τ') : Li →* Li) y)) =
      cls H's (.ofMul y) := by
    have h1 := MilnorKQ.degOne_symm_degOne φ'.symm hφ's (cls H's (.ofMul y))
    rw [AlgEquiv.symm_symm, hdeg', map_smul, hdeg, smul_smul, mul_comm r'] at h1
    exact h1
  have hb : Function.Bijective (τ.comp τ') :=
    bijective_of_smul_cls_map_eq hli hliL hH's _ _ hcomp
  let τe : Ki ≃+* Li :=
    RingEquiv.ofBijective τ ⟨τ.injective, (show Function.Surjective (τ ∘ τ') from hb.2).of_comp⟩
  have hτe : (τe : Ki →+* Li) = τ := RingHom.ext fun _ ↦ rfl
  -- `τ` maps `H^i` into `H'^i`
  have hτ : Hs ≤ H's.comap (Units.map ((τe : Ki →+* Li) : Ki →* Li)) := by
    intro x hx
    rw [hτe]
    have h0 : r • cls H's (.ofMul (Units.map (τ : Ki →* Li) x)) = 0 := by
      rw [← hdeg, cls_eq_zero_of_mem hx, map_zero]
    obtain ⟨n, hn, hxn⟩ := (cls_eq_zero_iff _).1 ((smul_eq_zero.1 h0).resolve_left hr)
    exact mem_satImage_of_pow_mem hn hxn
  have hφ'τ : φ'.toAlgHom = (degScale H's r).comp (map (τe : Ki →+* Li) hτ) := by
    refine eq_degScale_comp_map hφ' _ hτ r fun x ↦ ?_
    rw [hdeg, hτe]
  have hsq : (map (algebraMap L Li) (le_comap_satImage _ H')).comp φ.toAlgHom =
      ((degScale H's r).comp (map (τe : Ki →+* Li) hτ)).comp
        (map (algebraMap K Ki) (le_comap_satImage _ H)) := by
    rw [← hφ'τ]
    refine AlgHom.ext fun y ↦ ?_
    change jL (φ y) = jL (φ (jK.symm (jK y)))
    rw [AlgEquiv.symm_apply_apply]
  refine ⟨τe, r, hτ, hr, fun x ↦ ?_, hsq⟩
  have h1 := AlgHom.congr_fun hsq (ι H (cls H (.ofMul x)))
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hφ.apply_ι, map_ι, map_ι,
    mapRingHom_cls, map_ι, mapRingHom_cls, degScale_ι, ← map_smul, ι_inj] at h1
  exact h1

/-- **Blueprint Theorem D, derived from `theoremD_general`** (the case `H = ⊥`, `H' = ⊥`, `k`, `l`
the algebraic closures of the prime fields): the conclusion of `theoremD`, under the same
hypotheses. The general theorem gives `[φ₁ x] = r [τ x]` modulo the roots of unity of `L^i`, and
the projection `(L^i)^×_ℚ → VOf μ(L^i)` is injective. -/
theorem theoremD_of_general
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) ≃ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ))
    (hφ : IsGraded φ.toAlgHom)
    (pK : ℕ) [ExpChar K pK] (Ki : Type*) [Field Ki] [Algebra K Ki] [ExpChar Ki pK]
    [PerfectRing Ki pK] [IsPerfectClosure (algebraMap K Ki) pK]
    (pL : ℕ) [ExpChar L pL] (Li : Type*) [Field Li] [Algebra L Li] [ExpChar Li pL]
    [PerfectRing Li pL] [IsPerfectClosure (algebraMap L Li) pL] :
    ∃ (τ : Ki ≃+* Li) (r : ℚ), r ≠ 0 ∧
      (map (algebraMap L Li) bot_le).comp φ.toAlgHom =
        ((degScale (⊥ : Subgroup Liˣ) r).comp (map (τ : Ki →+* Li) bot_le)).comp
          (map (algebraMap K Ki) bot_le) := by
  obtain ⟨xK, hxK⟩ := hK
  obtain ⟨yL, hyL⟩ := hL
  obtain ⟨τ, r, -, hr, hdeg, -⟩ := theoremD_general (primeAlgClosure K)
    isRelAlgClosed_primeAlgClosure
    ⟨xK, (algebraicIndependent_bot_iff fun _ ↦ mem_primeAlgClosure).1 hxK⟩ ⊥ bot_le
    (primeAlgClosure L) isRelAlgClosed_primeAlgClosure
    ⟨yL, (algebraicIndependent_bot_iff fun _ ↦ mem_primeAlgClosure).1 hyL⟩ ⊥ bot_le
    φ hφ pK Ki pL Li
  refine ⟨τ, r, hr, algHom_ext_cls fun a ↦ ?_⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, hφ.apply_ι, map_ι, map_ι,
    mapRingHom_cls, map_ι, mapRingHom_cls, degScale_ι, ← map_smul, ι_inj]
  -- compare in `VOf μ(L^i)`, into which `(L^i)^×_ℚ` injects
  have ht : ∀ c ∈ satImage (algebraMap L Li) ⊥, ∃ n : ℕ, 0 < n ∧ c ^ n ∈ (⊥ : Subgroup Liˣ) :=
    fun c ⟨n, hn, hc⟩ ↦ ⟨n, hn, by rwa [Subgroup.map_bot] at hc⟩
  have hpm (v : VOf (⊥ : Subgroup Lˣ)) :
      VOf.proj (bot_le : ⊥ ≤ satImage (algebraMap L Li) ⊥)
        (VOf.mapRingHom (algebraMap L Li) bot_le v) =
      VOf.mapRingHom (algebraMap L Li) (le_comap_satImage _ ⊥) v :=
    LinearMap.congr_fun (f := VOf.proj (bot_le : ⊥ ≤ satImage (algebraMap L Li) ⊥) ∘ₗ
        VOf.mapRingHom (algebraMap L Li) bot_le)
      (linearMap_ext fun b ↦ by rw [LinearMap.comp_apply, mapRingHom_cls, proj_cls,
        mapRingHom_cls]) v
  refine VOf.proj_injective_of_forall_pow_mem bot_le ht ?_
  rw [hpm, hdeg, map_smul, proj_cls]

end MilnorAlgDep
