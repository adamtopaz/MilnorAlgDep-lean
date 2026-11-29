module

public import MilnorAlgDep.Milnor.General.Saturation
public import MilnorAlgDep.Milnor.PerfectClosure
public import MilnorAlgDep.Foundations.PerfectClosure

/-!
# `MilnorKQ H` does not change under purely inseparable extensions

Generalization of `MilnorAlgDep.Milnor.PerfectClosure` (Blueprint Sections 1.2 and 7.4: "`𝒦_*`
does not change under purely inseparable extensions") from `𝒦_*(K) = MilnorKQ ⊥` to `MilnorKQ H`
for an arbitrary subgroup `H ≤ Kˣ`, as used in Blueprint Theorem 11.13.

Let `M / K` be a `p`-radical extension (for instance a perfect closure) and `H ≤ Kˣ`. On `M` we
use the saturation of the image of `H`, `satImage (algebraMap K M) H` (the elements of `Mˣ` some
power of which comes from `H`). Then `VOf H → VOf (satImage _ H)` is bijective and
`MilnorKQ H → MilnorKQ (satImage _ H)` is an isomorphism of graded `ℚ`-algebras
(`MilnorKQ.perfectClosureSatEquiv`). For `H = ⊥` the subgroup `satImage _ ⊥` is the group of roots
of unity of `M`. The theorem `MilnorKQ.perfectClosureEquiv` is the version with `⊥` on both sides.

## Main definitions

* `satImage f H`: the saturation in `Mˣ` of the image of `H ≤ Kˣ` under `f : K →+* M`.
* `MilnorKQ.perfectClosureSatEquiv K M p H : MilnorKQ H ≃ₐ[ℚ] MilnorKQ (satImage _ H)`.

## Main statements

* `satImage_le_constUnits_perfectClosureIn`: if `H ≤ kˣ` with `k` relatively algebraically closed
  in `K` and `M` is a perfect closure of `K`, then `satImage _ H ≤ (k^i)ˣ`.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf MilnorKQ

section satImage

variable {K M : Type*} [Field K] [Field M]

/-- The saturation in `Mˣ` of the image of a subgroup `H ≤ Kˣ` under a ring homomorphism
`f : K →+* M`: the units of `M` some positive power of which is the image of an element of `H`. -/
def satImage (f : K →+* M) (H : Subgroup Kˣ) : Subgroup Mˣ :=
  Subgroup.sat (H.map (Units.map (f : K →* M)))

theorem mem_satImage {f : K →+* M} {H : Subgroup Kˣ} {y : Mˣ} :
    y ∈ satImage f H ↔ ∃ n : ℕ, 0 < n ∧ y ^ n ∈ H.map (Units.map (f : K →* M)) :=
  Iff.rfl

theorem le_comap_satImage (f : K →+* M) (H : Subgroup Kˣ) :
    H ≤ (satImage f H).comap (Units.map (f : K →* M)) :=
  fun _ hx ↦ Subgroup.le_sat _ (Subgroup.mem_map_of_mem _ hx)

/-- `satImage f H` is saturated. -/
theorem mem_satImage_of_pow_mem {f : K →+* M} {H : Subgroup Kˣ} {y : Mˣ} {n : ℕ} (hn : 0 < n)
    (hy : y ^ n ∈ satImage f H) : y ∈ satImage f H :=
  Subgroup.mem_sat_of_pow_mem hn hy

theorem sat_satImage_le (f : K →+* M) (H : Subgroup Kˣ) :
    Subgroup.sat (satImage f H) ≤ satImage f H :=
  fun _ ⟨_, hn, hy⟩ ↦ mem_satImage_of_pow_mem hn hy

/-- An element of `Kˣ` whose image lies in `satImage f H` has a power in `H`. -/
theorem exists_pow_mem_of_map_mem_satImage {f : K →+* M} {H : Subgroup Kˣ} {x : Kˣ}
    (hx : Units.map (f : K →* M) x ∈ satImage f H) : ∃ n : ℕ, 0 < n ∧ x ^ n ∈ H := by
  obtain ⟨n, hn, h, hh, hfh⟩ := hx
  refine ⟨n, hn, ?_⟩
  rw [← map_pow] at hfh
  rwa [← Units.map_injective f.injective hfh]

end satImage

section PerfectClosure

variable (K M : Type*) [Field K] [Field M] [Algebra K M] (p : ℕ) [ExpChar M p]
  [IsPRadical (algebraMap K M) p] (H : Subgroup Kˣ)

namespace VOf

include p in
/-- The map `VOf H → VOf (satImage _ H)` induced by a `p`-radical extension `M / K` is
bijective. -/
theorem mapRingHom_algebraMap_satImage_bijective :
    Function.Bijective (VOf.mapRingHom (algebraMap K M) (le_comap_satImage _ H) :
      VOf H →ₗ[ℚ] VOf (satImage (algebraMap K M) H)) := by
  set f : VOf H →ₗ[ℚ] VOf (satImage (algebraMap K M) H) :=
    VOf.mapRingHom (algebraMap K M) (le_comap_satImage _ H) with hf
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
    obtain ⟨n, a, hn, ha⟩ := exists_nsmul_eq_cls v
    have h0 : f (n • v) = 0 := by
      rw [map_nsmul, hv, smul_zero]
    rw [ha, hf, mapRingHom_cls, VOf.cls_eq_zero_iff] at h0
    obtain ⟨k, hk, hmem⟩ := h0
    rw [← map_pow] at hmem
    obtain ⟨m, hm, hm'⟩ := exists_pow_mem_of_map_mem_satImage hmem
    have hcls : cls H (.ofMul a) = 0 :=
      (VOf.cls_eq_zero_iff a).2 ⟨k * m, Nat.mul_pos hk hm, by rwa [pow_mul]⟩
    rw [hcls, ← smul_zero n] at ha
    exact nsmul_left_cancel hn.ne' ha
  · intro w
    obtain ⟨n, b, hn, hb⟩ := exists_nsmul_eq_cls w
    obtain ⟨m, x, hx⟩ := IsPRadical.pow_mem (algebraMap K M) p (b : M)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx
      exact pow_ne_zero _ b.ne_zero hx.symm
    have hu : Units.map (algebraMap K M : K →* M) (Units.mk0 x hx0) = b ^ (p ^ m) :=
      Units.ext (by simp [hx])
    have hne : ((p ^ m * n : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (expChar_ne_zero M p)) hn.ne')
    refine ⟨((p ^ m * n : ℕ) : ℚ)⁻¹ • cls H (.ofMul (Units.mk0 x hx0)), ?_⟩
    rw [map_smul, hf, mapRingHom_cls, hu, cls_pow, ← hb, smul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
      smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- The isomorphism `VOf H ≅ VOf (satImage _ H)` for a `p`-radical extension `M / K`. -/
noncomputable def perfectClosureSatLinearEquiv :
    VOf H ≃ₗ[ℚ] VOf (satImage (algebraMap K M) H) :=
  LinearEquiv.ofBijective _ (mapRingHom_algebraMap_satImage_bijective K M p H)

@[simp]
theorem perfectClosureSatLinearEquiv_apply (v : VOf H) :
    perfectClosureSatLinearEquiv K M p H v =
      VOf.mapRingHom (algebraMap K M) (le_comap_satImage _ H) v :=
  rfl

end VOf

namespace MilnorKQ

/-- The Steinberg relation for the inverse of `VOf H ≅ VOf (satImage _ H)`: if `a + b = 1` in `M`,
then `a ^ (p ^ m) + b ^ (p ^ m) = 1` comes from `K`. -/
theorem ι_perfectClosureSatEquiv_symm_mul_eq_zero (a b : Mˣ) (hab : (a : M) + b = 1) :
    ι H ((VOf.perfectClosureSatLinearEquiv K M p H).symm (cls _ (.ofMul a))) *
      ι H ((VOf.perfectClosureSatLinearEquiv K M p H).symm (cls _ (.ofMul b))) = 0 := by
  obtain ⟨ma, hma⟩ := exists_pow_eq_algebraMap_of_le K M p (a : M)
  obtain ⟨mb, hmb⟩ := exists_pow_eq_algebraMap_of_le K M p (b : M)
  obtain ⟨x, hx⟩ := hma (ma + mb) le_self_add
  obtain ⟨y, hy⟩ := hmb (ma + mb) le_add_self
  set m := ma + mb
  have hx0 : x ≠ 0 := fun h ↦ pow_ne_zero _ a.ne_zero (by rw [← hx, h, map_zero])
  have hy0 : y ≠ 0 := fun h ↦ pow_ne_zero _ b.ne_zero (by rw [← hy, h, map_zero])
  have hxy : x + y = 1 := (algebraMap K M).injective (by
    rw [map_add, hx, hy, ← add_pow_expChar_pow, hab, one_pow, map_one])
  have hpm : ((p ^ m : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (expChar_ne_zero M p))
  have key (c : Mˣ) (z : K) (hz0 : z ≠ 0) (hz : algebraMap K M z = (c : M) ^ p ^ m) :
      (VOf.perfectClosureSatLinearEquiv K M p H).symm (cls _ (.ofMul c)) =
        ((p ^ m : ℕ) : ℚ)⁻¹ • cls H (.ofMul (Units.mk0 z hz0)) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, VOf.perfectClosureSatLinearEquiv_apply,
      mapRingHom_cls,
      show Units.map (algebraMap K M : K →* M) (Units.mk0 z hz0) = c ^ p ^ m from
        Units.ext (by simp [hz]),
      cls_pow, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hpm, one_smul]
  rw [key a x hx0 hx, key b y hy0 hy, map_smul, map_smul, smul_mul_smul_comm,
    ι_mul_ι_eq_zero _ (by simpa using hxy), smul_zero]

/-- The inverse `MilnorKQ (satImage _ H) → MilnorKQ H` of the map induced by the inclusion. -/
noncomputable def ofPerfectClosureSat :
    MilnorKQ (satImage (algebraMap K M) H) →ₐ[ℚ] MilnorKQ H :=
  lift (ι H ∘ₗ (VOf.perfectClosureSatLinearEquiv K M p H).symm.toLinearMap)
    (ι_perfectClosureSatEquiv_symm_mul_eq_zero K M p H)

theorem ofPerfectClosureSat_ι (w : VOf (satImage (algebraMap K M) H)) :
    ofPerfectClosureSat K M p H (ι _ w) =
      ι H ((VOf.perfectClosureSatLinearEquiv K M p H).symm w) := by
  simp [ofPerfectClosureSat]

/-- `MilnorKQ H ≅ MilnorKQ (satImage _ H)` for a `p`-radical extension `M / K` (for instance a
perfect closure), induced by the inclusion (generalization of `MilnorKQ.perfectClosureEquiv`,
Blueprint Sections 1.2 and 7.4, to an arbitrary subgroup `H`; used in Blueprint Theorem 11.13). -/
noncomputable def perfectClosureSatEquiv :
    MilnorKQ H ≃ₐ[ℚ] MilnorKQ (satImage (algebraMap K M) H) :=
  AlgEquiv.ofAlgHom (map (algebraMap K M) (le_comap_satImage _ H)) (ofPerfectClosureSat K M p H)
    (algHom_ext <| LinearMap.ext fun w ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        ofPerfectClosureSat_ι, map_ι, AlgHom.id_apply]
      rw [← VOf.perfectClosureSatLinearEquiv_apply K M p H, LinearEquiv.apply_symm_apply])
    (algHom_ext <| LinearMap.ext fun v ↦ by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply,
        ofPerfectClosureSat_ι, map_ι, AlgHom.id_apply]
      rw [← VOf.perfectClosureSatLinearEquiv_apply K M p H, LinearEquiv.symm_apply_apply])

theorem perfectClosureSatEquiv_toAlgHom :
    (perfectClosureSatEquiv K M p H).toAlgHom = map (algebraMap K M) (le_comap_satImage _ H) :=
  rfl

theorem isGraded_perfectClosureSatEquiv : IsGraded (perfectClosureSatEquiv K M p H).toAlgHom :=
  isGraded_map _ _

theorem isGraded_perfectClosureSatEquiv_symm :
    IsGraded (perfectClosureSatEquiv K M p H).symm.toAlgHom :=
  isGraded_of_apply_ι (ofPerfectClosureSat_ι K M p H)

end MilnorKQ

end PerfectClosure

section Constants

variable {K : Type*} [Field K] (k : Subfield K) (M : Type*) [Field M] [Algebra K M] (p : ℕ)
  [ExpChar M p]

/-- If `H ≤ kˣ` with `k` relatively algebraically closed in `K`, and `M` is a perfect closure of
`K`, then `satImage _ H ≤ (k^i)ˣ`, `k^i = perfectClosureIn k M p`. -/
theorem satImage_le_constUnits_perfectClosureIn [PerfectRing M p]
    [IsPerfectClosure (algebraMap K M) p] (hk : ∀ x : K, IsAlgebraic k x → x ∈ k)
    {H : Subgroup Kˣ} (hH : H ≤ constUnits k K) :
    satImage (algebraMap K M) H ≤ constUnits (perfectClosureIn k M p) M := by
  intro y ⟨n, hn, h, hh, hhy⟩
  rw [mem_constUnits_subfield]
  refine perfectClosureIn_isRelAlgClosed k M p hk _ (IsAlgebraic.of_pow hn ?_)
  have hmem : (y : M) ^ n ∈ perfectClosureIn k M p := by
    rw [← Units.val_pow_eq_pow_val, ← hhy, Units.coe_map, MonoidHom.coe_ofClass]
    exact algebraMap_mem_perfectClosureIn k M p (mem_constUnits_subfield.1 (hH hh))
  exact isAlgebraic_algebraMap (⟨_, hmem⟩ : perfectClosureIn k M p)

-- TODO(move): belongs to `Foundations/PerfectClosure.lean`.
/-- An element of `K` transcendental over `k` is not in `k^i`. -/
theorem algebraMap_notMem_perfectClosureIn {x : K} (hx : Transcendental k x) :
    algebraMap K M x ∉ perfectClosureIn k M p := by
  rintro ⟨n, hn⟩
  obtain ⟨c, hc, hcx⟩ := Subfield.mem_map.1 hn
  rw [← map_pow] at hcx
  have hc' : c = x ^ p ^ n := (algebraMap K M).injective hcx
  refine hx (IsAlgebraic.of_pow (expChar_pow_pos M p n) ?_)
  rw [← hc']
  exact isAlgebraic_algebraMap (⟨c, hc⟩ : k)

end Constants

end MilnorAlgDep
