module

public import MilnorAlgDep.Milnor.General.TheoremD
public import MilnorAlgDep.Milnor.Integral.Relative.TheoremD

/-!
# Integral Milnor rings modulo an arbitrary subgroup of constants

Integral form of the generalized Theorem D (`MilnorAlgDep.Milnor.General.TheoremD`), for the
integral Milnor rings `K^M_*(K/H) = MilnorKRel H` relative to a subgroup `H` of constants
(Blueprint Theorem 11.14). See `notes/general-constants.md`, Theorem G3.

Let `K`, `L`, `k`, `l`, `H ≤ kˣ`, `H' ≤ lˣ` be as in `theoremD_general`, and let
`φ : K^M_*(K/H) ≃ K^M_*(L/H')` be a graded ring isomorphism. Assume

* (ND) for every prime `ℓ` different from the characteristic of `L`, `Lˣ/sat(H')` is not
  `ℓ`-divisible, meaning there is a `y : Lˣ` with `∀ z : Lˣ, [y] ≠ ℓ • [z]` in `VOf H'`;
* (P) for each saturated subgroup, every element is a `p`-th power in the ambient field, where
  `p` is the exponential characteristic of that field. On each side this is automatic in
  characteristic zero, for the group of roots of unity, or when the relatively algebraically
  closed constant field is perfect.

Then there are a field isomorphism `τ₀ : K ≃ L` with `τ₀⁻¹(sat H') = sat H` and a sign `ε` such
that `φ {x} = {u_x · τ₀(x) ^ ε}` with `u_x ∈ sat(H')` (`integralTheorem_general`); if `H'` is
saturated, `φ = τ₀_*` or `φ = (-1)^deg ∘ τ₀_*` (`integralTheorem_general_of_saturated`). This
contains `MilnorKRel.integralTheoremD` (`integralTheoremD_of_general`, every characteristic) and
`MilnorKRel.integralTheoremB` (`integralTheoremB_of_general`, characteristic `0`). In
characteristic `p`, `integralTheoremB_of_perfect` treats perfect relatively algebraically closed
subfields `k ⊆ K` and `l ⊆ L`, with two algebraically independent elements over the respective
subfield in each of `K` and `L` and (ND) for `Lˣ/lˣ` at every prime `ℓ ≠ p`.

## Proof

The rationalization of `φ` is a graded isomorphism `MilnorKQ H ≅ MilnorKQ H'`; `theoremD_general`
gives `τ : K^i ≅ L^i` and `r` with `[ψ x] = r [τ x]` in `VOf (sat H'^i)`, where `ψ x ∈ Lˣ` is a
representative of `φ₁ [x]`. Then the steps of Theorem Z2 (`MilnorAlgDep.Milnor.Integral.Sharp`)
with `VOf ⊥` replaced by `VOf (sat H'^i)` (`GeneralIntegral.RelSub` and its lemmas): `r A ⊆ A`
and `r⁻¹ A ⊆ A` for the image `A` of `(L^i)ˣ`. With `p` the common exponential characteristic,
(ND) forces `r = ±p^m`; after a Frobenius twist,
`[ψ x] = ε [τ x]`. The last step, that `τ` maps `K` onto `L`, needs that the elements of `L^i`
with a power in `H'` lie in `L` (for `H' = μ(L)` these are the roots of unity of `L^i`); this is
what (P) gives (`exists_units_map_eq_of_mem_satImage`).

Without (P) the argument breaks down at this point: in characteristic `p` with `H' = lˣ` and `l`
imperfect, `τ(x) ^ ε = ψ(x) / u_x` with `u_x ∈ (l^i)ˣ`, and `u_x` need not lie in `L`.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf MilnorKQ

/-! ### Auxiliary lemmas -/

section Aux

variable {L : Type*} [Field L]

/-- If `m • [y] = ℓ • [w]` in `VOf H` with `m`, `ℓ` coprime, then `[y] = ℓ • [z]` for some `z`
(generalization of `exists_isOfFinOrder_div_pow_of_nsmul_eq`). -/
theorem exists_cls_eq_nsmul_of_nsmul_eq {H : Subgroup Lˣ} {m ℓ : ℕ} (hcop : Nat.Coprime m ℓ)
    {y w : Lˣ} (h : m • cls H (.ofMul y) = ℓ • cls H (.ofMul w)) :
    ∃ z : Lˣ, cls H (.ofMul y) = ℓ • cls H (.ofMul z) := by
  have hg := Nat.gcd_eq_gcd_ab m ℓ
  rw [hcop.gcd_eq_one, Nat.cast_one] at hg
  have hg' : (1 : ℚ) = m * (Nat.gcdA m ℓ : ℚ) + ℓ * (Nat.gcdB m ℓ : ℚ) := by exact_mod_cast hg
  refine ⟨w ^ Nat.gcdA m ℓ * y ^ Nat.gcdB m ℓ, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
  rw [cls_mul, cls_zpow, cls_zpow, ← Nat.cast_smul_eq_nsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ,
    ← Int.cast_smul_eq_zsmul ℚ]
  linear_combination (norm := module) (Nat.gcdA m ℓ : ℚ) • h + hg' • cls H (.ofMul y)

/-- In a perfect field, the image of `Lˣ` in `VOf H` is `p`-divisible:
`p ^ j • [y] = [Frob^j y]` (generalization of `zpow_smul_cls_mem_range`). -/
theorem zpow_smul_cls_mem_range' [PerfectField L] (H : Subgroup Lˣ) (j : ℤ) (y : Lˣ) :
    ((ringExpChar L : ℚ) ^ j) • cls H (.ofMul y) ∈ (cls H).range :=
  ⟨_, cls_frobeniusEquiv_zpow H j y⟩

/-- If `g ∈ sat H` and every element of `sat H` is a `p`-th power, then `g` is a `p ^ e`-th power
of an element of `sat H`, for every `e`. -/
theorem exists_pow_pow_eq_of_mem_sat {H : Subgroup Lˣ} {p : ℕ}
    (hP : ∀ y ∈ Subgroup.sat H, ∃ z : Lˣ, z ^ p = y) (hp : 0 < p) (e : ℕ) {g : Lˣ}
    (hg : g ∈ Subgroup.sat H) : ∃ z ∈ Subgroup.sat H, z ^ p ^ e = g := by
  induction e generalizing g with
  | zero => exact ⟨g, hg, by rw [pow_zero, pow_one]⟩
  | succ e ih =>
    obtain ⟨z, hz, hzg⟩ := ih hg
    obtain ⟨w, hw⟩ := hP z hz
    refine ⟨w, Subgroup.mem_sat_of_pow_mem hp (hw ▸ hz), ?_⟩
    rw [pow_succ', pow_mul, hw, hzg]

end Aux

section PerfectClosure

variable (L Li : Type*) [Field L] [Field Li] [Algebra L Li] (p : ℕ) [ExpChar Li p]
  [IsPRadical (algebraMap L Li) p]

/-- Under (P) (every element of `sat H'` is a `p`-th power in `L`), every unit of a `p`-radical
extension `L^i` with a positive power in `H'` lies in `L` (generalization of
`exists_units_map_eq_of_isOfFinOrder`, the case `H' = μ(L)`). -/
theorem exists_units_map_eq_of_mem_satImage {H' : Subgroup Lˣ}
    (hP : ∀ y ∈ Subgroup.sat H', ∃ z : Lˣ, z ^ p = y) {u : Liˣ}
    (hu : u ∈ satImage (algebraMap L Li) H') :
    ∃ z : Lˣ, Units.map (algebraMap L Li : L →* Li) z = u := by
  obtain ⟨n, hn, h, hh, hhu⟩ := hu
  obtain ⟨f, x, hx⟩ := IsPRadical.pow_mem (algebraMap L Li) p (u : Li)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact pow_ne_zero _ u.ne_zero hx.symm
  have hxu : Units.map (algebraMap L Li : L →* Li) (Units.mk0 x hx0) = u ^ p ^ f :=
    Units.ext (by simp [hx])
  obtain _ | ⟨hp⟩ := ‹ExpChar Li p›
  · exact ⟨Units.mk0 x hx0, by rw [hxu, one_pow, pow_one]⟩
  -- `n = p ^ e * m` with `p ∤ m`
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  obtain ⟨z, -, hz⟩ := exists_pow_pow_eq_of_mem_sat hP hp.pos e (Subgroup.le_sat _ hh)
  -- `u ^ m` lies in `L`, since `(u ^ m) ^ p ^ e = h = z ^ p ^ e`
  have hum : Units.map (algebraMap L Li : L →* Li) z = u ^ m := by
    ext
    apply iterateFrobenius_inj Li p e
    rw [iterateFrobenius_def, iterateFrobenius_def, Units.coe_map, MonoidHom.coe_ofClass,
      ← map_pow, ← Units.val_pow_eq_pow_val, hz, ← Units.val_pow_eq_pow_val, ← pow_mul,
      mul_comm, ← hhu]
    rfl
  -- `m` and `p ^ f` are coprime
  have hcop : Nat.Coprime m (p ^ f) :=
    Nat.Coprime.pow_right f (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm))
  have hg := Nat.gcd_eq_gcd_ab m (p ^ f)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hg
  refine ⟨z ^ Nat.gcdA m (p ^ f) * Units.mk0 x hx0 ^ Nat.gcdB m (p ^ f), ?_⟩
  rw [map_mul, map_zpow, map_zpow, hum, hxu, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add, show (m : ℤ) * Nat.gcdA m (p ^ f) + ((p ^ f : ℕ) : ℤ) *
      Nat.gcdB m (p ^ f) = 1 from hg.symm, zpow_one]

include p in
/-- Step 3 of Theorem Z2, generalized: if the image of `(L^i)ˣ` in `VOf (sat H'^i)` is
`ℓ`-divisible for a prime `ℓ ≠ p`, then `Lˣ/sat(H')` is `ℓ`-divisible. -/
theorem exists_cls_eq_nsmul_of_divisible (H' : Subgroup Lˣ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓL : (ℓ : L) ≠ 0)
    (hA : ∀ a ∈ (cls (satImage (algebraMap L Li) H')).range,
      (ℓ : ℚ)⁻¹ • a ∈ (cls (satImage (algebraMap L Li) H')).range) (y : Lˣ) :
    ∃ z : Lˣ, cls H' (.ofMul y) = ℓ • cls H' (.ofMul z) := by
  obtain ⟨w, hw⟩ := hA _ ⟨.ofMul (Units.map (algebraMap L Li : L →* Li) y), rfl⟩
  obtain ⟨k, x, hx⟩ := IsPRadical.pow_mem (algebraMap L Li) p (w.toMul : Li)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact pow_ne_zero _ w.toMul.ne_zero hx.symm
  have hw₀ : Units.map (algebraMap L Li : L →* Li) (Units.mk0 x hx0) = w.toMul ^ p ^ k :=
    Units.ext (by simp [hx])
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have hrel : (p ^ k) • cls H' (.ofMul y) = ℓ • cls H' (.ofMul (Units.mk0 x hx0)) := by
    apply (VOf.mapRingHom_algebraMap_satImage_bijective L Li p H').1
    rw [map_nsmul, map_nsmul, mapRingHom_cls, mapRingHom_cls, hw₀, cls_pow,
      show Additive.ofMul w.toMul = w from rfl, hw, smul_comm ℓ (p ^ k),
      ← Nat.cast_smul_eq_nsmul ℚ ℓ, smul_inv_smul₀ hℓ0]
  have hℓLi : (ℓ : Li) ≠ 0 := by
    rw [← map_natCast (algebraMap L Li)]
    exact (map_ne_zero _).2 hℓL
  have hcop : Nat.Coprime (p ^ k) ℓ := by
    obtain _ | ⟨hp⟩ := ‹ExpChar Li p›
    · rw [one_pow]
      exact Nat.coprime_one_left ℓ
    · refine Nat.Coprime.pow_left k ((Nat.coprime_primes hp hℓ).2 fun hpℓ ↦ hℓLi ?_)
      rw [← hpℓ]
      exact CharP.cast_eq_zero Li p
  exact exists_cls_eq_nsmul_of_nsmul_eq hcop hrel

end PerfectClosure

namespace GeneralIntegral

/-! ### The steps of Theorem Z2 modulo a subgroup

Throughout, `ψ : Kˣ → Lˣ` is a map (a choice of representatives of an isomorphism
`Kˣ/H ≅ Lˣ/H'`), `τ : K^i ≅ L^i` an isomorphism of `p`-radical extensions (`L^i` perfect) and
`[ψ x] = r [τ x]` in `VOf (sat H'^i)` for all `x` (`RelSub`). These are the lemmas
`IntegralSharp.*_of_relFun` with `VOf ⊥` replaced by `VOf (sat H'^i)`. -/

variable {K L Ki Li : Type*} [Field K] [Field L] [Field Ki] [Field Li] [Algebra K Ki]
  [Algebra L Li] {p : ℕ} [ExpChar Ki p] [ExpChar Li p] [PerfectRing Li p]
  [IsPRadical (algebraMap K Ki) p] [IsPRadical (algebraMap L Li) p]
  {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

variable (H') in
/-- The relation `[ψ x] = r [τ x]` in `VOf (sat H'^i)`, for all `x ∈ Kˣ`. -/
def RelSub (ψ : Kˣ → Lˣ) (τ : Ki ≃+* Li) (r : ℚ) : Prop :=
  ∀ x : Kˣ, cls (satImage (algebraMap L Li) H')
      (.ofMul (Units.map (algebraMap L Li : L →* Li) (ψ x))) =
    r • cls (satImage (algebraMap L Li) H') (.ofMul (Units.map ((τ : Ki →+* Li) : Ki →* Li)
      (Units.map (algebraMap K Ki : K →* Ki) x)))

variable {ψ : Kˣ → Lˣ} {τ : Ki ≃+* Li} {r : ℚ}

omit [ExpChar Ki p] [IsPRadical (algebraMap L Li) p] in
include p in
/-- Step 1: `r A ⊆ A`, where `A` is the image of `(L^i)ˣ` in `VOf (sat H'^i)`. -/
theorem smul_mem_range (h : RelSub H' ψ τ r) :
    ∀ a ∈ (cls (satImage (algebraMap L Li) H')).range,
      r • a ∈ (cls (satImage (algebraMap L Li) H')).range := by
  have : PerfectField Li := PerfectRing.toPerfectField Li p
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, x, hx⟩ := IsPRadical.pow_mem (algebraMap K Ki) p
    ((Units.map ((τ.symm : Li →+* Ki) : Li →* Ki) y.toMul : Kiˣ) : Ki)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact pow_ne_zero _ (Units.ne_zero _) hx.symm
  have h1 : Units.map ((τ : Ki →+* Li) : Ki →* Li)
      (Units.map (algebraMap K Ki : K →* Ki) (Units.mk0 x hx0)) = y.toMul ^ p ^ k :=
    Units.ext (by simp [hx])
  have h2 := h (Units.mk0 x hx0)
  rw [h1, cls_pow, show Additive.ofMul y.toMul = y from rfl] at h2
  have hp : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (expChar_ne_zero Li p))
  have key : r • cls (satImage (algebraMap L Li) H') y = ((ringExpChar Li : ℚ) ^ (-(k : ℤ))) •
      cls (satImage (algebraMap L Li) H')
        (.ofMul (Units.map (algebraMap L Li : L →* Li) (ψ (Units.mk0 x hx0)))) := by
    rw [h2, ringExpChar.eq Li p, ← Nat.cast_smul_eq_nsmul ℚ, smul_comm r, smul_smul, zpow_neg,
      zpow_natCast, ← Nat.cast_pow, inv_mul_cancel₀ hp, one_smul]
  rw [key]
  exact zpow_smul_cls_mem_range' _ _ _

omit [ExpChar Ki p] [IsPRadical (algebraMap K Ki) p] in
include p in
/-- Step 1: `r⁻¹ A ⊆ A`, for `ψ` surjective modulo `H'`. -/
theorem inv_smul_mem_range (h : RelSub H' ψ τ r)
    (hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls H' (.ofMul (ψ x)) = cls H' (.ofMul y)) (hr : r ≠ 0) :
    ∀ a ∈ (cls (satImage (algebraMap L Li) H')).range,
      r⁻¹ • a ∈ (cls (satImage (algebraMap L Li) H')).range := by
  have : PerfectField Li := PerfectRing.toPerfectField Li p
  rintro _ ⟨y, rfl⟩
  obtain ⟨k, y₀, hy₀⟩ := IsPRadical.pow_mem (algebraMap L Li) p (y.toMul : Li)
  have hy0 : y₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hy₀
    exact pow_ne_zero _ (Units.ne_zero _) hy₀.symm
  obtain ⟨x, hx⟩ := hψ (Units.mk0 y₀ hy0)
  have hy₀' : Units.map (algebraMap L Li : L →* Li) (Units.mk0 y₀ hy0) = y.toMul ^ p ^ k :=
    Units.ext (by simp [hy₀])
  have h1 : cls (satImage (algebraMap L Li) H')
      (.ofMul (Units.map (algebraMap L Li : L →* Li) (ψ x))) =
      (p ^ k) • cls (satImage (algebraMap L Li) H') y := by
    have h1' := congrArg (VOf.mapRingHom (algebraMap L Li) (le_comap_satImage _ H')) hx
    rw [mapRingHom_cls, mapRingHom_cls, hy₀', cls_pow] at h1'
    exact h1'
  have h2 := h x
  rw [h1] at h2
  have hp : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (expChar_ne_zero Li p))
  have key : r⁻¹ • cls (satImage (algebraMap L Li) H') y =
      ((ringExpChar Li : ℚ) ^ (-(k : ℤ))) • cls (satImage (algebraMap L Li) H')
        (.ofMul (Units.map ((τ : Ki →+* Li) : Ki →* Li)
          (Units.map (algebraMap K Ki : K →* Ki) x))) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ] at h2
    rw [ringExpChar.eq Li p, zpow_neg, zpow_natCast, ← Nat.cast_pow, ← inv_smul_smul₀ hr
      (cls _ (.ofMul (Units.map _ _))), ← h2, smul_smul, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hp, one_mul]
  rw [key]
  exact zpow_smul_cls_mem_range' _ _ _

include p in
/-- Step 4: under (ND) for `Lˣ/sat(H')`, the scalar is `r = ± p ^ m`. -/
theorem exists_eq_sign_mul_zpow (h : RelSub H' ψ τ r)
    (hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls H' (.ofMul (ψ x)) = cls H' (.ofMul y)) (hr : r ≠ 0)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 →
      ∃ y : Lˣ, ∀ z : Lˣ, cls H' (.ofMul y) ≠ ℓ • cls H' (.ofMul z)) :
    ∃ (ε : ℤˣ) (m : ℤ), r = (ε : ℚ) * (p : ℚ) ^ m := by
  set A := (cls (satImage (algebraMap L Li) H')).range
  have hpow : ∀ d : ℕ, d ≠ 0 → (∀ a ∈ A, (d : ℚ)⁻¹ • a ∈ A) → ∃ e : ℕ, d = p ^ e := by
    intro d hd0 hdA
    have hprime : ∀ {ℓ : ℕ}, ℓ.Prime → ℓ ∣ d → ℓ = p := by
      intro ℓ hℓ hℓd
      by_contra hne
      have hℓL : (ℓ : L) ≠ 0 := by
        intro h0
        have h0' : (ℓ : Li) = 0 := by rw [← map_natCast (algebraMap L Li), h0, map_zero]
        obtain _ | ⟨hp⟩ := ‹ExpChar Li p›
        · exact hℓ.ne_zero (Nat.cast_eq_zero.1 h0')
        · exact hne ((Nat.prime_dvd_prime_iff_eq hp hℓ).1
            ((CharP.cast_eq_zero_iff Li p ℓ).1 h0')).symm
      obtain ⟨y, hy⟩ := hND ℓ hℓ hℓL
      obtain ⟨z, hz⟩ := exists_cls_eq_nsmul_of_divisible L Li p H' hℓ hℓL
        (fun a ha ↦ AddSubgroup.inv_smul_mem_of_dvd hdA hd0 hℓd ha) y
      exact hy z hz
    obtain _ | ⟨hp⟩ := ‹ExpChar Li p›
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      exact Nat.eq_one_iff_not_exists_prime_dvd.2 fun ℓ hℓ hℓd ↦ hℓ.ne_one (hprime hℓ hℓd)
    · exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hd0 hprime⟩
  obtain ⟨a, ha⟩ := hpow r.den r.den_nz fun _ ↦
    AddSubgroup.inv_den_smul_mem (smul_mem_range (p := p) h)
  obtain ⟨b, hb⟩ := hpow r.num.natAbs (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) fun _ hx ↦ by
    have := AddSubgroup.inv_den_smul_mem (inv_smul_mem_range (p := p) h hψ hr) hx
    rwa [Rat.den_inv_of_ne_zero hr] at this
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (expChar_ne_zero Li p)
  have hr' : r = (r.num : ℚ) / ((p : ℚ) ^ a) := by
    rw [← Nat.cast_pow, ← ha, Rat.num_div_den]
  rcases Int.natAbs_eq r.num with hnum | hnum
  · refine ⟨1, (b : ℤ) - a, ?_⟩
    rw [hr', hnum, hb, zpow_sub₀ hp0, zpow_natCast, zpow_natCast, Units.val_one, Int.cast_one,
      one_mul]
    push_cast
    rfl
  · refine ⟨-1, (b : ℤ) - a, ?_⟩
    rw [hr', hnum, hb, zpow_sub₀ hp0, zpow_natCast, zpow_natCast, Units.val_neg, Units.val_one]
    push_cast
    ring

omit [ExpChar Ki p] [IsPRadical (algebraMap K Ki) p] [IsPRadical (algebraMap L Li) p] in
include p in
/-- Step 4: if `r = ε p ^ m`, a Frobenius twist of `τ` gives `[ψ x] = ε [τ' x]`. -/
theorem exists_relSub_sign (h : RelSub H' ψ τ r) {ε : ℤˣ} {m : ℤ}
    (hr : r = (ε : ℚ) * (p : ℚ) ^ m) : ∃ τ' : Ki ≃+* Li, RelSub H' ψ τ' (ε : ℚ) := by
  have : PerfectField Li := PerfectRing.toPerfectField Li p
  refine ⟨τ.trans (frobeniusEquiv Li (ringExpChar Li) ^ m), fun x ↦ ?_⟩
  have hcomp : Units.map (((τ.trans (frobeniusEquiv Li (ringExpChar Li) ^ m) : Ki ≃+* Li) :
      Ki →+* Li) : Ki →* Li) (Units.map (algebraMap K Ki : K →* Ki) x) =
      Units.map (((frobeniusEquiv Li (ringExpChar Li) ^ m : Li ≃+* Li) : Li →+* Li) : Li →* Li)
        (Units.map ((τ : Ki →+* Li) : Ki →* Li) (Units.map (algebraMap K Ki : K →* Ki) x)) :=
    Units.ext rfl
  rw [h x, hcomp, cls_frobeniusEquiv_zpow, smul_smul, ringExpChar.eq Li p, hr]

omit [PerfectRing Li p] in
include p in
/-- Step 6, generalized: if `[ψ x] = ε [τ x]` in `VOf (sat H'^i)` for all `x`, `ψ` is bijective
modulo `H`, `H'`, and the elements of `K^i`, `L^i` with a power in `H`, `H'` lie in `K`, `L`, then
`τ` restricts to an isomorphism `τ₀ : K ≅ L`, and `ψ x / τ₀ x ^ ε ∈ sat H'` for all `x`. -/
theorem exists_restrict {ε : ℤˣ} (h : RelSub H' ψ τ (ε : ℚ))
    (hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls H' (.ofMul (ψ x)) = cls H' (.ofMul y))
    (hψinj : ∀ x : Kˣ, cls H' (.ofMul (ψ x)) = 0 → cls H (.ofMul x) = 0)
    (hPK : ∀ u ∈ satImage (algebraMap K Ki) H,
      ∃ z : Kˣ, Units.map (algebraMap K Ki : K →* Ki) z = u)
    (hPL : ∀ u ∈ satImage (algebraMap L Li) H',
      ∃ z : Lˣ, Units.map (algebraMap L Li : L →* Li) z = u) :
    ∃ τ₀ : K ≃+* L, (∀ x : K, τ (algebraMap K Ki x) = algebraMap L Li (τ₀ x)) ∧
      ∀ x, ψ x / Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ) ∈ Subgroup.sat H' := by
  set G' := satImage (algebraMap L Li) H'
  set jL : Lˣ →* Liˣ := Units.map (algebraMap L Li : L →* Li)
  set jK : Kˣ →* Kiˣ := Units.map (algebraMap K Ki : K →* Ki)
  set τu : Kiˣ →* Liˣ := Units.map ((τ : Ki →+* Li) : Ki →* Li)
  -- `u x = [ψ x] / τ(x) ^ ε` lies in `sat H'^i`
  set u : Kˣ → Liˣ := fun x ↦ jL (ψ x) / τu (jK x) ^ (ε : ℤ)
  have hu : ∀ x, u x ∈ G' := by
    intro x
    have h0 : cls G' (.ofMul (u x)) = 0 := by
      simp only [u, cls_div, cls_zpow]
      rw [h x, ← Int.cast_smul_eq_zsmul ℚ, sub_self]
    obtain ⟨n, hn, hmem⟩ := (cls_eq_zero_iff _).1 h0
    exact mem_satImage_of_pow_mem hn hmem
  choose z hz using fun x ↦ hPL _ (hu x)
  -- so `τ x = (ψ x / z x) ^ ε` lies in `L`
  have hv : ∀ x, jL ((ψ x / z x) ^ (ε : ℤ)) = τu (jK x) := by
    intro x
    rw [map_zpow, map_div, hz x, div_div_cancel, ← zpow_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, zpow_one]
  have hmem : ∀ x : K, τ (algebraMap K Ki x) ∈ (algebraMap L Li).range := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨0, by simp⟩
    · exact ⟨_, congrArg Units.val (hv (Units.mk0 x hx))⟩
  -- the restriction `τ₀ : K → L`
  let e : L ≃+* (algebraMap L Li).range := RingEquiv.ofBijective (algebraMap L Li).rangeRestrict
    ⟨fun a b hab ↦ (algebraMap L Li).injective (congrArg Subtype.val hab),
      (algebraMap L Li).rangeRestrict_surjective⟩
  let τ₀ : K →+* L :=
    e.symm.toRingHom.comp (((τ : Ki →+* Li).comp (algebraMap K Ki)).codRestrict _ hmem)
  have hτ₀ : ∀ x, algebraMap L Li (τ₀ x) = τ (algebraMap K Ki x) := fun x ↦
    congrArg Subtype.val (e.apply_symm_apply _)
  have hτ₀u : ∀ x, jL (Units.map (τ₀ : K →* L) x) = τu (jK x) := fun x ↦ Units.ext (hτ₀ x)
  -- `τ⁻¹` maps `sat H'^i` into `sat H^i`
  have hτinv : ∀ w ∈ G', Units.map ((τ.symm : Li →+* Ki) : Li →* Ki) w ∈
      satImage (algebraMap K Ki) H := by
    intro w hw
    set v := Units.map ((τ.symm : Li →+* Ki) : Li →* Ki) w
    obtain ⟨k, x', hx'⟩ := IsPRadical.pow_mem (algebraMap K Ki) p (v : Ki)
    have hx'0 : x' ≠ 0 := by
      rintro rfl
      rw [map_zero] at hx'
      exact pow_ne_zero _ v.ne_zero hx'.symm
    have hjx : jK (Units.mk0 x' hx'0) = v ^ p ^ k := Units.ext (by simp [jK, hx'])
    have hτv : τu (v ^ p ^ k) = w ^ p ^ k := by
      rw [map_pow]
      congr 1
      exact Units.ext (τ.apply_symm_apply _)
    have h0 : cls G' (.ofMul (jL (ψ (Units.mk0 x' hx'0)))) = 0 := by
      rw [h, hjx, hτv, cls_pow, (cls_eq_zero_iff _).2 ⟨1, one_pos, by rwa [pow_one]⟩,
        smul_zero, smul_zero]
    have h1 : cls H' (.ofMul (ψ (Units.mk0 x' hx'0))) = 0 := by
      apply (VOf.mapRingHom_algebraMap_satImage_bijective L Li p H').1
      rw [mapRingHom_cls, map_zero]
      exact h0
    obtain ⟨n, hn, hxn⟩ := (cls_eq_zero_iff _).1 (hψinj _ h1)
    have hvn : (v ^ p ^ k) ^ n ∈ satImage (algebraMap K Ki) H := by
      rw [← hjx, ← map_pow]
      exact le_comap_satImage _ H hxn
    exact mem_satImage_of_pow_mem (expChar_pow_pos Ki p k) (mem_satImage_of_pow_mem hn hvn)
  -- `τ₀` is surjective
  have hsurj : Function.Surjective τ₀ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, map_zero _⟩
    obtain ⟨x, hx⟩ := hψ (Units.mk0 y hy)
    have hq : ψ x / Units.mk0 y hy ∈ Subgroup.sat H' := by
      rw [← cls_eq_zero_iff_mem_sat, cls_div, hx, sub_self]
    set w : Liˣ := u x / jL (ψ x / Units.mk0 y hy)
    have hw : w ∈ G' := G'.div_mem (hu x) (by
      obtain ⟨n, hn, hqn⟩ := hq
      exact ⟨n, hn, by rw [← map_pow]; exact Subgroup.mem_map_of_mem _ hqn⟩)
    obtain ⟨η, hη⟩ := hPK _ (hτinv w hw)
    refine ⟨((η * x ^ (ε : ℤ) : Kˣ) : K), (algebraMap L Li).injective ?_⟩
    have key : jL (Units.map (τ₀ : K →* L) (η * x ^ (ε : ℤ))) = jL (Units.mk0 y hy) := by
      rw [hτ₀u, map_mul, map_mul, hη, map_zpow, map_zpow]
      have hτη : τu (Units.map ((τ.symm : Li →+* Ki) : Li →* Ki) w) = w :=
        Units.ext (τ.apply_symm_apply _)
      rw [hτη]
      simp only [w, u, map_div]
      rw [div_div_div_cancel_left, div_mul_cancel]
    exact congrArg Units.val key
  let τ₀e : K ≃+* L := RingEquiv.ofBijective τ₀ ⟨τ₀.injective, hsurj⟩
  have hτ₀e : ∀ x, jL (Units.map ((τ₀e : K →+* L) : K →* L) x) = τu (jK x) := hτ₀u
  refine ⟨τ₀e, fun x ↦ (hτ₀ x).symm, fun x ↦
    exists_pow_mem_of_map_mem_satImage (f := algebraMap L Li) ?_⟩
  change jL _ ∈ G'
  rw [map_div, map_zpow, hτ₀e]
  exact hu x

end GeneralIntegral

/-! ### The theorem -/

namespace MilnorKRel

variable {K L : Type*} [Field K] [Field L]

/-- **Integral Milnor rings modulo an arbitrary subgroup of constants** (integral form of the
generalized Theorem D, `theoremD_general`; generalizes `MilnorKRel.integralTheoremB` and
`MilnorKRel.integralTheoremD`; Blueprint Theorem 11.14).

Let `K`, `L` be fields, `k ⊆ K` and `l ⊆ L` relatively algebraically closed subfields such that
`K` (resp. `L`) contains two elements algebraically independent over `k` (resp. `l`), and let
`H ≤ kˣ`, `H' ≤ lˣ` be subgroups. Assume

* (ND) for every prime `ℓ` different from the characteristic of `L`, `Lˣ/sat(H')` is not
  `ℓ`-divisible, meaning there is a `y : Lˣ` with `∀ z : Lˣ, [y] ≠ ℓ • [z]` in
  `VOf H' = (Lˣ/H') ⊗ ℚ`;
* (P) every element of `Kˣ` (resp. `Lˣ`) with a positive power in `H` (resp. `H'`) has a root
  in its respective field of degree the exponential characteristic of that field. This is
  automatic in characteristic zero.

Then for every graded ring isomorphism `φ : K^M_*(K/H) ≃ K^M_*(L/H')` of integral Milnor rings
there are a field isomorphism `τ₀ : K ≃ L` with `τ₀⁻¹(sat H') = sat H` and a sign `ε = ±1` such
that `φ {x} = {u_x · τ₀(x) ^ ε}` for all `x ∈ Kˣ`, with `u_x ∈ sat(H')`: in degree one, `φ` is
`τ₀^ε` up to `sat(H')/H'`. -/
theorem integralTheorem_general
    (k : Subfield K) (hk : ∀ x : K, IsAlgebraic k x → x ∈ k)
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent k x) (H : Subgroup Kˣ) (hH : H ≤ constUnits k K)
    (l : Subfield L) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (hL : ∃ y : Fin 2 → L, AlgebraicIndependent l y) (H' : Subgroup Lˣ)
    (hH' : H' ≤ constUnits l L)
    (hPK : ∀ x ∈ Subgroup.sat H, ∃ z : Kˣ, z ^ ringExpChar K = x)
    (hPL : ∀ y ∈ Subgroup.sat H', ∃ z : Lˣ, z ^ ringExpChar L = y)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 →
      ∃ y : Lˣ, ∀ z : Lˣ, cls H' (.ofMul y) ≠ ℓ • cls H' (.ofMul z))
    (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded (φ : MilnorKRel H →+* MilnorKRel H')) :
    ∃ (τ₀ : K ≃+* L) (ε : ℤˣ),
      (Subgroup.sat H').comap (Units.map ((τ₀ : K →+* L) : K →* L)) = Subgroup.sat H ∧
      ∀ x : Kˣ, ∃ u ∈ Subgroup.sat H', φ (ι H (.ofMul (x : Kˣ ⧸ H))) =
        ι H' (.ofMul ((u * Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ) : Lˣ) : Lˣ ⧸ H')) := by
  -- Step 1: the rationalization `Φ` and the representatives `ψ x` of `φ₁ [x]`
  set Φ := ratAlgEquiv φ with hΦdef
  have hΦ : MilnorKQ.IsGraded Φ.toAlgHom := isGraded_ratAlgEquiv hφ
  let ψ : Kˣ → Lˣ := fun x ↦ (degOneEquiv φ hφ (x : Kˣ ⧸ H)).out
  have hψmk (x : Kˣ) : ((ψ x : Lˣ) : Lˣ ⧸ H') = degOneEquiv φ hφ (x : Kˣ ⧸ H) :=
    QuotientGroup.out_eq' _
  have hΦx (x : Kˣ) : MilnorKQ.degOne Φ.toAlgHom (cls H (.ofMul x)) = cls H' (.ofMul (ψ x)) := by
    rw [degOne_ratAlgEquiv_cls hφ, ← hψmk, VOf.ofQuot_mk]
  have hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls H' (.ofMul (ψ x)) = cls H' (.ofMul y) := by
    intro y
    obtain ⟨q, hq⟩ := (degOneEquiv φ hφ).surjective (y : Lˣ ⧸ H')
    induction q using QuotientGroup.induction_on with
    | H x => exact ⟨x, by rw [← VOf.ofQuot_mk, ← VOf.ofQuot_mk, hψmk, hq]⟩
  have hψinj : ∀ x : Kˣ, cls H' (.ofMul (ψ x)) = 0 → cls H (.ofMul x) = 0 := by
    intro x hx
    rw [← hΦx, ← map_zero (MilnorKQ.degOne Φ.toAlgHom)] at hx
    exact (MilnorKQ.degOne_bijective Φ hΦ).1 hx
  -- Step 2: the generalized Theorem D for perfect closures inside algebraic closures
  let Ki := perfectClosure K (AlgebraicClosure K)
  let Li := perfectClosure L (AlgebraicClosure L)
  obtain ⟨τ, r, -, hr, hdeg, -⟩ :=
    theoremD_general k hk hK H hH l hl hL H' hH' Φ hΦ (ringExpChar K) Ki (ringExpChar L) Li
  have hrel : GeneralIntegral.RelSub H' ψ τ r := fun x ↦ by
    have hx := hdeg x
    rw [hΦx, mapRingHom_cls] at hx
    exact hx
  -- the exponential characteristics agree, since `K^i ≅ L^i`
  have hp : ringExpChar K = ringExpChar L := by
    have : ExpChar Li (ringExpChar K) :=
      expChar_of_injective_ringHom (τ : Ki →+* Li).injective _
    exact ExpChar.eq this inferInstance
  have : ExpChar Ki (ringExpChar L) := hp ▸ (inferInstance : ExpChar Ki (ringExpChar K))
  have : IsPRadical (algebraMap K Ki) (ringExpChar L) :=
    hp ▸ (inferInstance : IsPRadical (algebraMap K Ki) (ringExpChar K))
  -- (P) on the perfect closures
  have hPK' : ∀ u ∈ satImage (algebraMap K Ki) H,
      ∃ z : Kˣ, Units.map (algebraMap K Ki : K →* Ki) z = u :=
    fun u hu ↦ exists_units_map_eq_of_mem_satImage K Ki (ringExpChar L) (hp ▸ hPK) hu
  have hPL' : ∀ u ∈ satImage (algebraMap L Li) H',
      ∃ z : Lˣ, Units.map (algebraMap L Li : L →* Li) z = u :=
    fun u hu ↦ exists_units_map_eq_of_mem_satImage L Li (ringExpChar L) hPL hu
  -- Step 3: the steps of Theorem Z2
  obtain ⟨ε, m, hεm⟩ :=
    GeneralIntegral.exists_eq_sign_mul_zpow (p := ringExpChar L) hrel hψ hr hND
  obtain ⟨τ', hτ'⟩ := GeneralIntegral.exists_relSub_sign (p := ringExpChar L) hrel hεm
  obtain ⟨τ₀, -, hτ₀⟩ :=
    GeneralIntegral.exists_restrict (p := ringExpChar L) hτ' hψ hψinj hPK' hPL'
  have hφx (x : Kˣ) : φ (ι H (.ofMul (x : Kˣ ⧸ H))) = ι H' (.ofMul ((ψ x : Lˣ) : Lˣ ⧸ H')) := by
    rw [apply_ι_ofMul φ hφ, hψmk]
  refine ⟨τ₀, ε, ?_, fun x ↦ ⟨_, hτ₀ x, by rw [hφx, div_mul_cancel]⟩⟩
  -- `τ₀⁻¹(sat H') = sat H`
  ext x
  rw [Subgroup.mem_comap]
  set t := Units.map ((τ₀ : K →+* L) : K →* L) x
  have hu := hτ₀ x
  constructor
  · intro ht
    have hψx : ψ x ∈ Subgroup.sat H' := by
      rw [← div_mul_cancel (ψ x) (t ^ (ε : ℤ))]
      exact (Subgroup.sat H').mul_mem hu ((Subgroup.sat H').zpow_mem ht _)
    rw [← cls_eq_zero_iff_mem_sat]
    exact hψinj x ((cls_eq_zero_iff_mem_sat _).2 hψx)
  · intro hx
    have h0 : cls H' (.ofMul (ψ x)) = 0 := by
      rw [← hΦx, (cls_eq_zero_iff_mem_sat x).2 hx, map_zero]
    have hψx := (cls_eq_zero_iff_mem_sat _).1 h0
    have htε : t ^ (ε : ℤ) ∈ Subgroup.sat H' := by
      rw [← div_div_cancel (ψ x) (t ^ (ε : ℤ))]
      exact (Subgroup.sat H').div_mem hψx hu
    have htt : t = (t ^ (ε : ℤ)) ^ (ε : ℤ) := by
      rw [← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
    rw [htt]
    exact (Subgroup.sat H').zpow_mem htε _

/-- **Integral Milnor rings modulo a saturated subgroup of constants** (generalizes
`MilnorKRel.integralTheoremB` and `MilnorKRel.integralTheoremD`; saturated case of Blueprint
Theorem 11.14). Under the
hypotheses of `integralTheorem_general`, if moreover `H'` is saturated in `Lˣ` (`y ^ n ∈ H'` with
`n > 0` implies `y ∈ H'`), then `τ₀⁻¹(H') = H` and `φ = τ₀_*` or `φ = (-1)^deg ∘ τ₀_*`. -/
theorem integralTheorem_general_of_saturated
    (k : Subfield K) (hk : ∀ x : K, IsAlgebraic k x → x ∈ k)
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent k x) (H : Subgroup Kˣ) (hH : H ≤ constUnits k K)
    (l : Subfield L) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (hL : ∃ y : Fin 2 → L, AlgebraicIndependent l y) (H' : Subgroup Lˣ)
    (hH' : H' ≤ constUnits l L) (hsat : ∀ (y : Lˣ) (n : ℕ), 0 < n → y ^ n ∈ H' → y ∈ H')
    (hPK : ∀ x ∈ Subgroup.sat H, ∃ z : Kˣ, z ^ ringExpChar K = x)
    (hPL : ∀ y ∈ Subgroup.sat H', ∃ z : Lˣ, z ^ ringExpChar L = y)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 →
      ∃ y : Lˣ, ∀ z : Lˣ, cls H' (.ofMul y) ≠ ℓ • cls H' (.ofMul z))
    (φ : MilnorKRel H ≃+* MilnorKRel H') (hφ : IsGraded (φ : MilnorKRel H →+* MilnorKRel H')) :
    ∃ (τ₀ : K ≃+* L) (h : H'.comap (Units.map ((τ₀ : K →+* L) : K →* L)) = H),
      φ = mapEquiv τ₀ h ∨ φ = (mapEquiv τ₀ h).trans (negDeg H') := by
  obtain ⟨τ₀, ε, hcomap, hφx⟩ :=
    integralTheorem_general k hk hK H hH l hl hL H' hH' hPK hPL hND φ hφ
  have hsatH' : Subgroup.sat H' = H' :=
    le_antisymm (fun y ⟨n, hn, hy⟩ ↦ hsat y n hn hy) (Subgroup.le_sat H')
  -- in degree one, `φ [x] = [τ₀ x] ^ ε`
  have hφx' (x : Kˣ) : φ (ι H (.ofMul (x : Kˣ ⧸ H))) =
      ι H' (.ofMul ((Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ) : Lˣ) : Lˣ ⧸ H')) := by
    obtain ⟨u, hu, hx⟩ := hφx x
    rw [hx, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff u).2 (hsatH' ▸ hu), one_mul]
  -- `H` is saturated
  have hsatH : Subgroup.sat H = H := by
    refine le_antisymm (fun x hx ↦ ?_) (Subgroup.le_sat H)
    have ht : Units.map ((τ₀ : K →+* L) : K →* L) x ∈ H' := by
      rw [← hsatH', ← Subgroup.mem_comap, hcomap]
      exact hx
    have h1 : φ (ι H (.ofMul (x : Kˣ ⧸ H))) = φ 0 := by
      rw [hφx', (QuotientGroup.eq_one_iff _).2 (H'.zpow_mem ht _), ofMul_one, map_zero, map_zero]
    have h2 := (ι_injective H) ((φ.injective h1).trans (map_zero _).symm)
    rw [← ofMul_one] at h2
    exact (QuotientGroup.eq_one_iff x).1 (Additive.ofMul.injective h2)
  have h : H'.comap (Units.map ((τ₀ : K →+* L) : K →* L)) = H := by
    rw [← hsatH, ← hcomap, hsatH']
  exact ⟨τ₀, h, eq_mapEquiv_or_of_apply_ι h (ε := ε) hφx'⟩

end MilnorKRel

/-! ### The special cases `H = μ(K)` and `H = kˣ` -/

section Torsion

variable {F : Type*} [Field F]

-- TODO(move): belongs to `Mathlib/RingTheory/RootsOfUnity/Basic.lean`.
/-- Every root of unity of a field of exponential characteristic `p` is a `p`-th power (its order
is prime to `p`). -/
theorem exists_pow_eq_of_isOfFinOrder (p : ℕ) [hexp : ExpChar F p] {x : Fˣ}
    (hx : IsOfFinOrder x) : ∃ z : Fˣ, z ^ p = x := by
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  have hexp' := hexp
  obtain _ | ⟨hp⟩ := hexp'
  · exact ⟨x, by rw [pow_one]⟩
  -- `n = p ^ e * m` with `p ∤ m`, and `x ^ m = 1`
  obtain ⟨e, m, hpm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hxm : x ^ m = 1 := by
    ext
    have h1 : ((x : F) ^ m) ^ p ^ e = 1 ^ p ^ e := by
      rw [← pow_mul, mul_comm, ← Units.val_pow_eq_pow_val, hxn, Units.val_one, one_pow]
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact iterateFrobenius_inj F p e (by simpa only [iterateFrobenius_def] using h1)
  have hcop : Nat.Coprime m p := Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have hg := Nat.gcd_eq_gcd_ab m p
  rw [hcop.gcd_eq_one, Nat.cast_one] at hg
  refine ⟨x ^ Nat.gcdB m p, ?_⟩
  rw [← zpow_natCast, ← zpow_mul]
  calc x ^ (Nat.gcdB m p * (p : ℤ))
      = x ^ ((m : ℤ) * Nat.gcdA m p) * x ^ ((p : ℤ) * Nat.gcdB m p) := by
        rw [zpow_mul x (m : ℤ), zpow_natCast, hxm, one_zpow, one_mul, mul_comm]
    _ = x := by rw [← zpow_add, ← hg, zpow_one]

/-- Condition (P) for the groups of roots of unity: every element of `sat(μ(F)) = μ(F)` is a
`p`-th power, `p` the exponential characteristic. -/
theorem exists_pow_ringExpChar_eq_of_mem_sat_torsion {x : Fˣ}
    (hx : x ∈ Subgroup.sat (CommGroup.torsion Fˣ)) : ∃ z : Fˣ, z ^ ringExpChar F = x := by
  obtain ⟨n, hn, hxn⟩ := hx
  rw [CommGroup.mem_torsion, isOfFinOrder_pow] at hxn
  exact exists_pow_eq_of_isOfFinOrder (ringExpChar F) (hxn.resolve_right hn.ne')

/-- Condition (P) is empty in characteristic `0`. -/
theorem exists_pow_ringExpChar_eq_of_charZero [CharZero F] (x : Fˣ) :
    ∃ z : Fˣ, z ^ ringExpChar F = x :=
  ⟨x, by rw [ringExpChar.eq_one, pow_one]⟩

/-- An element with a power in `μ(F)` lies in `μ(F)`: the group of roots of unity is saturated. -/
theorem mem_torsion_of_pow_mem {y : Fˣ} {n : ℕ} (hn : 0 < n)
    (hy : y ^ n ∈ CommGroup.torsion Fˣ) : y ∈ CommGroup.torsion Fˣ := by
  rw [CommGroup.mem_torsion, isOfFinOrder_pow] at hy
  exact hy.resolve_right hn.ne'

/-- The roots of unity are constants: `μ(F) ≤ k₀ˣ`, `k₀` the algebraic closure of the prime
field. -/
theorem torsion_le_constUnits_primeAlgClosure :
    CommGroup.torsion Fˣ ≤ constUnits (primeAlgClosure F) F := by
  intro x hx
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 hx
  rw [mem_constUnits_subfield, mem_primeAlgClosure]
  exact isAlgebraic_bot_of_pow_eq_one hn (by rw [← Units.val_pow_eq_pow_val, hxn, Units.val_one])

end Torsion

namespace MilnorKRel

variable {K L : Type*} [Field K] [Field L]

/-- **`MilnorKRel.integralTheoremD`, derived from `integralTheorem_general`** (the case
`H = μ(K)`, `H' = μ(L)`, `k`, `l` the algebraic closures of the prime fields): the conclusion of
`MilnorKRel.integralTheoremD`, under the same hypotheses. -/
theorem integralTheoremD_of_general
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorKRel (CommGroup.torsion Kˣ) ≃+* MilnorKRel (CommGroup.torsion Lˣ))
    (hφ : IsGraded (φ : MilnorKRel (CommGroup.torsion Kˣ) →+* MilnorKRel (CommGroup.torsion Lˣ)))
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ)) :
    ∃ τ₀ : K ≃+* L, φ = mapEquiv τ₀ (comap_torsion_units_map (τ₀ : K →+* L)) ∨
      φ = (mapEquiv τ₀ (comap_torsion_units_map (τ₀ : K →+* L))).trans
        (negDeg (CommGroup.torsion Lˣ)) := by
  obtain ⟨xK, hxK⟩ := hK
  obtain ⟨yL, hyL⟩ := hL
  have hND' : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ,
      cls (CommGroup.torsion Lˣ) (.ofMul y) ≠ ℓ • cls (CommGroup.torsion Lˣ) (.ofMul z) := by
    intro ℓ hℓ hℓL
    obtain ⟨y, hy⟩ := hND ℓ hℓ hℓL
    refine ⟨y, fun z hz ↦ hy z ?_⟩
    rw [← sub_eq_zero, ← cls_pow, ← cls_div, cls_eq_zero_iff_mem_sat] at hz
    obtain ⟨n, hn, hzn⟩ := hz
    exact mem_torsion_of_pow_mem hn hzn
  obtain ⟨τ₀, h, hφτ₀⟩ := integralTheorem_general_of_saturated (primeAlgClosure K)
    isRelAlgClosed_primeAlgClosure
    ⟨xK, (algebraicIndependent_bot_iff fun _ ↦ mem_primeAlgClosure).1 hxK⟩
    (CommGroup.torsion Kˣ) torsion_le_constUnits_primeAlgClosure
    (primeAlgClosure L) isRelAlgClosed_primeAlgClosure
    ⟨yL, (algebraicIndependent_bot_iff fun _ ↦ mem_primeAlgClosure).1 hyL⟩
    (CommGroup.torsion Lˣ) torsion_le_constUnits_primeAlgClosure
    (fun _ n hn hy ↦ mem_torsion_of_pow_mem hn hy)
    (fun _ hx ↦ exists_pow_ringExpChar_eq_of_mem_sat_torsion hx)
    (fun _ hy ↦ exists_pow_ringExpChar_eq_of_mem_sat_torsion hy) hND' φ hφ
  exact ⟨τ₀, hφτ₀⟩

/-- **`MilnorKRel.integralTheoremB`, derived from `integralTheorem_general`** (the case
`H = kˣ`, `H' = lˣ`, characteristic `0`): the conclusion of `MilnorKRel.integralTheoremB`, under
the same hypotheses. The two elements of `K` algebraically independent over `k` required by
`integralTheorem_general` are obtained from Theorem B as in the proof of
`MilnorKRel.integralTheoremB`. -/
theorem integralTheoremB_of_general {k : Subfield K} {l : Subfield L} [CharZero K] [CharZero L]
    (hk : ∀ x : K, IsAlgebraic k x → x ∈ k) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (hL : ∃ y : Fin 2 → L, AlgebraicIndependent l y)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → ∃ y : Lˣ, ∀ z : Lˣ, ((y / z ^ ℓ : Lˣ) : L) ∉ l)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded (φ : MilnorKRel (constUnits k K) →+* MilnorKRel (constUnits l L))) :
    ∃ (τ₀ : K ≃+* L) (hτ₀ : ∀ x : K, τ₀ x ∈ l ↔ x ∈ k),
      φ = mapEquiv τ₀ (comap_constUnits_eq hτ₀) ∨
        φ = (mapEquiv τ₀ (comap_constUnits_eq hτ₀)).trans (negDeg (constUnits l L)) := by
  have : IsRelAlgClosed l L := IsRelAlgClosed.of_subfield hl
  -- two elements of `K` algebraically independent over `k`, from Theorem B
  have hK : ∃ x : Fin 2 → K, AlgebraicIndependent k x := by
    set Φ := ratAlgEquiv φ
    have hΦ : MilnorKQ.IsGraded Φ.toAlgHom := isGraded_ratAlgEquiv hφ
    have hΦ₁ := MilnorKQ.degOne_bijective Φ hΦ
    obtain ⟨y, hy⟩ := hL
    have A3 := GeneralD.exists_vAlgIndep_of_surjective (le_refl (constUnits l L)) hΦ₁.2 hy
    simp only [VOf.proj_self, LinearMap.id_apply] at A3
    obtain ⟨x, hx⟩ := A3
    obtain ⟨τ, hτ, r, hr, hΦτ⟩ := theoremB k l hk hl Φ.toAlgHom hΦ hΦ₁.1 ⟨x, hx⟩
      fun h ↦ absurd ringChar.eq_zero h
    have hτx : AlgebraicIndependent l (τ ∘ fun i ↦ (x i : K)) := by
      have h1 := hx
      rw [funext fun i ↦ show MilnorKQ.degOne Φ.toAlgHom 〚x i〛 =
          r • cls (constUnits l L) (.ofMul (Units.map (τ : K →* L) (x i))) by
        rw [hΦτ, degOne_degScale_comp_map, LinearMap.smul_apply, mapRingHom_cls],
        VAlgIndep.smul_iff fun _ ↦ hr, VAlgIndep.cls_iff] at h1
      exact h1
    let τk : k →+* l := (τ.comp k.subtype).codRestrict l fun c ↦ (hτ c).2 c.property
    exact ⟨_, hτx.of_ringHom_of_comp_eq τk τ (fun a b hab ↦ Subtype.ext (τ.injective
      (congrArg Subtype.val hab))) (RingHom.ext fun _ ↦ rfl)⟩
  have hNDcls : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ,
      cls (constUnits l L) (.ofMul y) ≠ ℓ • cls (constUnits l L) (.ofMul z) := by
    intro ℓ hℓ _
    obtain ⟨y, hy⟩ := hND ℓ hℓ
    refine ⟨y, fun z hz ↦ hy z ?_⟩
    rw [← sub_eq_zero, ← cls_pow, ← cls_div, V.cls_eq_zero_iff, mem_constUnits_subfield] at hz
    exact hz
  obtain ⟨τ₀, h, hφτ₀⟩ := integralTheorem_general_of_saturated k hk hK (constUnits k K) le_rfl
    l hl hL (constUnits l L) le_rfl
    (fun y n hn hy ↦ mem_constUnits_subfield.2 (hl _ (V.isAlgebraic_of_pow_mem hn hy)))
    (fun x _ ↦ exists_pow_ringExpChar_eq_of_charZero x)
    (fun y _ ↦ exists_pow_ringExpChar_eq_of_charZero y) hNDcls φ hφ
  have hτ₀ : ∀ x : K, τ₀ x ∈ l ↔ x ∈ k := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [map_zero, zero_mem]
    · have := congrArg (Units.mk0 x hx ∈ ·) h
      simp only [Subgroup.mem_comap, eq_iff_iff, mem_constUnits_subfield, Units.coe_map,
        MonoidHom.coe_ofClass, Units.val_mk0] at this
      exact this
  exact ⟨τ₀, hτ₀, hφτ₀⟩

/-- Condition (P) for `H = kˣ` with `k` perfect and relatively algebraically closed: every element
of `sat(kˣ) = kˣ` is a `p`-th power. -/
theorem exists_pow_ringExpChar_eq_of_mem_sat_constUnits {F : Type*} [Field F] {k : Subfield F}
    [PerfectField k] (hk : ∀ x : F, IsAlgebraic k x → x ∈ k) {x : Fˣ}
    (hx : x ∈ Subgroup.sat (constUnits k F)) : ∃ z : Fˣ, z ^ ringExpChar F = x := by
  obtain ⟨n, hn, hxn⟩ := hx
  have hxk : (x : F) ∈ k := hk _ (V.isAlgebraic_of_pow_mem hn hxn)
  have hp : ringExpChar k = ringExpChar F := by
    have : ExpChar F (ringExpChar k) :=
      expChar_of_injective_algebraMap (algebraMap k F).injective _
    exact ExpChar.eq this inferInstance
  obtain ⟨c, hc⟩ := surjective_frobenius k (ringExpChar k) ⟨x, hxk⟩
  have hc' : (c : F) ^ ringExpChar F = x := by
    rw [← hp]
    have h1 := congrArg Subtype.val hc
    simpa [frobenius_def] using h1
  have hc0 : (c : F) ≠ 0 := fun h ↦ x.ne_zero (by
    rw [← hc', h, zero_pow (expChar_ne_zero F (ringExpChar F))])
  exact ⟨Units.mk0 c hc0, Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, hc'])⟩

/-- **The integral form of Theorem B relative to the constants, in every characteristic, for
perfect constant fields** (Blueprint Theorem 11.11 (a), by `integralTheorem_general`). Let
`k ⊆ K`, `l ⊆ L` be perfect relatively algebraically closed subfields. Suppose `K` contains two
elements algebraically independent over `k` and `L` contains two over `l`. Assume that for each
prime `ℓ` with `(ℓ : L) ≠ 0`, there is a `y : Lˣ` with `∀ z : Lˣ, (y / z ^ ℓ : L) ∉ l`.
Then every graded ring isomorphism `K^M_*(K/kˣ) ≃ K^M_*(L/lˣ)` is `τ₀_*` or
`(-1)^deg ∘ τ₀_*` for a field isomorphism `τ₀ : K ≃ L` with `τ₀⁻¹(l) = k`. (For imperfect `k`, `l`
in characteristic `p` this is open; see `notes/general-constants.md`.) -/
theorem integralTheoremB_of_perfect {k : Subfield K} {l : Subfield L} [PerfectField k]
    [PerfectField l] (hk : ∀ x : K, IsAlgebraic k x → x ∈ k)
    (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent k x)
    (hL : ∃ y : Fin 2 → L, AlgebraicIndependent l y)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ((y / z ^ ℓ : Lˣ) : L) ∉ l)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded (φ : MilnorKRel (constUnits k K) →+* MilnorKRel (constUnits l L))) :
    ∃ (τ₀ : K ≃+* L) (hτ₀ : ∀ x : K, τ₀ x ∈ l ↔ x ∈ k),
      φ = mapEquiv τ₀ (comap_constUnits_eq hτ₀) ∨
        φ = (mapEquiv τ₀ (comap_constUnits_eq hτ₀)).trans (negDeg (constUnits l L)) := by
  have : IsRelAlgClosed l L := IsRelAlgClosed.of_subfield hl
  have hNDcls : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ,
      cls (constUnits l L) (.ofMul y) ≠ ℓ • cls (constUnits l L) (.ofMul z) := by
    intro ℓ hℓ hℓL
    obtain ⟨y, hy⟩ := hND ℓ hℓ hℓL
    refine ⟨y, fun z hz ↦ hy z ?_⟩
    rw [← sub_eq_zero, ← cls_pow, ← cls_div, V.cls_eq_zero_iff, mem_constUnits_subfield] at hz
    exact hz
  obtain ⟨τ₀, h, hφτ₀⟩ := integralTheorem_general_of_saturated k hk hK (constUnits k K) le_rfl
    l hl hL (constUnits l L) le_rfl
    (fun y n hn hy ↦ mem_constUnits_subfield.2 (hl _ (V.isAlgebraic_of_pow_mem hn hy)))
    (fun _ hx ↦ exists_pow_ringExpChar_eq_of_mem_sat_constUnits hk hx)
    (fun _ hy ↦ exists_pow_ringExpChar_eq_of_mem_sat_constUnits hl hy) hNDcls φ hφ
  have hτ₀ : ∀ x : K, τ₀ x ∈ l ↔ x ∈ k := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp only [map_zero, zero_mem]
    · have := congrArg (Units.mk0 x hx ∈ ·) h
      simp only [Subgroup.mem_comap, eq_iff_iff, mem_constUnits_subfield, Units.coe_map,
        MonoidHom.coe_ofClass, Units.val_mk0] at this
      exact this
  exact ⟨τ₀, hτ₀, hφτ₀⟩

end MilnorKRel

end MilnorAlgDep
