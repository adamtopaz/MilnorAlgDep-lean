module

public import MilnorAlgDep.Milnor.Integral.TheoremD
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

/-!
# The sharp form of Theorem D for the integral Milnor ring

The sharp integral corollary of Blueprint Theorem D (Section 1.2, proved in Section 7.4), stated
in Blueprint Theorem 11.7; see `notes/integral.md`, Theorem Z2.

Let `K` and `L` be fields each containing two elements algebraically independent over the prime
field, `p` the exponential characteristic of `L`, and `φ : K^M_*(K) ≃ K^M_*(L)` a graded ring
isomorphism of integral Milnor rings. Assume

* (ND) for every prime `ℓ ≠ p`, the group `L^×/μ(L)` is not `ℓ`-divisible.

Then `φ {x} = {ζ(x) τ₀(x)^ε}` for a field isomorphism `τ₀ : K ≅ L` (of the fields themselves, not
of their perfect closures), a sign `ε = ±1` and a homomorphism `ζ : K^× → L^×` with values of
finite order (`MilnorK.integralTheoremD_sharp`). Rationally, `φ = ε^deg ∘ τ₀_*`
(`MilnorK.integralTheoremD_sharp_rat`). Lean constructs a nontrivial twist under the hypotheses
of Proposition 11.8 (`MilnorK.exists_twisted_ringEquiv`). The written example `ℚ_p` for odd `p`
in `notes/integral.md` §3.3 satisfies these hypotheses and those of sharp Theorem 11.7, so the
root-of-unity factor is necessary in general.

## Proof

Theorem Z1 (`MilnorK.integralTheoremD_degOne`) gives `τ : K^i ≅ L^i` and `r ∈ ℚ^×` with
`[φ₁ x] = r [τ x]` in `W = (L^i)^× ⊗ ℚ`. Let `A ⊆ W` be the image of `(L^i)^×`.

1. `r A ⊆ A` and `r⁻¹ A ⊆ A` (`IntegralSharp.smul_mem_range`,
   `IntegralSharp.inv_smul_mem_range`), since `A` is `p`-divisible and every element of `L^i`
   has a `p`-power in `L`.
2. If `q A ⊆ A`, then `A` is divisible by the denominator of `q`
   (`AddSubgroup.inv_den_smul_mem`).
3. If `A` is `ℓ`-divisible for a prime `ℓ ≠ p`, then `L^×/μ(L)` is `ℓ`-divisible
   (`exists_isOfFinOrder_div_pow`); so (ND) forces `r = ±p^m`
   (`IntegralSharp.exists_eq_sign_mul_zpow`).
4. After a Frobenius twist, `[φ₁ x] = ε [τ x]` (`IntegralSharp.exists_rel_sign`); since roots of
   unity of `L^i` lie in `L` (`exists_units_map_eq_of_isOfFinOrder`), `τ` maps `K` onto `L`
   (`IntegralSharp.exists_restrict`).

The general lemmas `AddSubgroup.inv_den_smul_mem`, `AddSubgroup.inv_smul_mem_of_dvd` and
`exists_units_map_eq_of_isOfFinOrder` are candidates for Mathlib.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf

section Divisibility

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- If a subgroup `A` of a `ℚ`-vector space satisfies `q • A ⊆ A`, then it is divisible by the
denominator of `q`: `q.den⁻¹ • A ⊆ A`. -/
theorem AddSubgroup.inv_den_smul_mem {A : AddSubgroup W} {q : ℚ} (hq : ∀ a ∈ A, q • a ∈ A)
    {a : W} (ha : a ∈ A) : (q.den : ℚ)⁻¹ • a ∈ A := by
  obtain ⟨u, v, huv⟩ : IsCoprime q.num (q.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    exact q.reduced
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have key : (q.den : ℚ)⁻¹ = (u : ℚ) * q + v := by
    have h : ((u * q.num + v * q.den : ℤ) : ℚ) = 1 := by rw [huv, Int.cast_one]
    push_cast at h
    have h' : (u : ℚ) * (q.num / q.den) + v = (q.den : ℚ)⁻¹ := by
      field_simp
      linear_combination h
    rw [← h', Rat.num_div_den]
  rw [key, add_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
  exact A.add_mem (A.zsmul_mem (hq a ha) u) (A.zsmul_mem ha v)

/-- If `A` is divisible by `d`, it is divisible by every divisor of `d`. -/
theorem AddSubgroup.inv_smul_mem_of_dvd {A : AddSubgroup W} {d ℓ : ℕ}
    (hd : ∀ a ∈ A, (d : ℚ)⁻¹ • a ∈ A) (hd0 : d ≠ 0) (hℓ : ℓ ∣ d) {a : W} (ha : a ∈ A) :
    (ℓ : ℚ)⁻¹ • a ∈ A := by
  obtain ⟨m, rfl⟩ := hℓ
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul hd0)
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hd0)
  have key : (ℓ : ℚ)⁻¹ • a = m • (((ℓ * m : ℕ) : ℚ)⁻¹ • a) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Nat.cast_mul, mul_inv, mul_comm (ℓ : ℚ)⁻¹,
      ← mul_assoc, mul_inv_cancel₀ hm0, one_mul]
  rw [key]
  exact A.nsmul_mem (hd a ha) m

end Divisibility

section Torsion

variable (L Li : Type*) [Field L] [Field Li] [Algebra L Li] (p : ℕ) [ExpChar Li p]
  [IsPRadical (algebraMap L Li) p]

include p in
/-- `μ(L^i) = μ(L)`: every root of unity of a `p`-radical extension `L^i` of `L` (for instance a
perfect closure) lies in `L`. -/
theorem exists_units_map_eq_of_isOfFinOrder {ζ : Liˣ} (hζ : IsOfFinOrder ζ) :
    ∃ z : Lˣ, Units.map (algebraMap L Li : L →* Li) z = ζ := by
  obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.1 hζ
  obtain ⟨k, x, hx⟩ := IsPRadical.pow_mem (algebraMap L Li) p (ζ : Li)
  -- an exponent `n'` prime to `p ^ k` with `ζ ^ n' = 1`
  obtain ⟨n', hn', hcop⟩ : ∃ n' : ℕ, ζ ^ n' = 1 ∧ Nat.Coprime n' (p ^ k) := by
    obtain _ | ⟨hp⟩ := ‹ExpChar Li p›
    · exact ⟨n, hζn, by rw [one_pow]; exact Nat.coprime_one_right n⟩
    · obtain ⟨e, n', hpn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
      refine ⟨n', Units.ext ?_, Nat.Coprime.pow_right k
        (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpn'))⟩
      have h1 : ((ζ : Li) ^ n') ^ p ^ e = 1 ^ p ^ e := by
        rw [← pow_mul, mul_comm, ← Units.val_pow_eq_pow_val, hζn, Units.val_one, one_pow]
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact iterateFrobenius_inj Li p e (by simpa only [iterateFrobenius_def] using h1)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact pow_ne_zero _ ζ.ne_zero hx.symm
  have hu : Units.map (algebraMap L Li : L →* Li) (Units.mk0 x hx0) = ζ ^ p ^ k :=
    Units.ext (by simp [hx])
  have hg := Nat.gcd_eq_gcd_ab n' (p ^ k)
  rw [hcop.gcd_eq_one, Nat.cast_one] at hg
  refine ⟨Units.mk0 x hx0 ^ Nat.gcdB n' (p ^ k), ?_⟩
  rw [map_zpow, hu, ← zpow_natCast, ← zpow_mul]
  calc ζ ^ (((p ^ k : ℕ) : ℤ) * Nat.gcdB n' (p ^ k))
      = ζ ^ ((n' : ℤ) * Nat.gcdA n' (p ^ k)) * ζ ^ (((p ^ k : ℕ) : ℤ) * Nat.gcdB n' (p ^ k)) := by
        rw [zpow_mul ζ (n' : ℤ), zpow_natCast, hn', one_zpow, one_mul]
    _ = ζ := by rw [← zpow_add, ← hg, zpow_one]

end Torsion

/-- If `m • [y] = ℓ • [w]` in `L^× ⊗ ℚ` with `m`, `ℓ` coprime, then `y = η z ^ ℓ` for some `z`
and some root of unity `η`. -/
theorem exists_isOfFinOrder_div_pow_of_nsmul_eq {L : Type*} [Field L] {m ℓ : ℕ}
    (hcop : Nat.Coprime m ℓ) {y w : Lˣ}
    (h : m • cls (⊥ : Subgroup Lˣ) (.ofMul y) = ℓ • cls ⊥ (.ofMul w)) :
    ∃ z : Lˣ, IsOfFinOrder (y / z ^ ℓ) := by
  have hg := Nat.gcd_eq_gcd_ab m ℓ
  rw [hcop.gcd_eq_one, Nat.cast_one] at hg
  have hg' : (1 : ℚ) = m * (Nat.gcdA m ℓ : ℚ) + ℓ * (Nat.gcdB m ℓ : ℚ) := by exact_mod_cast hg
  refine ⟨w ^ Nat.gcdA m ℓ * y ^ Nat.gcdB m ℓ, ?_⟩
  have h0 : cls (⊥ : Subgroup Lˣ)
      (.ofMul (y / (w ^ Nat.gcdA m ℓ * y ^ Nat.gcdB m ℓ) ^ ℓ)) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h
    rw [cls_div, cls_pow, cls_mul, cls_zpow, cls_zpow, ← Nat.cast_smul_eq_nsmul ℚ,
      ← Int.cast_smul_eq_zsmul ℚ, ← Int.cast_smul_eq_zsmul ℚ]
    linear_combination (norm := module) (Nat.gcdA m ℓ : ℚ) • h + hg' • cls ⊥ (.ofMul y)
  obtain ⟨n, hn, hmem⟩ := (cls_eq_zero_iff _).1 h0
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subgroup.mem_bot.1 hmem⟩

section Divisible

variable (L Li : Type*) [Field L] [Field Li] [Algebra L Li] (p : ℕ) [ExpChar Li p]
  [IsPRadical (algebraMap L Li) p]

include p in
/-- Step 3 of `notes/integral.md`, Theorem Z2: if the image of `(L^i)^×` in `(L^i)^× ⊗ ℚ` is
`ℓ`-divisible for a prime `ℓ ≠ p`, then `L^×/μ(L)` is `ℓ`-divisible. -/
theorem exists_isOfFinOrder_div_pow {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓL : (ℓ : L) ≠ 0)
    (hA : ∀ a ∈ (cls (⊥ : Subgroup Liˣ)).range,
      (ℓ : ℚ)⁻¹ • a ∈ (cls (⊥ : Subgroup Liˣ)).range) (y : Lˣ) :
    ∃ z : Lˣ, IsOfFinOrder (y / z ^ ℓ) := by
  obtain ⟨w, hw⟩ := hA _ ⟨.ofMul (Units.map (algebraMap L Li : L →* Li) y), rfl⟩
  obtain ⟨k, x, hx⟩ := IsPRadical.pow_mem (algebraMap L Li) p (w.toMul : Li)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    exact pow_ne_zero _ w.toMul.ne_zero hx.symm
  have hw₀ : Units.map (algebraMap L Li : L →* Li) (Units.mk0 x hx0) = w.toMul ^ p ^ k :=
    Units.ext (by simp [hx])
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne_zero
  have hrel : (p ^ k) • cls (⊥ : Subgroup Lˣ) (.ofMul y) =
      ℓ • cls ⊥ (.ofMul (Units.mk0 x hx0)) := by
    apply (mapRingHom_algebraMap_bijective L Li p).1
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
  exact exists_isOfFinOrder_div_pow_of_nsmul_eq hcop hrel

end Divisible

/-- In a perfect field, the image of `L^×` in `L^× ⊗ ℚ` is `p`-divisible:
`p ^ j • [y] = [Frob^j y]`. -/
theorem zpow_smul_cls_mem_range {L : Type*} [Field L] [PerfectField L] (j : ℤ) (y : Lˣ) :
    ((ringExpChar L : ℚ) ^ j) • cls (⊥ : Subgroup Lˣ) (.ofMul y) ∈ (cls (⊥ : Subgroup Lˣ)).range :=
  ⟨_, cls_frobeniusEquiv_zpow ⊥ j y⟩

namespace IntegralSharp

/-! ### The core of the proof of Theorem Z2

Throughout, `ψ : K^× → L^×` is a homomorphism, `τ : K^i ≅ L^i` an isomorphism of perfect closures
(or more generally of `p`-radical extensions, `L^i` perfect) and `[ψ x] = r [τ x]` in
`(L^i)^× ⊗ ℚ` for all `x`.

The general forms (`*_of_relFun`) only assume that `ψ : K^× → L^×` is a map which is surjective
modulo roots of unity (every `[y]`, `y ∈ L^×`, is some `[ψ x]` in `L^× ⊗ ℚ`): for instance a choice
of representatives of an isomorphism `K^×/μ(K) ≅ L^×/μ(L)`. They are used for the integral Milnor
rings modulo roots of unity (`MilnorAlgDep.Milnor.Integral.Relative.TheoremD`). -/

variable {K L Ki Li : Type*} [Field K] [Field L] [Field Ki] [Field Li] [Algebra K Ki]
  [Algebra L Li] {p : ℕ} [ExpChar Ki p] [ExpChar Li p] [PerfectRing Li p]
  [IsPRadical (algebraMap K Ki) p] [IsPRadical (algebraMap L Li) p]

/-- The relation `[ψ x] = r [τ x]` in `(L^i)^× ⊗ ℚ`, for all `x ∈ K^×`. -/
def Rel (ψ : Kˣ →* Lˣ) (τ : Ki ≃+* Li) (r : ℚ) : Prop :=
  ∀ x : Kˣ, cls (⊥ : Subgroup Liˣ) (.ofMul (Units.map (algebraMap L Li : L →* Li) (ψ x))) =
    r • cls ⊥ (.ofMul (Units.map ((τ : Ki →+* Li) : Ki →* Li)
      (Units.map (algebraMap K Ki : K →* Ki) x)))

/-- The relation `[ψ x] = r [τ x]` in `(L^i)^× ⊗ ℚ`, for all `x ∈ K^×`, for a map `ψ : Kˣ → Lˣ`
which need not be a homomorphism. For a homomorphism this is `Rel` (`Rel.relFun`). -/
def RelFun (ψ : Kˣ → Lˣ) (τ : Ki ≃+* Li) (r : ℚ) : Prop :=
  ∀ x : Kˣ, cls (⊥ : Subgroup Liˣ) (.ofMul (Units.map (algebraMap L Li : L →* Li) (ψ x))) =
    r • cls ⊥ (.ofMul (Units.map ((τ : Ki →+* Li) : Ki →* Li)
      (Units.map (algebraMap K Ki : K →* Ki) x)))

variable {ψ : Kˣ →* Lˣ} {ψf : Kˣ → Lˣ} {τ : Ki ≃+* Li} {r : ℚ}

theorem Rel.relFun (h : Rel ψ τ r) : RelFun ψ τ r :=
  h

/-- A surjective map is surjective modulo roots of unity. -/
theorem forall_exists_cls_eq_of_surjective {f : Kˣ → Lˣ} (hf : Function.Surjective f) :
    ∀ y : Lˣ, ∃ x : Kˣ, cls (⊥ : Subgroup Lˣ) (.ofMul (f x)) = cls ⊥ (.ofMul y) :=
  fun y ↦ (hf y).imp fun _ hx ↦ by rw [hx]

/-- An element `a` of `Lˣ` has finite order if and only if `[a] = 0` in `L^× ⊗ ℚ`. -/
theorem isOfFinOrder_iff_cls_eq_zero {a : Lˣ} :
    IsOfFinOrder a ↔ cls (⊥ : Subgroup Lˣ) (.ofMul a) = 0 := by
  rw [cls_eq_zero_iff, isOfFinOrder_iff_pow_eq_one]
  simp only [Subgroup.mem_bot]

omit [ExpChar Ki p] [IsPRadical (algebraMap L Li) p] in
include p in
/-- Step 1: `r A ⊆ A`, where `A` is the image of `(L^i)^×` in `(L^i)^× ⊗ ℚ` (general form). -/
theorem smul_mem_range_of_relFun (h : RelFun ψf τ r) :
    ∀ a ∈ (cls (⊥ : Subgroup Liˣ)).range, r • a ∈ (cls (⊥ : Subgroup Liˣ)).range := by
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
  have key : r • cls ⊥ y = ((ringExpChar Li : ℚ) ^ (-(k : ℤ))) •
      cls ⊥ (.ofMul (Units.map (algebraMap L Li : L →* Li) (ψf (Units.mk0 x hx0)))) := by
    rw [h2, ringExpChar.eq Li p, ← Nat.cast_smul_eq_nsmul ℚ, smul_comm r, smul_smul, zpow_neg,
      zpow_natCast, ← Nat.cast_pow, inv_mul_cancel₀ hp, one_smul]
  rw [key]
  exact zpow_smul_cls_mem_range _ _

omit [ExpChar Ki p] [IsPRadical (algebraMap L Li) p] in
include p in
/-- Step 1: `r A ⊆ A`, where `A` is the image of `(L^i)^×` in `(L^i)^× ⊗ ℚ`. -/
theorem smul_mem_range (h : Rel ψ τ r) :
    ∀ a ∈ (cls (⊥ : Subgroup Liˣ)).range, r • a ∈ (cls (⊥ : Subgroup Liˣ)).range :=
  smul_mem_range_of_relFun (p := p) h.relFun

omit [ExpChar Ki p] [IsPRadical (algebraMap K Ki) p] in
include p in
/-- Step 1: `r⁻¹ A ⊆ A`, where `A` is the image of `(L^i)^×` in `(L^i)^× ⊗ ℚ` (general form, for
`ψ` surjective modulo roots of unity). -/
theorem inv_smul_mem_range_of_relFun (h : RelFun ψf τ r)
    (hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls (⊥ : Subgroup Lˣ) (.ofMul (ψf x)) = cls ⊥ (.ofMul y))
    (hr : r ≠ 0) :
    ∀ a ∈ (cls (⊥ : Subgroup Liˣ)).range, r⁻¹ • a ∈ (cls (⊥ : Subgroup Liˣ)).range := by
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
  have h1 : cls (⊥ : Subgroup Liˣ) (.ofMul (Units.map (algebraMap L Li : L →* Li) (ψf x))) =
      (p ^ k) • cls ⊥ y := by
    have h1' := congrArg (VOf.mapRingHom (algebraMap L Li) (H₀ := ⊥) (H' := ⊥) bot_le) hx
    rw [mapRingHom_cls, mapRingHom_cls, hy₀', cls_pow] at h1'
    exact h1'
  have h2 := h x
  rw [h1] at h2
  have hp : ((p ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (expChar_ne_zero Li p))
  have key : r⁻¹ • cls ⊥ y = ((ringExpChar Li : ℚ) ^ (-(k : ℤ))) •
      cls ⊥ (.ofMul (Units.map ((τ : Ki →+* Li) : Ki →* Li)
        (Units.map (algebraMap K Ki : K →* Ki) x))) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ] at h2
    rw [ringExpChar.eq Li p, zpow_neg, zpow_natCast, ← Nat.cast_pow, ← inv_smul_smul₀ hr
      (cls _ (.ofMul (Units.map _ _))), ← h2, smul_smul, smul_smul, mul_right_comm,
      inv_mul_cancel₀ hp, one_mul]
  rw [key]
  exact zpow_smul_cls_mem_range _ _

omit [ExpChar Ki p] [IsPRadical (algebraMap K Ki) p] in
include p in
/-- Step 1: `r⁻¹ A ⊆ A`, where `A` is the image of `(L^i)^×` in `(L^i)^× ⊗ ℚ`. -/
theorem inv_smul_mem_range (h : Rel ψ τ r) (hψ : Function.Surjective ψ) (hr : r ≠ 0) :
    ∀ a ∈ (cls (⊥ : Subgroup Liˣ)).range, r⁻¹ • a ∈ (cls (⊥ : Subgroup Liˣ)).range :=
  inv_smul_mem_range_of_relFun (p := p) h.relFun (forall_exists_cls_eq_of_surjective hψ) hr

include p in
/-- Step 4: under (ND), the scalar is `r = ± p ^ m` (general form, for `ψ` surjective modulo roots
of unity). -/
theorem exists_eq_sign_mul_zpow_of_relFun (h : RelFun ψf τ r)
    (hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls (⊥ : Subgroup Lˣ) (.ofMul (ψf x)) = cls ⊥ (.ofMul y))
    (hr : r ≠ 0)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ)) :
    ∃ (ε : ℤˣ) (m : ℤ), r = (ε : ℚ) * (p : ℚ) ^ m := by
  set A := (cls (⊥ : Subgroup Liˣ)).range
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
      obtain ⟨z, hz⟩ := exists_isOfFinOrder_div_pow L Li p hℓ hℓL
        (fun a ha ↦ AddSubgroup.inv_smul_mem_of_dvd hdA hd0 hℓd ha) y
      exact hy z hz
    obtain _ | ⟨hp⟩ := ‹ExpChar Li p›
    · refine ⟨0, ?_⟩
      rw [pow_zero]
      exact Nat.eq_one_iff_not_exists_prime_dvd.2 fun ℓ hℓ hℓd ↦ hℓ.ne_one (hprime hℓ hℓd)
    · exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hd0 hprime⟩
  obtain ⟨a, ha⟩ := hpow r.den r.den_nz fun _ ↦
    AddSubgroup.inv_den_smul_mem (smul_mem_range_of_relFun (p := p) h)
  obtain ⟨b, hb⟩ := hpow r.num.natAbs (Int.natAbs_ne_zero.2 (Rat.num_ne_zero.2 hr)) fun _ hx ↦ by
    have := AddSubgroup.inv_den_smul_mem (inv_smul_mem_range_of_relFun (p := p) h hψ hr) hx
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

include p in
/-- Step 4: under (ND), the scalar is `r = ± p ^ m`. -/
theorem exists_eq_sign_mul_zpow (h : Rel ψ τ r) (hψ : Function.Surjective ψ) (hr : r ≠ 0)
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ)) :
    ∃ (ε : ℤˣ) (m : ℤ), r = (ε : ℚ) * (p : ℚ) ^ m :=
  exists_eq_sign_mul_zpow_of_relFun (p := p) h.relFun (forall_exists_cls_eq_of_surjective hψ) hr
    hND

omit [ExpChar Ki p] [IsPRadical (algebraMap K Ki) p] [IsPRadical (algebraMap L Li) p] in
include p in
/-- Step 4: if `r = ε p ^ m`, a Frobenius twist of `τ` gives `[ψ x] = ε [τ' x]` (general
form). -/
theorem exists_relFun_sign (h : RelFun ψf τ r) {ε : ℤˣ} {m : ℤ}
    (hr : r = (ε : ℚ) * (p : ℚ) ^ m) : ∃ τ' : Ki ≃+* Li, RelFun ψf τ' (ε : ℚ) := by
  have : PerfectField Li := PerfectRing.toPerfectField Li p
  refine ⟨τ.trans (frobeniusEquiv Li (ringExpChar Li) ^ m), fun x ↦ ?_⟩
  have hcomp : Units.map (((τ.trans (frobeniusEquiv Li (ringExpChar Li) ^ m) : Ki ≃+* Li) :
      Ki →+* Li) : Ki →* Li) (Units.map (algebraMap K Ki : K →* Ki) x) =
      Units.map (((frobeniusEquiv Li (ringExpChar Li) ^ m : Li ≃+* Li) : Li →+* Li) : Li →* Li)
        (Units.map ((τ : Ki →+* Li) : Ki →* Li) (Units.map (algebraMap K Ki : K →* Ki) x)) :=
    Units.ext rfl
  rw [h x, hcomp, cls_frobeniusEquiv_zpow, smul_smul, ringExpChar.eq Li p, hr]

omit [ExpChar Ki p] [IsPRadical (algebraMap K Ki) p] [IsPRadical (algebraMap L Li) p] in
include p in
/-- Step 4: if `r = ε p ^ m`, a Frobenius twist of `τ` gives `[ψ x] = ε [τ' x]`. -/
theorem exists_rel_sign (h : Rel ψ τ r) {ε : ℤˣ} {m : ℤ} (hr : r = (ε : ℚ) * (p : ℚ) ^ m) :
    ∃ τ' : Ki ≃+* Li, Rel ψ τ' (ε : ℚ) :=
  exists_relFun_sign (p := p) h.relFun hr

omit [PerfectRing Li p] in
include p in
/-- Step 6 of `notes/integral.md`, Theorem Z2, general form: if `[ψ x] = ε [τ x]` for all `x` and
`ψ` is surjective modulo roots of unity, then `τ` restricts to an isomorphism `τ₀ : K ≅ L`
(`τ (x) = τ₀ (x)` for `x ∈ K`), and `ψ x / τ₀ x ^ ε` has finite order for all `x`. -/
theorem exists_restrict_of_relFun {ε : ℤˣ} (h : RelFun ψf τ (ε : ℚ))
    (hψ : ∀ y : Lˣ, ∃ x : Kˣ, cls (⊥ : Subgroup Lˣ) (.ofMul (ψf x)) = cls ⊥ (.ofMul y)) :
    ∃ τ₀ : K ≃+* L, (∀ x : K, τ (algebraMap K Ki x) = algebraMap L Li (τ₀ x)) ∧
      ∀ x, IsOfFinOrder (ψf x / Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ)) := by
  set jL : Lˣ →* Liˣ := Units.map (algebraMap L Li : L →* Li)
  set jK : Kˣ →* Kiˣ := Units.map (algebraMap K Ki : K →* Ki)
  set τu : Kiˣ →* Liˣ := Units.map ((τ : Ki →+* Li) : Ki →* Li)
  have hjL : Function.Injective jL := Units.map_injective (algebraMap L Li).injective
  -- `u x = [ψ x] / τ(x) ^ ε` is a root of unity of `L^i`
  set u : Kˣ → Liˣ := fun x ↦ jL (ψf x) / τu (jK x) ^ (ε : ℤ)
  have hu : ∀ x, IsOfFinOrder (u x) := by
    intro x
    have h0 : cls (⊥ : Subgroup Liˣ) (.ofMul (u x)) = 0 := by
      simp only [u, cls_div, cls_zpow]
      rw [h x, ← Int.cast_smul_eq_zsmul ℚ, sub_self]
    obtain ⟨n, hn, hmem⟩ := (cls_eq_zero_iff _).1 h0
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subgroup.mem_bot.1 hmem⟩
  choose z hz using fun x ↦ exists_units_map_eq_of_isOfFinOrder L Li p (hu x)
  -- so `τ x = (ψ x / z x) ^ ε` lies in `L`
  have hv : ∀ x, jL ((ψf x / z x) ^ (ε : ℤ)) = τu (jK x) := by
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
  -- `τ₀` is surjective: roots of unity of `L^i` come from `K`
  have hsurj : Function.Surjective τ₀ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, map_zero _⟩
    obtain ⟨x, hx⟩ := hψ (Units.mk0 y hy)
    -- `w = u x / (ψ x / y)` is a root of unity of `L^i`, hence the image of one of `K`
    set w : Liˣ := u x / jL (ψf x / Units.mk0 y hy)
    have hw : IsOfFinOrder w := by
      have ht : cls (⊥ : Subgroup Liˣ) (.ofMul (jL (ψf x / Units.mk0 y hy))) = 0 := by
        rw [← mapRingHom_cls (algebraMap L Li) (H₀ := ⊥) (H' := ⊥) bot_le, cls_div, hx, sub_self,
          map_zero]
      rw [isOfFinOrder_iff_cls_eq_zero, cls_div, ht, isOfFinOrder_iff_cls_eq_zero.1 (hu x),
        sub_zero]
    obtain ⟨η, hη⟩ := exists_units_map_eq_of_isOfFinOrder K Ki p
      ((Units.map ((τ.symm : Li →+* Ki) : Li →* Ki)).isOfFinOrder hw)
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
  refine ⟨τ₀e, fun x ↦ (hτ₀ x).symm, fun x ↦ ?_⟩
  have hζ : jL (ψf x / Units.map ((τ₀e : K →+* L) : K →* L) x ^ (ε : ℤ)) = u x := by
    rw [map_div, map_zpow, hτ₀e]
  rw [← orderOf_pos_iff, ← orderOf_injective jL hjL, hζ]
  exact (hu x).orderOf_pos

omit [PerfectRing Li p] in
include p in
/-- Step 6 of `notes/integral.md`, Theorem Z2: if `[ψ x] = ε [τ x]` for all `x` and `ψ` is
surjective, then `τ` restricts to an isomorphism `τ₀ : K ≅ L`, and `ψ x = ζ x * τ₀ x ^ ε` with `ζ`
taking values of finite order. -/
theorem exists_restrict {ε : ℤˣ} (h : Rel ψ τ (ε : ℚ)) (hψ : Function.Surjective ψ) :
    ∃ (τ₀ : K ≃+* L) (ζ : Kˣ →* Lˣ), (∀ x, IsOfFinOrder (ζ x)) ∧
      ∀ x, ψ x = ζ x * Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ) := by
  obtain ⟨τ₀, -, hτ₀⟩ :=
    exists_restrict_of_relFun (p := p) h.relFun (forall_exists_cls_eq_of_surjective hψ)
  refine ⟨τ₀, ψ / (zpowGroupHom (ε : ℤ)).comp (Units.map ((τ₀ : K →+* L) : K →* L)),
    fun x ↦ hτ₀ x, fun x ↦ ?_⟩
  rw [MonoidHom.div_apply, MonoidHom.comp_apply, zpowGroupHom_apply]
  exact (div_mul_cancel (ψ x) (Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ))).symm

end IntegralSharp

namespace MilnorK

open IntegralSharp

variable {K L : Type*} [Field K] [Field L]

/-- **Theorem D for the integral Milnor ring, sharp form** (integral corollary of Blueprint
Theorem D, Blueprint Theorem 11.7; `notes/integral.md`, Theorem Z2). Let `K` and `L` be fields each
containing two elements algebraically independent over the prime field, and
`φ : K^M_*(K) ≃ K^M_*(L)` a graded ring isomorphism of integral Milnor rings. Assume (ND): for every
prime `ℓ` different from the characteristic of `L` (that is, `(ℓ : L) ≠ 0`), the group `L^×/μ(L)` is
not `ℓ`-divisible, i.e. some `y ∈ L^×` is not of the form `η z ^ ℓ` with `η` a root of unity.

Then there are a field isomorphism `τ₀ : K ≅ L`, a sign `ε = ±1` and a homomorphism
`ζ : K^× → L^×` with values roots of unity such that `φ {x} = {ζ(x) τ₀(x) ^ ε}` for all
`x ∈ K^×`. In particular `K ≅ L` (not only `K^i ≅ L^i`), and the scalar of Theorem D is `±1`
(`integralTheoremD_sharp_rat`). -/
theorem integralTheoremD_sharp
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L))
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ)) :
    ∃ (τ₀ : K ≃+* L) (ε : ℤˣ) (ζ : Kˣ →* Lˣ), (∀ x, IsOfFinOrder (ζ x)) ∧
      ∀ x : Kˣ, φ (ι K (.ofMul x)) =
        ι L (.ofMul (ζ x * Units.map ((τ₀ : K →+* L) : K →* L) x ^ (ε : ℤ))) := by
  -- Theorem Z1 for the perfect closures inside algebraic closures
  let Ki := perfectClosure K (AlgebraicClosure K)
  let Li := perfectClosure L (AlgebraicClosure L)
  obtain ⟨τ, r, hr, h⟩ :=
    integralTheoremD_degOne hK hL φ hφ (ringExpChar K) Ki (ringExpChar L) Li
  -- the exponential characteristics agree, since `K^i ≅ L^i`
  have hp : ringExpChar K = ringExpChar L := by
    have : ExpChar Li (ringExpChar K) :=
      expChar_of_injective_ringHom (τ : Ki →+* Li).injective _
    exact ExpChar.eq this inferInstance
  have : ExpChar Ki (ringExpChar L) := hp ▸ (inferInstance : ExpChar Ki (ringExpChar K))
  have : IsPRadical (algebraMap K Ki) (ringExpChar L) :=
    hp ▸ (inferInstance : IsPRadical (algebraMap K Ki) (ringExpChar K))
  -- the degree one part `ψ : K^× ≅ L^×`
  let ψ : Kˣ →* Lˣ := MonoidHom.toAdditive.symm (degOne (φ : MilnorK K →+* MilnorK L))
  have hψ : Function.Surjective ψ := (hφ.degOne_bijective φ.bijective).2
  have hrel : Rel ψ τ r := h
  obtain ⟨ε, m, hεm⟩ := exists_eq_sign_mul_zpow (p := ringExpChar L) hrel hψ hr hND
  obtain ⟨τ', hτ'⟩ := exists_rel_sign (p := ringExpChar L) hrel hεm
  obtain ⟨τ₀, ζ, hζ, hψζ⟩ := exists_restrict (p := ringExpChar L) hτ' hψ
  refine ⟨τ₀, ε, ζ, hζ, fun x ↦ (hφ.apply_ι (.ofMul x)).trans ?_⟩
  rw [← hψζ x]
  rfl

/-- **Theorem D for the integral Milnor ring, sharp form, rationally** (integral corollary of
Blueprint Theorem D; `notes/integral.md`, Theorem Z2). Under the hypotheses of
`integralTheoremD_sharp`, there are a field isomorphism `τ₀ : K ≅ L` and a sign `ε = ±1` such that
`φ` and `ε^deg ∘ τ₀_*` agree after passing to the rational Milnor ring `𝒦_*(L)`: the ring
homomorphisms `K^M_*(K) → K^M_*(L) → 𝒦_*(L)` and `K^M_*(K) → 𝒦_*(K) → 𝒦_*(L)` (the last map
`ε^deg ∘ τ₀_*`) are equal. -/
theorem integralTheoremD_sharp_rat
    (hK : ∃ x : Fin 2 → K, AlgebraicIndependent (⊥ : Subfield K) x)
    (hL : ∃ x : Fin 2 → L, AlgebraicIndependent (⊥ : Subfield L) x)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L))
    (hND : ∀ ℓ : ℕ, ℓ.Prime → (ℓ : L) ≠ 0 → ∃ y : Lˣ, ∀ z : Lˣ, ¬IsOfFinOrder (y / z ^ ℓ)) :
    ∃ (τ₀ : K ≃+* L) (ε : ℤˣ),
      (toMilnorKQ L).comp (φ : MilnorK K →+* MilnorK L) =
        (MilnorKQ.degScale (⊥ : Subgroup Lˣ) (ε : ℚ)).toRingHom.comp
          ((MilnorKQ.map ((τ₀ : K →+* L)) bot_le).toRingHom.comp (toMilnorKQ K)) := by
  obtain ⟨τ₀, ε, ζ, hζ, hφζ⟩ := integralTheoremD_sharp hK hL φ hφ hND
  refine ⟨τ₀, ε, ringHom_ext fun x ↦ ?_⟩
  have hζ0 : cls (⊥ : Subgroup Lˣ) (.ofMul (ζ x)) = 0 := by
    obtain ⟨n, hn, hζn⟩ := isOfFinOrder_iff_pow_eq_one.1 (hζ x)
    exact (cls_eq_zero_iff _).2 ⟨n, hn, Subgroup.mem_bot.2 hζn⟩
  simp only [RingHom.comp_apply, RingHom.coe_coe, AlgHom.toRingHom_eq_coe, hφζ, toMilnorKQ_ι,
    MilnorKQ.map_ι, mapRingHom_cls, MilnorKQ.degScale_ι, cls_mul, cls_zpow, hζ0, zero_add]
  rw [← Int.cast_smul_eq_zsmul ℚ, map_smul]

end MilnorK

end MilnorAlgDep
