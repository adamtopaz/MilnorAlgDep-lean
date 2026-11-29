module

public import MilnorAlgDep.Kronecker.Rational.TamePair

/-!
# The constants, with rational coefficients

Rational form of Blueprint Proposition 9.14 (step 2 of the proof of the theorem for rational
function fields in the working notes): the proposition and its proof carry over to `ℚ`-linear maps
`ψ : K^×_ℚ → L^×_ℚ`. In particular, the hypothesis "`ψ` maps the constants onto the constants" of
the working notes is not needed.

Let `ψ : K^×_ℚ → L^×_ℚ` be rationally tame-compatible for curve data on `(L, l)` and
torsion-injective (`ψ [c] = 0` only for roots of unity), `K` of characteristic `0`, and
`M₀ = {x ∈ Kˣ | ψ [x] ∈ C_L} ∪ {0}` (`Kronecker.InConstQ l ψ`).

* (a) `M₀` contains the roots of unity (trivially: their classes vanish), and `1 - z ∈ M₀` for
  `z ∈ M₀` not a root of unity (`Kronecker.InConstQ.one_sub`).
* (b) `M₀` contains the algebraic closure of any subfield it contains
  (`Kronecker.InConstQ.of_isAlgebraic`).
* (c) If `M₀` contains an element which is not a root of unity, `M₀` is a subfield of `K`
  (`Kronecker.constSubfieldQ`) which is algebraically closed in `K`.
* (d) If `K` carries curve data with constants `k` algebraic over `ℚ`, `ψ [Kˣ] ⊄ C_L`, and some
  `z ∈ Kˣ` which is not a root of unity has `ψ [z] ∈ C_L`, then `ψ [x] ∈ C_L ↔ x ∈ k`
  (`Kronecker.map_mem_constSubmodule_iff`). For a `ℚ`-linear isomorphism both extra hypotheses
  hold (`Kronecker.map_mem_constSubmodule_iff_of_bijective`), and then `ψ (C_K) = C_L`
  (`Kronecker.map_mem_constSubmodule_iff_mem_of_bijective`).
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function VOf CurveData IntermediateField

section E5

variable {K L : Type*} [Field K] [Field L] {l : Subfield L} {Y : Type*}
  {ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)} {x y z : K}

/-- `x ∈ M₀ = {x ∈ Kˣ | ψ [x] ∈ C_L} ∪ {0}`. -/
def InConstQ (l : Subfield L) (ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)) (x : K) :
    Prop :=
  ∀ hx : x ≠ 0, ψ (cls ⊥ (.ofMul (Units.mk0 x hx))) ∈ constSubmodule l

theorem inConstQ_units {x : Kˣ} : InConstQ l ψ x ↔ ψ (cls ⊥ (.ofMul x)) ∈ constSubmodule l :=
  ⟨fun h ↦ by simpa using h x.ne_zero, fun h _ ↦ by simpa using h⟩

theorem inConstQ_zero : InConstQ l ψ (0 : K) := fun h ↦ absurd rfl h

theorem inConstQ_one : InConstQ l ψ (1 : K) := fun _ ↦ by
  rw [show Units.mk0 (1 : K) one_ne_zero = 1 from Units.ext rfl, cls_one, map_zero]
  exact zero_mem _

theorem InConstQ.mul (hx : InConstQ l ψ x) (hy : InConstQ l ψ y) : InConstQ l ψ (x * y) := by
  intro hxy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  rw [show Units.mk0 (x * y) hxy = Units.mk0 x hx0 * Units.mk0 y hy0 from Units.ext rfl, cls_mul,
    map_add]
  exact add_mem (hx hx0) (hy hy0)

theorem InConstQ.inv (hx : InConstQ l ψ x) : InConstQ l ψ x⁻¹ := by
  intro hx'
  have hx0 : x ≠ 0 := fun h ↦ hx' (by rw [h, inv_zero])
  rw [show Units.mk0 x⁻¹ hx' = (Units.mk0 x hx0)⁻¹ from Units.ext rfl, cls_inv, map_neg]
  exact neg_mem (hx hx0)

theorem InConstQ.div (hx : InConstQ l ψ x) (hy : InConstQ l ψ y) : InConstQ l ψ (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

/-- Rational form of **Blueprint Proposition 9.14 (a)**, first half: roots of unity are in `M₀`
(their classes vanish). -/
theorem inConstQ_of_pow_eq_one {x : Kˣ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    ψ (cls ⊥ (.ofMul x)) ∈ constSubmodule l := by
  rw [(cls_eq_zero_iff x).2 ⟨n, Nat.pos_of_ne_zero hn, by rw [hx]; exact Subgroup.one_mem _⟩,
    map_zero]
  exact zero_mem _

theorem inConstQ_neg_one : InConstQ l ψ (-1 : K) := fun _ ↦
  inConstQ_of_pow_eq_one (n := 2) two_ne_zero (Units.ext (by simp))

theorem InConstQ.neg (hx : InConstQ l ψ x) : InConstQ l ψ (-x) := by
  rw [neg_eq_neg_one_mul]
  exact inConstQ_neg_one.mul hx

variable {D : CurveData L l Y}
variable (hψ : IsRatTameCompatible D ψ)
  (hinj : ∀ c : Kˣ, ψ (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
include hψ hinj

/-- Rational form of **Blueprint Proposition 9.14 (a)**, second half: if `z ∈ M₀` is not a root of
unity, then `1 - z ∈ M₀`. At every point `P`, `m_P (ψ [z]) = 0`, so the tame relation reads
`m_P (ψ [1 - z]) • u_P (ψ [z]) = 0`; and `u_P (ψ [z]) ≠ 0` because `u_P` is injective on `C_L`
and `ψ [z] ≠ 0`. So `ψ [1 - z]` has no zeros or poles, and it is a rational constant. -/
theorem InConstQ.one_sub (hz : InConstQ l ψ z) (hnt : NotTorsion z) : InConstQ l ψ (1 - z) := by
  rcases eq_or_ne z 0 with rfl | hz0
  · simpa using (inConstQ_one : InConstQ l ψ (1 : K))
  intro h1z
  set u := Units.mk0 z hz0
  have hu : ψ (cls ⊥ (.ofMul u)) ∈ constSubmodule l := hz hz0
  have h1u : (1 : K) - u ≠ 0 := h1z
  refine mem_constSubmodule_of_forall_ordQ_eq_zero (D := D) fun P ↦ ?_
  have h := hψ P u h1u
  rw [ordQ_eq_zero_of_mem hu, zero_smul] at h
  rcases smul_eq_zero.1 h with h | h
  · exact h
  · obtain ⟨n, hn, hun⟩ := hinj u (eq_zero_of_unitQ_eq_zero hu h)
    exact absurd (by simpa [u] using congrArg Units.val hun) (hnt n hn)

/-- Rational form of **Blueprint Proposition 9.14 (b)**: if a subfield `F` is contained in `M₀`,
so is the algebraic closure of `F` in `K`. -/
theorem InConstQ.of_isAlgebraic [CharZero K] {F : Subfield K} (hF : ∀ c ∈ F, InConstQ l ψ c)
    (hx : IsAlgebraic F x) : InConstQ l ψ x := by
  intro hx0
  refine mem_constSubmodule_of_forall_ordQ_eq_zero (D := D) fun P ↦ ?_
  exact ordQ_map_eq_zero_of_isAlgebraic hψ (fun c hc ↦ inConstQ_units.1 (hF c hc))
    (fun c _ h ↦ hinj c h) (x := Units.mk0 x hx0) (by simpa using hx)

/-- Rational form of Blueprint Proposition 9.14 (c), the field structure: `M₀` is closed under
addition as soon as `1 - w ∈ M₀` for every root of unity `w ≠ 1`. -/
theorem InConstQ.add (h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConstQ l ψ (1 - w))
    (hx : InConstQ l ψ x) (hy : InConstQ l ψ y) : InConstQ l ψ (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rwa [zero_add]
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy]
    exact inConstQ_zero
  set w := -y / x
  have hw : InConstQ l ψ w := hy.neg.div hx
  have hw1 : w ≠ 1 := by
    intro h
    apply hxy
    have : -y = x := by rw [div_eq_one_iff_eq hx0] at h; exact h
    rw [← this]
    ring
  have h1w' : InConstQ l ψ (1 - w) := by
    by_cases hnt : NotTorsion w
    · exact hw.one_sub hψ hinj hnt
    · exact h1w w hw1 hnt
  have : x + y = x * (1 - w) := by
    simp only [w]
    field_simp
    ring
  rw [this]
  exact hx.mul h1w'

/-- Rational form of **Blueprint Proposition 9.14 (c)**: if `1 - w ∈ M₀` for every root of unity
`w ≠ 1`, then `M₀` is a subfield of `K`. -/
def constSubfieldQ (h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConstQ l ψ (1 - w)) :
    Subfield K where
  carrier := {x | InConstQ l ψ x}
  mul_mem' := InConstQ.mul
  one_mem' := inConstQ_one
  add_mem' := InConstQ.add hψ hinj h1w
  zero_mem' := inConstQ_zero
  neg_mem' := InConstQ.neg
  inv_mem' _ := InConstQ.inv

theorem mem_constSubfieldQ {h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConstQ l ψ (1 - w)} :
    x ∈ constSubfieldQ hψ hinj h1w ↔ InConstQ l ψ x := Iff.rfl

/-- Rational form of **Blueprint Proposition 9.14 (c)**, algebraic closedness: `M₀` is
algebraically closed in `K`. -/
theorem mem_constSubfieldQ_of_isAlgebraic [CharZero K]
    {h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConstQ l ψ (1 - w)}
    (hx : IsAlgebraic (constSubfieldQ hψ hinj h1w) x) : x ∈ constSubfieldQ hψ hinj h1w :=
  InConstQ.of_isAlgebraic hψ hinj (fun _ hc ↦ hc) hx

/-! #### The rational numbers lie in `M₀` -/

section Rat

variable [CharZero K]

/-- Proof of the rational form of Blueprint Proposition 9.14 (c): `2 ∈ M₀` if `M₀` contains an
element which is not a root of unity (this uses the number lemma, Blueprint Lemma 9.13). -/
theorem inConstQ_two (hz0 : z ≠ 0) (hz : InConstQ l ψ z) (hnt : NotTorsion z) :
    InConstQ l ψ (2 : K) := by
  have step (y : K) (hy0 : y ≠ 0) (hy : InConstQ l ψ y) (hyt : NotTorsion y)
      (hw : NotTorsion ((1 - y) / (1 + y))) : InConstQ l ψ (2 : K) := by
    have hy1 : 1 + y ≠ 0 := by
      intro h
      apply hyt.neg 1 one_ne_zero
      rw [pow_one]
      linear_combination -h
    have h1 : InConstQ l ψ (1 - y) := hy.one_sub hψ hinj hyt
    have h2 : InConstQ l ψ (1 + y) := by
      simpa using hy.neg.one_sub hψ hinj hyt.neg
    have h3 := (h1.div h2).one_sub hψ hinj hw
    have : (2 : K) = (1 - (1 - y) / (1 + y)) * (1 + y) / y := by
      field_simp
      ring
    rw [this]
    exact (h3.mul h2).div hy
  by_contra h2
  have hz2 : InConstQ l ψ (z ^ 2) := by rw [sq]; exact hz.mul hz
  have ht₁ : ¬ NotTorsion ((1 - z) / (1 + z)) := fun h ↦ h2 (step z hz0 hz hnt h)
  have ht₂ : ¬ NotTorsion ((1 - z ^ 2) / (1 + z ^ 2)) := fun h ↦
    h2 (step _ (pow_ne_zero 2 hz0) hz2 hnt.sq h)
  simp only [NotTorsion, not_forall, not_not] at ht₁ ht₂
  obtain ⟨a, ha, h₁⟩ := ht₁
  obtain ⟨b, hb, h₂⟩ := ht₂
  exact hz0 (eq_zero_of_div_pow_eq_one ha hb h₁ h₂)

theorem inConstQ_natCast (hz0 : z ≠ 0) (hz : InConstQ l ψ z) (hnt : NotTorsion z) (n : ℕ) :
    InConstQ l ψ (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact inConstQ_zero
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simpa using inConstQ_one
      · simpa [one_add_one_eq_two] using inConstQ_two hψ hinj hz0 hz hnt
    · have := ih.neg.one_sub hψ hinj (notTorsion_neg_natCast h)
      simpa [add_comm] using this

theorem inConstQ_intCast (hz0 : z ≠ 0) (hz : InConstQ l ψ z) (hnt : NotTorsion z) (n : ℤ) :
    InConstQ l ψ (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [Int.cast_natCast]
    exact inConstQ_natCast hψ hinj hz0 hz hnt m
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (inConstQ_natCast hψ hinj hz0 hz hnt m).neg

theorem inConstQ_ratCast (hz0 : z ≠ 0) (hz : InConstQ l ψ z) (hnt : NotTorsion z) (q : ℚ) :
    InConstQ l ψ (q : K) := by
  rw [Rat.cast_def]
  exact (inConstQ_intCast hψ hinj hz0 hz hnt _).div (inConstQ_natCast hψ hinj hz0 hz hnt _)

/-- Rational form of Blueprint Proposition 9.14 (c): if `M₀` contains an element which is not a
root of unity, it contains every element of `K` algebraic over `ℚ`. -/
theorem InConstQ.of_isAlgebraic_rat (hz0 : z ≠ 0) (hz : InConstQ l ψ z) (hnt : NotTorsion z)
    (hx : IsAlgebraic ℚ x) : InConstQ l ψ x := by
  set F := (algebraMap ℚ K).fieldRange
  refine InConstQ.of_isAlgebraic hψ hinj (F := F) (fun c hc ↦ ?_) ?_
  · obtain ⟨q, rfl⟩ := hc
    exact inConstQ_ratCast hψ hinj hz0 hz hnt q
  · exact isAlgebraic_of_ringHom (algebraMap ℚ K).rangeRestrictField
      (algebraMap ℚ K).rangeRestrictField.injective (fun _ ↦ rfl) hx

/-- The hypothesis of `constSubfieldQ` holds if `M₀` contains an element which is not a root of
unity: roots of unity are algebraic over `ℚ`. -/
theorem one_sub_inConstQ_of_torsion (hz0 : z ≠ 0) (hz : InConstQ l ψ z) (hnt : NotTorsion z) :
    ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConstQ l ψ (1 - w) := by
  intro w _ hw
  simp only [NotTorsion, not_forall, not_not] at hw
  obtain ⟨n, hn, hwn⟩ := hw
  refine InConstQ.of_isAlgebraic_rat hψ hinj hz0 hz hnt ?_
  have hint : IsIntegral ℚ w :=
    ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn, by simp [hwn]⟩
  exact (isIntegral_one.sub hint).isAlgebraic

end Rat

end E5

/-! ### Rational form of Blueprint Proposition 9.14 (d) -/

section E6

variable {K L : Type*} [Field K] [Field L] [CharZero K] {k : Subfield K} {l : Subfield L}
  {X Y : Type*} (DK : CurveData K k X) {DL : CurveData L l Y}
  {ψ : VOf (⊥ : Subgroup Kˣ) →ₗ[ℚ] VOf (⊥ : Subgroup Lˣ)}
  (hψ : IsRatTameCompatible DL ψ)
  (hinj : ∀ c : Kˣ, ψ (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
  {h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConstQ l ψ (1 - w)}

include hψ hinj DK

/-- A subfield of `K` containing `k`, algebraically closed in `K`, is `k` or `K`
(`trdeg (K | k) ≤ 1` and `k` is algebraically closed in `K`). -/
theorem constSubfieldQ_eq_or (hk : k ≤ constSubfieldQ hψ hinj h1w) :
    constSubfieldQ hψ hinj h1w = k ∨ ∀ x : K, InConstQ l ψ x := by
  by_cases h : ∃ x, x ∈ constSubfieldQ hψ hinj h1w ∧ x ∉ k
  · obtain ⟨x, hxM, hxk⟩ := h
    refine Or.inr fun y ↦ mem_constSubfieldQ_of_isAlgebraic hψ hinj (h1w := h1w) ?_
    exact isAlgebraic_of_not_algebraicIndependent hk hxM
      (fun h ↦ hxk (DK.mem_of_isAlgebraic h)) (DK.not_algebraicIndependent x y)
  · push Not at h
    exact Or.inl (le_antisymm h hk)

/-- **Rational form of Blueprint Proposition 9.14 (d)**. Let `K` carry curve data with constants
`k` algebraic over `ℚ`, and `ψ : K^×_ℚ → L^×_ℚ` rationally tame-compatible and torsion-injective,
with `ψ [Kˣ] ⊄ C_L` and some `z ∈ Kˣ` which is not a root of unity with `ψ [z] ∈ C_L`. Then
`ψ [x] ∈ C_L ↔ x ∈ k`. -/
theorem map_mem_constSubmodule_iff (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c)
    (hsurj : ∃ x : Kˣ, ψ (cls ⊥ (.ofMul x)) ∉ constSubmodule l)
    {z : Kˣ} (hz : ψ (cls ⊥ (.ofMul z)) ∈ constSubmodule l) (hnt : NotTorsion (z : K)) (x : Kˣ) :
    ψ (cls ⊥ (.ofMul x)) ∈ constSubmodule l ↔ (x : K) ∈ k := by
  have hz' : InConstQ l ψ (z : K) := inConstQ_units.2 hz
  have h1w := one_sub_inConstQ_of_torsion hψ hinj z.ne_zero hz' hnt
  have hk : k ≤ constSubfieldQ hψ hinj h1w := fun c hc ↦
    InConstQ.of_isAlgebraic_rat hψ hinj z.ne_zero hz' hnt (hkQ c hc)
  rcases constSubfieldQ_eq_or DK hψ hinj hk with h | h
  · rw [← inConstQ_units, ← mem_constSubfieldQ hψ hinj (h1w := h1w), h]
  · obtain ⟨x₀, hx₀⟩ := hsurj
    exact absurd (inConstQ_units.1 (h x₀)) hx₀

end E6

/-! ### `ℚ`-linear isomorphisms -/

section Bijective

variable {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] {k : Subfield K}
  {l : Subfield L} {X Y : Type*}

/-- `2` is not a root of unity in a field of characteristic `0`. -/
theorem notTorsion_two {F : Type*} [Field F] [CharZero F] : NotTorsion (2 : F) := by
  intro n hn h
  have h' : ((2 : ℕ) : F) ^ n = ((1 : ℕ) : F) := by exact_mod_cast h
  rw [← Nat.cast_pow, Nat.cast_inj] at h'
  have := Nat.one_lt_two_pow hn
  omega

/-- A class `[c]` vanishes in `L^×_ℚ` if and only if `c` is a root of unity. -/
theorem cls_bot_eq_zero_iff {F : Type*} [Field F] (c : Fˣ) :
    cls (⊥ : Subgroup Fˣ) (.ofMul c) = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1 := by
  rw [cls_eq_zero_iff]
  simp only [Subgroup.mem_bot, Nat.pos_iff_ne_zero]

omit [CharZero K] in
/-- A class `[c]` lies in `C_K` if and only if `c` is a constant, when the constants of curve data
are concerned (they are algebraically closed in `K`). -/
theorem cls_mem_constSubmodule_iff (DK : CurveData K k X) (c : Kˣ) :
    cls ⊥ (.ofMul c) ∈ constSubmodule k ↔ (c : K) ∈ k := by
  refine ⟨fun h ↦ ?_, cls_mem_constSubmodule⟩
  obtain ⟨n, hn, hcn⟩ := cls_mem_constSubmodule_iff_pow.1 h
  refine DK.mem_of_isAlgebraic ⟨Polynomial.X ^ n - Polynomial.C ⟨_, hcn⟩, ?_, ?_⟩
  · exact Polynomial.X_pow_sub_C_ne_zero hn _
  · simp only [map_sub, Polynomial.aeval_X_pow, Polynomial.aeval_C]
    exact sub_self _

variable (DL : CurveData L l Y) (ψ : VOf (⊥ : Subgroup Kˣ) ≃ₗ[ℚ] VOf (⊥ : Subgroup Lˣ))

/-- **Rational form of Blueprint Proposition 9.14 (d)** for a `ℚ`-linear isomorphism
`ψ : K^×_ℚ ≃ L^×_ℚ` which is rationally tame-compatible, `k` algebraic over `ℚ`: `ψ [x] ∈ C_L` if
and only if `x ∈ k`. -/
theorem map_mem_constSubmodule_iff_of_bijective (DK : CurveData K k X)
    (hψ : IsRatTameCompatible DL ψ.toLinearMap) (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c) (x : Kˣ) :
    ψ (cls ⊥ (.ofMul x)) ∈ constSubmodule l ↔ (x : K) ∈ k := by
  have hinj : ∀ c : Kˣ, ψ.toLinearMap (cls ⊥ (.ofMul c)) = 0 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1 :=
    fun c hc ↦ (cls_bot_eq_zero_iff c).1 (ψ.map_eq_zero_iff.1 hc)
  -- an element whose class is mapped to a rational multiple of `[2]`
  have h2 : (2 : L) ≠ 0 := two_ne_zero
  obtain ⟨n, z, hn, hz⟩ := exists_nsmul_eq_cls (ψ.symm (cls ⊥ (.ofMul (Units.mk0 2 h2))))
  have hψz : ψ (cls ⊥ (.ofMul z)) = n • cls ⊥ (.ofMul (Units.mk0 2 h2)) := by
    rw [← hz, map_nsmul, LinearEquiv.apply_symm_apply]
  have hzC : ψ.toLinearMap (cls ⊥ (.ofMul z)) ∈ constSubmodule l := by
    change ψ (cls ⊥ (.ofMul z)) ∈ _
    rw [hψz]
    exact Submodule.smul_of_tower_mem _ n
      (cls_mem_constSubmodule (by rw [Units.val_mk0]; exact_mod_cast natCast_mem l 2))
  have hnt : NotTorsion (z : K) := by
    intro m hm hzm
    have hz1 : cls (⊥ : Subgroup Kˣ) (.ofMul z) = 0 :=
      (cls_bot_eq_zero_iff z).2 ⟨m, hm, Units.ext (by simpa using hzm)⟩
    rw [hz1, map_zero, eq_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_eq_zero] at hψz
    obtain ⟨j, hj, h2j⟩ := (cls_bot_eq_zero_iff _).1
      (hψz.resolve_left (by exact_mod_cast hn.ne'))
    exact notTorsion_two j hj (by simpa using congrArg Units.val h2j)
  -- `ψ [Kˣ] ⊄ C_L`: a uniformizer at a point has a non-constant class
  have hsurj : ∃ x : Kˣ, ψ.toLinearMap (cls ⊥ (.ofMul x)) ∉ constSubmodule l := by
    obtain ⟨P⟩ := DL.nonempty
    obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DL) P
    obtain ⟨m, x, hm, hx⟩ := exists_nsmul_eq_cls (ψ.symm (cls ⊥ (.ofMul (Units.mk0 ϖ hϖ0))))
    refine ⟨x, fun hC ↦ ?_⟩
    have h' : ψ (cls ⊥ (.ofMul x)) = m • cls ⊥ (.ofMul (Units.mk0 ϖ hϖ0)) := by
      rw [← hx, map_nsmul, LinearEquiv.apply_symm_apply]
    have := ordQ_eq_zero_of_mem (D := DL) (P := P) hC
    change DL.ordQ P (ψ _) = 0 at this
    rw [h', map_nsmul, ordQ_cls, Units.val_mk0, hϖ, Int.cast_one, nsmul_eq_mul, mul_one] at this
    exact hm.ne' (by exact_mod_cast this)
  exact map_mem_constSubmodule_iff DK hψ hinj hkQ hsurj hzC hnt x

/-- **`ψ (C_K) = C_L`**: under the hypotheses of `map_mem_constSubmodule_iff_of_bijective`, a
class `v ∈ K^×_ℚ` is a rational constant if and only if `ψ v` is. -/
theorem map_mem_constSubmodule_iff_mem_of_bijective (DK : CurveData K k X)
    (hψ : IsRatTameCompatible DL ψ.toLinearMap) (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c)
    (v : VOf (⊥ : Subgroup Kˣ)) :
    ψ v ∈ constSubmodule l ↔ v ∈ constSubmodule k := by
  obtain ⟨n, x, hn, hv⟩ := exists_nsmul_eq_cls v
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv' : v = (n : ℚ)⁻¹ • cls ⊥ (.ofMul x) := by
    rw [← hv, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  rw [hv', map_smul, Submodule.smul_mem_iff _ (inv_ne_zero hn'),
    Submodule.smul_mem_iff _ (inv_ne_zero hn'),
    map_mem_constSubmodule_iff_of_bijective DL ψ DK hψ hkQ, cls_mem_constSubmodule_iff DK]

end Bijective

end Kronecker

end MilnorAlgDep
