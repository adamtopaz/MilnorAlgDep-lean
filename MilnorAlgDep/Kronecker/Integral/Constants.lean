module

public import MilnorAlgDep.Kronecker.Integral.TamePair
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The constants

Kronecker programme, integral theorem for function fields of curves (issue #35), R5
Proposition 4.1 (items E4, E5, E6 of R5 §9): constants without `K`-theory.

Let `ψ : Kˣ →* Lˣ` be tame-compatible for curve data on `(L, l)` and torsion-injective, `K` of
characteristic `0`, and `M₀ = ψ⁻¹(lˣ) ∪ {0}` (`Kronecker.InConst l ψ`).

* E4 (`Kronecker.eq_zero_of_div_pow_eq_one`): the number lemma.
* E5 (R5 Proposition 4.1 (a)–(c)): `M₀` contains the roots of unity, `1 - z ∈ M₀` for `z ∈ M₀`
  not a root of unity, `M₀` contains the algebraic closure of any subfield it contains
  (`Kronecker.InConst.of_isAlgebraic`); if `M₀` contains an element which is not a root of unity,
  `M₀` is a subfield of `K` (`Kronecker.constSubfield`) which is algebraically closed in `K`.
* E6 (R5 Proposition 4.1 (d), (d')): if `K` carries curve data with constants `k` algebraic over
  `ℚ`, and `ψ (Kˣ) ⊄ lˣ`, then `ψ⁻¹ (lˣ) = kˣ` (`Kronecker.map_mem_iff_mem`); the same if instead
  `ψ (kˣ) ⊆ lˣ` (`Kronecker.map_mem_iff_mem_of_le`).
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function CurveData IntermediateField

/-! ### General algebra -/

section General

variable {K : Type*} [Field K]

-- TODO(move): general algebra.
/-- Algebraicity is inherited along an injective ring homomorphism compatible with the structure
maps. -/
theorem isAlgebraic_of_ringHom {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R A] [Algebra S A] (f : R →+* S) (hf : Injective f)
    (hcomp : ∀ r, algebraMap S A (f r) = algebraMap R A r) {y : A} (hy : IsAlgebraic R y) :
    IsAlgebraic S y := by
  obtain ⟨p, hp0, hp⟩ := hy
  refine ⟨p.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap S A).comp f = algebraMap R A := RingHom.ext hcomp
  rw [this]
  exact hp

-- TODO(move): general algebra.
/-- A valuation subring containing a subfield `F` contains every element algebraic over `F`. -/
theorem mem_valuationSubring_of_isAlgebraic {O : ValuationSubring K} {F : Subfield K}
    (hF : ∀ c ∈ F, c ∈ O) {x : K} (hx : IsAlgebraic F x) : x ∈ O := by
  have hxF : IsIntegral F x := hx.isIntegral
  have hle : F.toSubring ≤ O.toSubring := fun c hc ↦ hF c hc
  have hxO : IsIntegral O x := by
    obtain ⟨p, hp, hpx⟩ := hxF
    refine ⟨p.map (Subring.inclusion hle), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hpx
  exact IsIntegrallyClosed.isIntegral_iff.1 hxO |>.elim fun r hr ↦ hr ▸ r.property

-- TODO(move): general algebra.
/-- If `x` is transcendental over `k` and `x, y` are algebraically dependent over `k`, then `y`
is algebraic over every subfield containing `k` and `x`. -/
theorem isAlgebraic_of_not_algebraicIndependent {k F : Subfield K} (hkF : k ≤ F) {x y : K}
    (hxF : x ∈ F) (hx : Transcendental k x) (h : ¬ AlgebraicIndependent k ![x, y]) :
    IsAlgebraic F y := by
  have hy : IsAlgebraic (Algebra.adjoin k {x}) y := by
    by_contra hy
    apply h
    have hs : AlgebraicIndepOn k ![x, y] {0} := by
      unfold AlgebraicIndepOn
      exact algebraicIndependent_unique_type_iff.2 hx
    have := hs.insert (i := 1) (by rw [Set.image_singleton]; exact hy)
    have huniv : insert (1 : Fin 2) {0} = Set.univ := by
      ext i
      fin_cases i <;> simp
    rw [huniv] at this
    exact AlgebraicIndepOn.univ.mp this
  let F' : Subalgebra k K :=
    { F.toSubring with algebraMap_mem' := fun c ↦ hkF c.property }
  have hle : Algebra.adjoin k {x} ≤ F' :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (show x ∈ F' from hxF))
  let f : Algebra.adjoin k {x} →+* F :=
    { toFun := fun r ↦ ⟨r, hle r.property⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hf : Injective f := fun a b h ↦ Subtype.ext (congrArg Subtype.val h :)
  exact isAlgebraic_of_ringHom f hf (fun _ ↦ rfl) hy

end General

/-- The constants of curve data are algebraically closed in `K`: an element algebraic over `k`
has neither zeros nor poles, so it lies in `k` by (C1). -/
theorem CurveData.mem_of_isAlgebraic {K : Type*} [Field K] {k : Subfield K} {X : Type*}
    (D : CurveData K k X) {x : K} (hx : IsAlgebraic k x) : x ∈ k := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact zero_mem k
  refine D.mem_of_forall_v_eq_one hx0 fun Q ↦ ?_
  have hk : ∀ c ∈ k, c ∈ (D.v Q).valuationSubring := fun c hc ↦ by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact zero_mem _
    · exact (Valuation.mem_valuationSubring_iff _ _).2 (D.v_eq_one_of_mem Q hc hc0).le
  have h1 := (Valuation.mem_valuationSubring_iff _ _).1 (mem_valuationSubring_of_isAlgebraic hk hx)
  have h2 := (Valuation.mem_valuationSubring_iff _ _).1
    (mem_valuationSubring_of_isAlgebraic hk hx.inv)
  rw [map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ (pos_iff_ne_zero.2 (v_ne_zero hx0))).1 h2)

/-! ### E4: the number lemma -/

lemma re_eq_zero_of_div_pow_eq_one {u : ℂ} {n : ℕ} (hn : n ≠ 0)
    (h : ((1 - u) / (1 + u)) ^ n = 1) : u.re = 0 := by
  have h1u : 1 + u ≠ 0 := by
    intro h0
    rw [h0, div_zero, zero_pow hn] at h
    exact zero_ne_one h
  have hnorm := Complex.norm_eq_one_of_pow_eq_one h hn
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 h1u)] at hnorm
  have := congrArg (· ^ 2) hnorm
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.one_re, Complex.sub_im, Complex.add_im, Complex.one_im] at this
  nlinarith

/-- **R5 E4**, the number lemma (Kronecker programme, integral theorem; issue #35): in a field of
characteristic `0`, if `(1 - z) / (1 + z)` and `(1 - z²) / (1 + z²)` are roots of unity, then
`z = 0`. In a complex embedding, `|1 - z| = |1 + z|` and `|1 - z²| = |1 + z²|`, so
`Re z = Re z² = 0`. -/
theorem eq_zero_of_div_pow_eq_one {F : Type*} [Field F] [CharZero F] {z : F} {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (h₁ : ((1 - z) / (1 + z)) ^ a = 1)
    (h₂ : ((1 - z ^ 2) / (1 + z ^ 2)) ^ b = 1) : z = 0 := by
  set w := (1 - z) / (1 + z) with hw
  have h1z : 1 + z ≠ 0 := by
    intro h0
    rw [hw, h0, div_zero, zero_pow ha] at h₁
    exact zero_ne_one h₁
  have hint : IsIntegral ℚ w :=
    ⟨Polynomial.X ^ a - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 ha, by simp [h₁]⟩
  have : FiniteDimensional ℚ ℚ⟮w⟯ := adjoin.finiteDimensional hint
  let φ : ℚ⟮w⟯ →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let w' : ℚ⟮w⟯ := ⟨w, mem_adjoin_simple_self ℚ w⟩
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hz : z = (1 - w) / (1 + w) := by
    rw [hw]
    field_simp
    ring
  let g : ℚ⟮w⟯ := (1 - w') / (1 + w')
  have hg : (g : F) = z := by
    rw [hz]
    simp [g, w']
  have hg₁ : ((1 - g) / (1 + g)) ^ a = 1 := Subtype.ext (by simpa [hg] using h₁)
  have hg₂ : ((1 - g ^ 2) / (1 + g ^ 2)) ^ b = 1 := Subtype.ext (by simpa [hg] using h₂)
  have hc : φ g = 0 := by
    have e₁ := congrArg φ hg₁
    have e₂ := congrArg φ hg₂
    simp only [map_pow, map_div₀, map_sub, map_add, map_one] at e₁ e₂
    have h1 := re_eq_zero_of_div_pow_eq_one ha e₁
    have h2 := re_eq_zero_of_div_pow_eq_one hb e₂
    rw [sq, Complex.mul_re, h1] at h2
    have him : (φ g).im = 0 := by nlinarith
    exact Complex.ext h1 him
  have : g = 0 := (map_eq_zero_iff φ φ.toRingHom.injective).1 hc
  rw [← hg, this]
  rfl

/-! ### E5: R5 Proposition 4.1 (a)–(c) -/

section E5

variable {K L : Type*} [Field K] [Field L] {l : Subfield L} {Y : Type*} {ψ : Kˣ →* Lˣ}
  {x y z : K}

/-- `x ∈ M₀ = ψ⁻¹(lˣ) ∪ {0}`. -/
def InConst (l : Subfield L) (ψ : Kˣ →* Lˣ) (x : K) : Prop :=
  ∀ hx : x ≠ 0, (ψ (Units.mk0 x hx) : L) ∈ l

/-- `x` is not a root of unity. -/
def NotTorsion (x : K) : Prop := ∀ n : ℕ, n ≠ 0 → x ^ n ≠ 1

theorem inConst_units {x : Kˣ} : InConst l ψ x ↔ (ψ x : L) ∈ l :=
  ⟨fun h ↦ by simpa using h x.ne_zero, fun h _ ↦ by simpa using h⟩

theorem inConst_zero : InConst l ψ (0 : K) := fun h ↦ absurd rfl h

theorem inConst_one : InConst l ψ (1 : K) := fun _ ↦ by
  rw [show Units.mk0 (1 : K) one_ne_zero = 1 from Units.ext rfl, map_one, Units.val_one]
  exact one_mem l

theorem InConst.mul (hx : InConst l ψ x) (hy : InConst l ψ y) : InConst l ψ (x * y) := by
  intro hxy
  have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy
  have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy
  rw [show Units.mk0 (x * y) hxy = Units.mk0 x hx0 * Units.mk0 y hy0 from Units.ext rfl, map_mul,
    Units.val_mul]
  exact mul_mem (hx hx0) (hy hy0)

theorem InConst.inv (hx : InConst l ψ x) : InConst l ψ x⁻¹ := by
  intro hx'
  have hx0 : x ≠ 0 := fun h ↦ hx' (by rw [h, inv_zero])
  rw [show Units.mk0 x⁻¹ hx' = (Units.mk0 x hx0)⁻¹ from Units.ext rfl, map_inv,
    Units.val_inv_eq_inv_val]
  exact inv_mem (hx hx0)

theorem InConst.div (hx : InConst l ψ x) (hy : InConst l ψ y) : InConst l ψ (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

theorem NotTorsion.ne_zero' (hx : NotTorsion x) : x ≠ 1 := fun h ↦ hx 1 one_ne_zero (by simp [h])

theorem NotTorsion.neg (hx : NotTorsion x) : NotTorsion (-x) := fun n hn h ↦
  hx (2 * n) (by omega) (by rw [pow_mul, ← neg_sq x, ← pow_mul, pow_mul', h, one_pow])

theorem NotTorsion.sq (hx : NotTorsion x) : NotTorsion (x ^ 2) := fun n hn h ↦
  hx (2 * n) (by omega) (by rwa [pow_mul])

/-- **R5 Proposition 4.1 (a)**, first half (Kronecker programme, integral theorem; issue #35):
roots of unity are in `M₀`. -/
theorem inConst_of_pow_eq_one (D : CurveData L l Y) {x : Kˣ} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n = 1) :
    (ψ x : L) ∈ l := by
  refine D.mem_of_forall_v_eq_one (ψ x).ne_zero fun P ↦ ?_
  rw [← ord_eq_zero_iff (ψ x).ne_zero]
  have := congrArg (fun y : Lˣ ↦ D.ord P (y : L)) (congrArg ψ hx)
  simp only [map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one, ord_one] at this
  rw [← zpow_natCast, ord_zpow] at this
  exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hn)

theorem inConst_neg_one (D : CurveData L l Y) : InConst l ψ (-1 : K) := by
  intro h
  exact inConst_of_pow_eq_one D (n := 2) two_ne_zero (Units.ext (by simp))

theorem InConst.neg (D : CurveData L l Y) (hx : InConst l ψ x) : InConst l ψ (-x) := by
  rw [neg_eq_neg_one_mul]
  exact (inConst_neg_one D).mul hx

variable {D : CurveData L l Y}
variable (hψ : IsTameCompatible D ψ) (hinj : ∀ c : Kˣ, ψ c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
include hψ hinj

/-- **R5 Proposition 4.1 (a)**, second half (Kronecker programme, integral theorem; issue #35):
if `z ∈ M₀` is not a root of unity, then `1 - z ∈ M₀`. At every point `P`, with `c = ψ z ∈ lˣ`,
the tame symbol of `{c, ψ (1 - z)}` is `c ^ ord_P (ψ (1 - z))`, a constant which is `≡ 1`, hence
`1`; as `c` is not a root of unity, `ord_P (ψ (1 - z)) = 0`. -/
theorem InConst.one_sub (hz : InConst l ψ z) (hnt : NotTorsion z) : InConst l ψ (1 - z) := by
  intro h1z
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  set u := Units.mk0 z hz0
  have hu : (ψ u : L) ∈ l := hz hz0
  have h1u : (1 : K) - u ≠ 0 := h1z
  refine D.mem_of_forall_v_eq_one (ψ _).ne_zero fun P ↦ ?_
  rw [← ord_eq_zero_iff (ψ _).ne_zero]
  have hm : D.ord P (ψ u : L) = 0 := ord_eq_zero_of_mem hu
  have h := hψ.tameUnit_mem_oneUnits P u h1u
  rw [tameUnit, hm, zero_mul, zpow_zero, one_mul, neg_zero, zpow_zero, mul_one] at h
  set n := D.ord P (ψ (Units.mk0 _ h1u) : L) with hn
  change n = 0
  have h1 : ψ (u ^ n) = 1 := by
    rw [map_zpow]
    refine eq_one_of_mem_oneUnits h ?_
    rw [Units.val_zpow_eq_zpow_val]
    exact Subfield.zpow_mem l hu n
  obtain ⟨N, hN, huN⟩ := hinj _ h1
  by_contra hn0
  have hpow : (u ^ n.natAbs) ^ N = 1 := by
    rcases Int.natAbs_eq n with h' | h'
    · rw [← zpow_natCast u, ← h']
      exact huN
    · have h'' : u ^ n = (u ^ n.natAbs)⁻¹ := by
        conv_lhs => rw [h']
        rw [zpow_neg, zpow_natCast]
      have : u ^ n.natAbs = (u ^ n)⁻¹ := by rw [h'', inv_inv]
      rw [this, inv_pow, huN, inv_one]
  refine hnt (n.natAbs * N) (Nat.mul_ne_zero (Int.natAbs_ne_zero.2 hn0) hN) ?_
  · have := congrArg Units.val hpow
    rw [← pow_mul] at this
    simpa [u] using this

/-- **R5 Proposition 4.1 (b)** (Kronecker programme, integral theorem; issue #35): if a subfield
`F` is contained in `M₀`, so is the algebraic closure of `F` in `K`. -/
theorem InConst.of_isAlgebraic [CharZero K] {F : Subfield K} (hF : ∀ c ∈ F, InConst l ψ c)
    (hx : IsAlgebraic F x) : InConst l ψ x := by
  intro hx0
  refine D.mem_of_forall_v_eq_one (ψ _).ne_zero fun P ↦ ?_
  rw [← ord_eq_zero_iff (ψ _).ne_zero]
  exact ord_map_eq_zero_of_isAlgebraic hψ (fun c hc ↦ inConst_units.1 (hF c hc))
    (fun c _ h ↦ hinj c h) (x := Units.mk0 x hx0) (by simpa using hx)

/-- R5 Proposition 4.1 (c), the field structure: `M₀` is closed under addition as soon as
`1 - w ∈ M₀` for every root of unity `w ≠ 1`. -/
theorem InConst.add (h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConst l ψ (1 - w))
    (hx : InConst l ψ x) (hy : InConst l ψ y) : InConst l ψ (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rwa [zero_add]
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy]
    exact inConst_zero
  set w := -y / x
  have hw : InConst l ψ w := (hy.neg D).div hx
  have hw1 : w ≠ 1 := by
    intro h
    apply hxy
    have : -y = x := by rw [div_eq_one_iff_eq hx0] at h; exact h
    rw [← this]
    ring
  have h1w' : InConst l ψ (1 - w) := by
    by_cases hnt : NotTorsion w
    · exact hw.one_sub hψ hinj hnt
    · exact h1w w hw1 hnt
  have : x + y = x * (1 - w) := by
    simp only [w]
    field_simp
    ring
  rw [this]
  exact hx.mul h1w'

/-- **R5 Proposition 4.1 (c)** (Kronecker programme, integral theorem; issue #35): if
`1 - w ∈ M₀` for every root of unity `w ≠ 1`, then `M₀ = ψ⁻¹(lˣ) ∪ {0}` is a subfield of `K`. -/
def constSubfield (h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConst l ψ (1 - w)) : Subfield K where
  carrier := {x | InConst l ψ x}
  mul_mem' := InConst.mul
  one_mem' := inConst_one
  add_mem' := InConst.add hψ hinj h1w
  zero_mem' := inConst_zero
  neg_mem' := InConst.neg D
  inv_mem' _ := InConst.inv

theorem mem_constSubfield {h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConst l ψ (1 - w)} :
    x ∈ constSubfield hψ hinj h1w ↔ InConst l ψ x := Iff.rfl

/-- **R5 Proposition 4.1 (c)**, algebraic closedness (Kronecker programme, integral theorem;
issue #35): `M₀` is algebraically closed in `K`. -/
theorem mem_constSubfield_of_isAlgebraic [CharZero K]
    {h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConst l ψ (1 - w)}
    (hx : IsAlgebraic (constSubfield hψ hinj h1w) x) : x ∈ constSubfield hψ hinj h1w :=
  InConst.of_isAlgebraic hψ hinj (fun _ hc ↦ hc) hx

/-! #### The rational numbers lie in `M₀` -/

section Rat

variable [CharZero K]

/-- R5 Proposition 4.1 (c): `2 ∈ M₀` if `M₀` contains an element which is not a root of unity
(this uses the number lemma E4). -/
theorem inConst_two (hz0 : z ≠ 0) (hz : InConst l ψ z) (hnt : NotTorsion z) :
    InConst l ψ (2 : K) := by
  -- for `y ∈ M₀` not a root of unity, `w = (1 - y) / (1 + y) ∈ M₀`; if `w` is not a root of unity
  -- then `2 ∈ M₀`
  have step (y : K) (hy0 : y ≠ 0) (hy : InConst l ψ y) (hyt : NotTorsion y)
      (hw : NotTorsion ((1 - y) / (1 + y))) : InConst l ψ (2 : K) := by
    have hy1 : 1 + y ≠ 0 := by
      intro h
      apply hyt.neg 1 one_ne_zero
      rw [pow_one]
      linear_combination -h
    have h1 : InConst l ψ (1 - y) := hy.one_sub hψ hinj hyt
    have h2 : InConst l ψ (1 + y) := by
      simpa using (hy.neg D).one_sub hψ hinj hyt.neg
    have h3 := (h1.div h2).one_sub hψ hinj hw
    have : (2 : K) = (1 - (1 - y) / (1 + y)) * (1 + y) / y := by
      field_simp
      ring
    rw [this]
    exact (h3.mul h2).div hy
  by_contra h2
  have hz2 : InConst l ψ (z ^ 2) := by rw [sq]; exact hz.mul hz
  have ht₁ : ¬ NotTorsion ((1 - z) / (1 + z)) := fun h ↦ h2 (step z hz0 hz hnt h)
  have ht₂ : ¬ NotTorsion ((1 - z ^ 2) / (1 + z ^ 2)) := fun h ↦
    h2 (step _ (pow_ne_zero 2 hz0) hz2 hnt.sq h)
  simp only [NotTorsion, not_forall, not_not] at ht₁ ht₂
  obtain ⟨a, ha, h₁⟩ := ht₁
  obtain ⟨b, hb, h₂⟩ := ht₂
  exact hz0 (eq_zero_of_div_pow_eq_one ha hb h₁ h₂)

omit hψ hinj in
theorem notTorsion_neg_natCast {n : ℕ} (hn : 2 ≤ n) : NotTorsion (-(n : K)) := by
  intro k hk h
  have : ((-(n : ℤ)) ^ k : ℤ) = 1 := by exact_mod_cast h
  have := congrArg Int.natAbs this
  rw [Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_natCast, Int.natAbs_one,
    Nat.pow_eq_one] at this
  omega

theorem inConst_natCast (hz0 : z ≠ 0) (hz : InConst l ψ z) (hnt : NotTorsion z) (n : ℕ) :
    InConst l ψ (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact inConst_zero
  | succ n ih =>
    rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n
      · simpa using inConst_one
      · simpa [one_add_one_eq_two] using inConst_two hψ hinj hz0 hz hnt
    · have := (ih.neg D).one_sub hψ hinj (notTorsion_neg_natCast h)
      simpa [add_comm] using this

theorem inConst_intCast (hz0 : z ≠ 0) (hz : InConst l ψ z) (hnt : NotTorsion z) (n : ℤ) :
    InConst l ψ (n : K) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [Int.cast_natCast]
    exact inConst_natCast hψ hinj hz0 hz hnt m
  · rw [Int.cast_neg, Int.cast_natCast]
    exact (inConst_natCast hψ hinj hz0 hz hnt m).neg D

theorem inConst_ratCast (hz0 : z ≠ 0) (hz : InConst l ψ z) (hnt : NotTorsion z) (q : ℚ) :
    InConst l ψ (q : K) := by
  rw [Rat.cast_def]
  exact (inConst_intCast hψ hinj hz0 hz hnt _).div (inConst_natCast hψ hinj hz0 hz hnt _)

/-- R5 Proposition 4.1 (c) (Kronecker programme, integral theorem; issue #35): if `M₀` contains
an element which is not a root of unity, it contains every element of `K` algebraic over `ℚ`
(Proposition 4.1 (b) for `F = ℚ`). -/
theorem InConst.of_isAlgebraic_rat (hz0 : z ≠ 0) (hz : InConst l ψ z) (hnt : NotTorsion z)
    (hx : IsAlgebraic ℚ x) : InConst l ψ x := by
  set F := (algebraMap ℚ K).fieldRange
  refine InConst.of_isAlgebraic hψ hinj (F := F) (fun c hc ↦ ?_) ?_
  · obtain ⟨q, rfl⟩ := hc
    exact inConst_ratCast hψ hinj hz0 hz hnt q
  · exact isAlgebraic_of_ringHom (algebraMap ℚ K).rangeRestrictField
      (algebraMap ℚ K).rangeRestrictField.injective (fun _ ↦ rfl) hx

/-- The hypothesis of `constSubfield` holds if `M₀` contains an element which is not a root of
unity: roots of unity are algebraic over `ℚ`. -/
theorem one_sub_inConst_of_torsion (hz0 : z ≠ 0) (hz : InConst l ψ z) (hnt : NotTorsion z) :
    ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConst l ψ (1 - w) := by
  intro w _ hw
  simp only [NotTorsion, not_forall, not_not] at hw
  obtain ⟨n, hn, hwn⟩ := hw
  refine InConst.of_isAlgebraic_rat hψ hinj hz0 hz hnt ?_
  have hint : IsIntegral ℚ w :=
    ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn, by simp [hwn]⟩
  exact (isIntegral_one.sub hint).isAlgebraic

end Rat

end E5

/-! ### E6: R5 Proposition 4.1 (d), (d') -/

section E6

variable {K L : Type*} [Field K] [Field L] [CharZero K] {k : Subfield K} {l : Subfield L}
  {X Y : Type*} (DK : CurveData K k X) {DL : CurveData L l Y} {ψ : Kˣ →* Lˣ}
  (hψ : IsTameCompatible DL ψ) (hinj : ∀ c : Kˣ, ψ c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
  {h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConst l ψ (1 - w)}

include hψ hinj DK

/-- A subfield of `K` containing `k`, algebraically closed in `K`, is `k` or `K`
(`trdeg (K | k) ≤ 1` and `k` is algebraically closed in `K`). -/
theorem constSubfield_eq_or (hk : k ≤ constSubfield hψ hinj h1w) :
    constSubfield hψ hinj h1w = k ∨ ∀ x : K, InConst l ψ x := by
  by_cases h : ∃ x, x ∈ constSubfield hψ hinj h1w ∧ x ∉ k
  · obtain ⟨x, hxM, hxk⟩ := h
    refine Or.inr fun y ↦ mem_constSubfield_of_isAlgebraic hψ hinj (h1w := h1w) ?_
    exact isAlgebraic_of_not_algebraicIndependent hk hxM
      (fun h ↦ hxk (DK.mem_of_isAlgebraic h)) (DK.not_algebraicIndependent x y)
  · push Not at h
    exact Or.inl (le_antisymm h hk)

/-- **R5 Proposition 4.1 (d)**, item E6 (Kronecker programme, integral theorem; issue #35). Let
`K` carry curve data with constants `k` algebraic over `ℚ`, and `ψ : Kˣ →* Lˣ` tame-compatible and
torsion-injective, with `ψ (Kˣ) ⊄ lˣ` and some `z ∈ Kˣ` which is not a root of unity with
`ψ z ∈ lˣ`. Then `ψ⁻¹ (lˣ) = kˣ`. -/
theorem map_mem_iff_mem (hkQ : ∀ c ∈ k, IsAlgebraic ℚ c) (hsurj : ∃ x : Kˣ, (ψ x : L) ∉ l)
    {z : Kˣ} (hz : (ψ z : L) ∈ l) (hnt : NotTorsion (z : K)) (x : Kˣ) :
    (ψ x : L) ∈ l ↔ (x : K) ∈ k := by
  have hz' : InConst l ψ (z : K) := inConst_units.2 hz
  have h1w := one_sub_inConst_of_torsion hψ hinj z.ne_zero hz' hnt
  have hk : k ≤ constSubfield hψ hinj h1w := fun c hc ↦
    InConst.of_isAlgebraic_rat hψ hinj z.ne_zero hz' hnt (hkQ c hc)
  rcases constSubfield_eq_or DK hψ hinj hk with h | h
  · rw [← inConst_units, ← mem_constSubfield hψ hinj (h1w := h1w), h]
  · obtain ⟨x₀, hx₀⟩ := hsurj
    exact absurd (inConst_units.1 (h x₀)) hx₀

/-- **R5 Proposition 4.1 (d')**, item E6 (Kronecker programme, integral theorem; issue #35). Let
`K` carry curve data with constants `k` (of characteristic `0`), and `ψ : Kˣ →* Lˣ`
tame-compatible and torsion-injective, with `ψ (kˣ) ⊆ lˣ` and `ψ (Kˣ) ⊄ lˣ`. Then
`ψ⁻¹ (lˣ) = kˣ`. -/
theorem map_mem_iff_mem_of_le (hkl : ∀ c : Kˣ, (c : K) ∈ k → (ψ c : L) ∈ l)
    (hsurj : ∃ x : Kˣ, (ψ x : L) ∉ l) (x : Kˣ) : (ψ x : L) ∈ l ↔ (x : K) ∈ k := by
  have hkM (c : K) (hc : c ∈ k) : InConst l ψ c := fun hc0 ↦ hkl (Units.mk0 c hc0) hc
  have h1w : ∀ w : K, w ≠ 1 → ¬ NotTorsion w → InConst l ψ (1 - w) := by
    intro w _ hw
    simp only [NotTorsion, not_forall, not_not] at hw
    obtain ⟨n, hn, hwn⟩ := hw
    refine hkM _ (sub_mem (one_mem k) (DK.mem_of_isAlgebraic ?_))
    have hint : IsIntegral k w :=
      ⟨Polynomial.X ^ n - Polynomial.C 1, Polynomial.monic_X_pow_sub_C 1 hn, by simp [hwn]⟩
    exact hint.isAlgebraic
  have hk : k ≤ constSubfield hψ hinj h1w := fun c hc ↦ hkM c hc
  rcases constSubfield_eq_or DK hψ hinj hk with h | h
  · rw [← inConst_units, ← mem_constSubfield hψ hinj (h1w := h1w), h]
  · obtain ⟨x₀, hx₀⟩ := hsurj
    exact absurd (inConst_units.1 (h x₀)) hx₀

end E6

end Kronecker

end MilnorAlgDep
