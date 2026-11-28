module

public import MilnorAlgDep.Kronecker.Integral.Signs
public import MilnorAlgDep.Kronecker.Additivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# From the local theory to a field isomorphism

Kronecker programme, integral theorem for function fields of curves (issue #35), R5 §3
(items E14, E15 of R5 §9): Lemma 3.1 (generic additivity), Lemma 3.2 (the constants), Lemma 3.3
(all fibres, by a Möbius substitution) and §3.4.

Setting: curve data `DK`, `DL`, a local correspondence `C` for `ψ : Kˣ →* Lˣ`
(`Kronecker.LocalCorrespondence`, the output of R5 Lemma 2.2) with **all `r_P = 1`**, `ψ`
bijective, `ψ (kˣ) ⊆ lˣ`, characteristic `0`. Write `ψ₀ = Kronecker.ext0 ψ` for `ψ` extended by
`0 ↦ 0`.

## Main statements

* `Kronecker.LocalCorrespondence.ext0_one_sub`: **R5 Lemma 3.1**: if `1 - f` has only simple
  zeros (`f ∉ k`), then `ψ₀ (1 - f) = 1 - ψ₀ f` (this is `Kronecker.coe_map_one_sub_of_fibre`).
* `Kronecker.LocalCorrespondence.ext0_sub_of_simple`: (A) of R5 §3: `ψ₀ (t - e) = ψ₀ t - ψ₀ e`
  for `t ∉ k`, `e ∈ kˣ` with `t - e` having only simple zeros.
* `Kronecker.LocalCorrespondence.ext0_add_of_mem`: **R5 Lemma 3.2**: `ψ₀` is additive on `k`.
* `Kronecker.LocalCorrespondence.ext0_sub_of_notMem`: **R5 Lemma 3.3**: `ψ₀ (t - e) = ψ₀ t - ψ₀ e`
  for all `t ∉ k`, `e ∈ k`.
* `Kronecker.LocalCorrespondence.exists_ringEquiv`: **R5 §3.4**: `ψ₀` is a field isomorphism.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function CurveData

variable {K L : Type*} [Field K] [Field L]

/-! ### `ψ` extended by zero -/

section Ext0

variable (ψ : Kˣ →* Lˣ)

open Classical in
/-- `ψ : Kˣ →* Lˣ` extended by `0 ↦ 0`. -/
noncomputable def ext0 (x : K) : L := if hx : x = 0 then 0 else ψ (Units.mk0 x hx)

variable {ψ} {x y : K}

theorem ext0_of_ne_zero (hx : x ≠ 0) : ext0 ψ x = ψ (Units.mk0 x hx) := by
  simp [ext0, hx]

theorem ext0_units (x : Kˣ) : ext0 ψ x = ψ x := by
  rw [ext0_of_ne_zero x.ne_zero, Units.mk0_val]

@[simp]
theorem ext0_zero : ext0 ψ (0 : K) = 0 := by simp [ext0]

theorem ext0_one : ext0 ψ (1 : K) = 1 := by
  simpa using ext0_units (ψ := ψ) 1

theorem ext0_ne_zero (hx : x ≠ 0) : ext0 ψ x ≠ 0 := by
  rw [ext0_of_ne_zero hx]
  exact Units.ne_zero _

theorem ext0_mul (x y : K) : ext0 ψ (x * y) = ext0 ψ x * ext0 ψ y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  rw [ext0_of_ne_zero hx, ext0_of_ne_zero hy, ext0_of_ne_zero (mul_ne_zero hx hy),
    show Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy from
      Units.ext rfl, map_mul, Units.val_mul]

theorem ext0_inv (x : K) : ext0 ψ x⁻¹ = (ext0 ψ x)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [ext0_of_ne_zero hx, ext0_of_ne_zero (inv_ne_zero hx),
    show Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ from Units.ext rfl, map_inv,
    Units.val_inv_eq_inv_val]

theorem ext0_div (x y : K) : ext0 ψ (x / y) = ext0 ψ x / ext0 ψ y := by
  rw [div_eq_mul_inv, ext0_mul, ext0_inv, div_eq_mul_inv]

theorem ext0_neg (hψ : ψ (-1) = -1) (x : K) : ext0 ψ (-x) = -ext0 ψ x := by
  rw [neg_eq_neg_one_mul, ext0_mul, neg_eq_neg_one_mul (ext0 ψ x)]
  congr 1
  simpa [hψ] using ext0_units (ψ := ψ) (-1)

/-- `ψ (-1) = -1` for an injective `ψ`, in characteristic `≠ 2`. -/
theorem map_neg_one_of_injective (h2 : (2 : K) ≠ 0) (hinj : Injective ψ) : ψ (-1) = -1 := by
  have hsq : (ψ (-1) : L) * ψ (-1) = 1 := by
    rw [← Units.val_mul, ← map_mul, neg_one_mul, neg_neg, map_one, Units.val_one]
  rcases mul_self_eq_one_iff.1 hsq with h | h
  · exfalso
    have : ψ (-1) = ψ 1 := Units.ext (by rw [h, map_one, Units.val_one])
    have := congrArg Units.val (hinj this)
    simp only [Units.val_neg, Units.val_one] at this
    apply h2
    linear_combination -this
  · exact Units.ext (by rw [h, Units.val_neg, Units.val_one])

end Ext0

variable {k : Subfield K} {l : Subfield L} {X Y : Type*}
  {DK : CurveData K k X} {DL : CurveData L l Y} {ψ : Kˣ →* Lˣ}

/-- `exp (-1) ≤ v (t - e)` at all points means: `t - e` has only simple zeros. -/
lemma simple_of_notMem_bad {t e : K} (h : ∀ Q, ¬ DK.v Q (t - e) < exp (-1)) :
    ∀ Q, DK.v Q (t - e) < 1 → DK.v Q (t - e) = exp (-1) := fun Q hQ ↦
  LocalCorrespondence.eq_exp_neg_one_of_le_of_lt (not_lt.1 (h Q)) hQ

namespace LocalCorrespondence

variable (C : LocalCorrespondence DK DL ψ) (hr : ∀ P, C.r P = 1)
include hr

theorem v_map_of_r_eq_one (P : Y) (x : Kˣ) : DL.v P (ψ x : L) = DK.v (C.π P) x := by
  rw [v_eq_exp_neg_ord (ψ x).ne_zero, C.ord_map, hr, one_mul, v_eq_exp_neg_ord x.ne_zero]

/-- **R5 Lemma 3.1**, item E14 (Kronecker programme, integral theorem; issue #35): if all
`r_P = 1`, `f ∉ k` and `1 - f` has only simple zeros, then `ψ₀ (1 - f) = 1 - ψ₀ f`. This is
`Kronecker.coe_map_one_sub_of_fibre`, whose hypotheses are the conclusions of R5 Lemma 2.2 and
(C1) on `L`. -/
theorem ext0_one_sub {f : K} (hf : f ∉ k)
    (hsimple : ∀ Q, DK.v Q (1 - f) < 1 → DK.v Q (1 - f) = exp (-1)) :
    ext0 ψ (1 - f) = 1 - ext0 ψ f := by
  have hf0 : f ≠ 0 := fun h ↦ hf (h ▸ zero_mem k)
  have hf1 : f ≠ 1 := fun h ↦ hf (h ▸ one_mem k)
  obtain ⟨Q, hQ⟩ := exists_v_lt_one (D := DK) hf
  obtain ⟨P₀, hP₀⟩ := C.bijective.2 Q
  have h := coe_map_one_sub_of_fibre ψ DK.v DL.v C.π DL.deg DL.deg_pos
    (C.v_map_of_r_eq_one hr) (fun P x _ ↦ C.map_mem_oneUnits_iff P x)
    (fun y ↦ DL.finite_mulSupport y.ne_zero) (fun y ↦ DL.finprod_pow_deg y.ne_zero)
    (fun y hy P₀ hP₀ ↦ eq_one_of_mem_oneUnits hP₀ (DL.mem_of_forall_v_eq_one y.ne_zero hy))
    hf0 hf1 (P₀ := P₀) (by rw [hP₀]; exact hQ) (fun P ↦ hsimple (C.π P))
  rw [ext0_of_ne_zero (sub_ne_zero.2 hf1.symm), ext0_of_ne_zero hf0]
  exact h

/-- (A) of R5 §3 (Kronecker programme, integral theorem; issue #35): if all `r_P = 1`, `t ∉ k`,
`e ∈ kˣ` and `t - e` has only simple zeros, then `ψ₀ (t - e) = ψ₀ t - ψ₀ e`. -/
theorem ext0_sub_of_simple (hψ : ψ (-1) = -1) {t e : K} (ht : t ∉ k) (he : e ∈ k)
    (he0 : e ≠ 0) (hsimple : ∀ Q, DK.v Q (t - e) < 1 → DK.v Q (t - e) = exp (-1)) :
    ext0 ψ (t - e) = ext0 ψ t - ext0 ψ e := by
  have hf : t / e ∉ k := fun h ↦ ht (by simpa [he0] using mul_mem h he)
  have hv (Q : X) : DK.v Q (1 - t / e) = DK.v Q (t - e) := by
    rw [show 1 - t / e = -((t - e) / e) by field_simp; ring, Valuation.map_neg, map_div₀,
      DK.v_eq_one_of_mem Q he he0, div_one]
  have h := C.ext0_one_sub hr hf fun Q h ↦ by rw [hv] at h ⊢; exact hsimple Q h
  have he' := ext0_ne_zero (ψ := ψ) he0
  rw [show t - e = -e * (1 - t / e) by field_simp; ring, ext0_mul, ext0_neg hψ, h, ext0_div]
  field_simp
  ring

variable [CharZero K] (hψ : ψ (-1) = -1) (hT1 : ∀ c : Kˣ, (c : K) ∈ k → (ψ c : L) ∈ l)
include hψ hT1

omit [CharZero K] hr hψ in
lemma ext0_mem {e : K} (he : e ∈ k) : ext0 ψ e ∈ l := by
  rcases eq_or_ne e 0 with rfl | he0
  · rw [ext0_zero]
    exact zero_mem l
  · rw [ext0_of_ne_zero he0]
    exact hT1 _ he

/-- **R5 Lemma 3.2**, item E15 (Kronecker programme, integral theorem; issue #35):
`ψ₀ (e₂ - e₁) = ψ₀ e₂ - ψ₀ e₁` for `e₁, e₂ ∈ k`. Choose `t₀ ∉ k` with a zero `Q` and `c ∈ kˣ`
such that `t = e₂ + c t₀` has `t - e₁` with only simple zeros (C3); then (A) gives
`ψ₀ (t - e₁) = ψ₀ t - ψ₀ e₁`, and evaluating at the point over `Q` (Lemma 2.2 (3)) gives
`ψ₀ (e₂ - e₁) ≡ ψ₀ e₂ - ψ₀ e₁`, an equality of constants. -/
theorem ext0_sub_of_mem {e₁ e₂ : K} (he₁ : e₁ ∈ k) (he₂ : e₂ ∈ k) :
    ext0 ψ (e₂ - e₁) = ext0 ψ e₂ - ext0 ψ e₁ := by
  rcases eq_or_ne e₁ e₂ with rfl | hne
  · simp
  rcases eq_or_ne e₁ 0 with rfl | he₁0
  · simp
  rcases eq_or_ne e₂ 0 with rfl | he₂0
  · simp [ext0_neg hψ]
  -- a uniformizer `t₀` at a point `Q`
  obtain ⟨Q⟩ := DK.nonempty
  obtain ⟨t₀, ht₀0, ht₀⟩ := exists_ord_eq_one (D := DK) Q
  have ht₀v : DK.v Q t₀ < 1 := (ord_pos_iff ht₀0).1 (by rw [ht₀]; exact one_pos)
  have ht₀k : t₀ ∉ k := notMem_of_v_ne_one ht₀0 ht₀v.ne
  have hB := DK.finite_ramification ht₀k
  -- choose `c`
  obtain ⟨c, ⟨hck, hc0⟩, hcB⟩ : ∃ c ∈ (k : Set K) \ {0},
      c ∉ (fun b ↦ (e₁ - e₂) / b) '' {e : K | e ∈ k ∧ ∃ Q, DK.v Q (t₀ - e) < exp (-1)} :=
    ((subfield_infinite.sdiff (Set.finite_singleton 0)).sdiff (hB.image _)).nonempty
  simp only [Set.mem_singleton_iff] at hc0
  have hgood : ∀ Q', ¬ DK.v Q' (t₀ - (e₁ - e₂) / c) < exp (-1) := by
    intro Q' hQ'
    apply hcB
    refine ⟨(e₁ - e₂) / c, ⟨div_mem (sub_mem he₁ he₂) hck, Q', hQ'⟩, ?_⟩
    have : e₁ - e₂ ≠ 0 := sub_ne_zero.2 hne
    field_simp
  set t := e₂ + c * t₀ with ht
  have htk : t ∉ k := by
    intro h
    apply ht₀k
    have : t₀ = (t - e₂) / c := by rw [ht]; field_simp; ring
    rw [this]
    exact div_mem (sub_mem h he₂) hck
  have hsimple : ∀ Q', DK.v Q' (t - e₁) < 1 → DK.v Q' (t - e₁) = exp (-1) := by
    have hv (Q' : X) : DK.v Q' (t - e₁) = DK.v Q' (t₀ - (e₁ - e₂) / c) := by
      rw [show t - e₁ = c * (t₀ - (e₁ - e₂) / c) by rw [ht]; field_simp; ring, map_mul,
        DK.v_eq_one_of_mem Q' hck hc0, one_mul]
    intro Q' hQ'
    rw [hv] at hQ' ⊢
    exact simple_of_notMem_bad hgood Q' hQ'
  have hA := C.ext0_sub_of_simple hr hψ htk he₁ he₁0 hsimple
  obtain ⟨P, hP⟩ := C.bijective.2 Q
  have ht0 : t ≠ 0 := fun h ↦ htk (h ▸ zero_mem k)
  have hte : t - e₁ ≠ 0 := sub_ne_zero.2 fun h ↦ htk (h ▸ he₁)
  have he21 : e₂ - e₁ ≠ 0 := sub_ne_zero.2 hne.symm
  have hct₀ : DK.v Q (c * t₀) < 1 := by
    rw [map_mul, DK.v_eq_one_of_mem Q hck hc0, one_mul]
    exact ht₀v
  -- `ψ t ≡ ψ e₂` at `P`
  have h1 : DL.v P (ext0 ψ t - ext0 ψ e₂) < 1 := by
    have := C.v_map_sub_lt_one hT1 P (w := Units.mk0 t ht0) (c := Units.mk0 e₂ he₂0) he₂
      (by rw [hP, Units.val_mk0, Units.val_mk0, show t - e₂ = c * t₀ by rw [ht]; ring]
          exact hct₀)
    rwa [ext0_of_ne_zero ht0, ext0_of_ne_zero he₂0]
  -- `ψ (t - e₁) ≡ ψ (e₂ - e₁)` at `P`
  have h2 : DL.v P (ext0 ψ (t - e₁) - ext0 ψ (e₂ - e₁)) < 1 := by
    have := C.v_map_sub_lt_one hT1 P (w := Units.mk0 (t - e₁) hte)
      (c := Units.mk0 (e₂ - e₁) he21) (sub_mem he₂ he₁)
      (by rw [hP, Units.val_mk0, Units.val_mk0,
            show t - e₁ - (e₂ - e₁) = c * t₀ by rw [ht]; ring]
          exact hct₀)
    rwa [ext0_of_ne_zero hte, ext0_of_ne_zero he21]
  have h3 : DL.v P (ext0 ψ (e₂ - e₁) - (ext0 ψ e₂ - ext0 ψ e₁)) < 1 := by
    have : ext0 ψ (e₂ - e₁) - (ext0 ψ e₂ - ext0 ψ e₁) =
        -(ext0 ψ (t - e₁) - ext0 ψ (e₂ - e₁)) + (ext0 ψ t - ext0 ψ e₂) := by
      rw [hA]
      ring
    rw [this]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rwa [Valuation.map_neg]) h1)
  exact eq_of_mem_of_v_sub_lt_one (ext0_mem hT1 (sub_mem he₂ he₁))
    (sub_mem (ext0_mem hT1 he₂) (ext0_mem hT1 he₁)) h3

/-- **R5 Lemma 3.2**, item E15 (Kronecker programme, integral theorem; issue #35): `ψ₀` is
additive on `k`, so `ψ₀ : k → l` is a field isomorphism onto its image. -/
theorem ext0_add_of_mem {a b : K} (ha : a ∈ k) (hb : b ∈ k) :
    ext0 ψ (a + b) = ext0 ψ a + ext0 ψ b := by
  have := C.ext0_sub_of_mem hr hψ hT1 (neg_mem hb) ha
  rwa [sub_neg_eq_add, ext0_neg hψ, sub_neg_eq_add] at this

/-- **R5 Lemma 3.3**, item E15 (Kronecker programme, integral theorem; issue #35):
`ψ₀ (t - e) = ψ₀ t - ψ₀ e` for all `t ∉ k` and `e ∈ k`. With `t' = 1 / (t - e)` and
`e'' = e + 1 / e'`, `t' - e' = -e' (t - e'') / (t - e)`; choose `e' ∈ kˣ` such that `t' - e'` and
`t - e''` have only simple zeros (C3), apply (A) to both and compare, using Lemma 3.2. -/
theorem ext0_sub_of_notMem {t e : K} (ht : t ∉ k) (he : e ∈ k) :
    ext0 ψ (t - e) = ext0 ψ t - ext0 ψ e := by
  rcases eq_or_ne e 0 with rfl | he0
  · simp
  have hte : t - e ≠ 0 := sub_ne_zero.2 fun h ↦ ht (h ▸ he)
  set t' := (t - e)⁻¹ with ht'_def
  have ht' : t' ∉ k := by
    intro h
    apply ht
    have : t = t'⁻¹ + e := by rw [ht'_def, inv_inv]; ring
    rw [this]
    exact add_mem (inv_mem h) he
  have hB := DK.finite_ramification ht
  have hB' := DK.finite_ramification ht'
  obtain ⟨e', ⟨he'k, he'0⟩, he'bad⟩ : ∃ e' ∈ (k : Set K) \ {0},
      e' ∉ ({-e⁻¹} ∪ (fun b ↦ (b - e)⁻¹) ''
        {e : K | e ∈ k ∧ ∃ Q, DK.v Q (t - e) < exp (-1)}) ∪
        {e : K | e ∈ k ∧ ∃ Q, DK.v Q (t' - e) < exp (-1)} :=
    ((subfield_infinite.sdiff (Set.finite_singleton 0)).sdiff
      (((Set.finite_singleton _).union (hB.image _)).union hB')).nonempty
  simp only [Set.mem_singleton_iff] at he'0
  simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at he'bad
  obtain ⟨⟨he'ne, he'B⟩, he'B'⟩ := he'bad
  set e'' := e + e'⁻¹ with he''_def
  have he''k : e'' ∈ k := add_mem he (inv_mem he'k)
  have he''0 : e'' ≠ 0 := by
    intro h
    apply he'ne
    have : e'⁻¹ = -e := by linear_combination h
    rw [← inv_inv e', this, inv_neg]
  have hsimple : ∀ Q, ¬ DK.v Q (t - e'') < exp (-1) := fun Q hQ ↦
    he'B ⟨e'', ⟨he''k, Q, hQ⟩, by beta_reduce; rw [add_sub_cancel_left, inv_inv]⟩
  have hsimple' : ∀ Q, ¬ DK.v Q (t' - e') < exp (-1) := fun Q hQ ↦ he'B' ⟨he'k, Q, hQ⟩
  have h1 := C.ext0_sub_of_simple hr hψ ht' he'k he'0 (simple_of_notMem_bad hsimple')
  have h2 := C.ext0_sub_of_simple hr hψ ht he''k he''0 (simple_of_notMem_bad hsimple)
  have hσ : ext0 ψ e'' = ext0 ψ e + (ext0 ψ e')⁻¹ := by
    rw [he''_def, C.ext0_add_of_mem hr hψ hT1 he (inv_mem he'k), ext0_inv]
  have hid : t' - e' = -e' * (t - e'') / (t - e) := by
    rw [ht'_def, he''_def]
    field_simp
    ring
  have h3 : ext0 ψ (t' - e') = -ext0 ψ e' * (ext0 ψ t - ext0 ψ e'') / ext0 ψ (t - e) := by
    rw [hid, ext0_div, ext0_mul, ext0_neg hψ, h2]
  rw [h1, ht'_def, ext0_inv, hσ] at h3
  have hX := ext0_ne_zero (ψ := ψ) hte
  have hS := ext0_ne_zero (ψ := ψ) he'0
  rw [eq_div_iff hX] at h3
  have E2 : (ext0 ψ (t - e))⁻¹ * ext0 ψ (t - e) = 1 := inv_mul_cancel₀ hX
  have E3 : ext0 ψ e' * (ext0 ψ e')⁻¹ = 1 := mul_inv_cancel₀ hS
  have key : ext0 ψ e' * (ext0 ψ (t - e) - (ext0 ψ t - ext0 ψ e)) = 0 := by
    linear_combination -h3 + E2 - E3
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hS)

omit hψ in
/-- **R5 §3.4**, item E15 (Kronecker programme, integral theorem; issue #35): if all `r_P = 1`,
`ψ` is bijective and `ψ (kˣ) ⊆ lˣ`, then `ψ` extended by `0 ↦ 0` is a field isomorphism. -/
theorem exists_ringEquiv (hbij : Bijective ψ) : ∃ τ : K ≃+* L, ∀ x : Kˣ, τ x = ψ x := by
  have hψ := map_neg_one_of_injective (two_ne_zero : (2 : K) ≠ 0) hbij.1
  have hgood : ∀ t : K, t ≠ 0 → t ≠ -1 → IsGood ψ t := by
    intro t ht0 ht1
    refine ⟨ht0, ht1, ?_⟩
    rw [← ext0_of_ne_zero, ← ext0_of_ne_zero]
    by_cases htk : t ∈ k
    · rw [C.ext0_add_of_mem hr hψ hT1 (one_mem k) htk, ext0_one]
    · have := C.ext0_sub_of_notMem hr hψ hT1 htk (neg_mem (one_mem k))
      rw [sub_neg_eq_add, ext0_neg hψ, ext0_one, sub_neg_eq_add] at this
      rw [add_comm, this, add_comm]
  obtain ⟨τ, hτ⟩ := exists_ringHom_of_forall_isGood ψ hψ hgood
  have hsurj : Surjective τ := by
    intro y
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, map_zero τ⟩
    · obtain ⟨x, hx⟩ := hbij.2 (Units.mk0 y hy)
      exact ⟨x, by rw [hτ, hx, Units.val_mk0]⟩
  exact ⟨RingEquiv.ofBijective τ ⟨τ.injective, hsurj⟩, fun x ↦ hτ x⟩

end LocalCorrespondence

end Kronecker

end MilnorAlgDep
