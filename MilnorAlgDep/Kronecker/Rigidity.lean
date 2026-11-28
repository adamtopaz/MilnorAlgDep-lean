module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Rigidity of maps that are additive and multiplicative up to roots of unity

Work package K3a of the Kronecker programme (issue #35): Lemma `lem:rigid` of the working notes
`notes/kronecker.tex` (branch `kronecker`). It is not part of the blueprint
`milnor-k-fields.tex`. This is one of the two places where the arithmetic of the constant field
enters the reconstruction of `F(t)` from its rational Milnor K-ring: it recovers the addition of
the constant field from one archimedean absolute value.

## Main statements

* `MilnorAlgDep.exists_ringHom_complex_of_norm` (**Theorem R**): a map `σ : F → ℂ` on a field
  of characteristic `0` with `σ 1 = 1`, `‖σ (x * y)‖ = ‖σ x‖ * ‖σ y‖` and
  `‖σ x - σ y‖ = ‖σ (x - y)‖` is a ring homomorphism.
* `MilnorAlgDep.exists_ringHom_of_rootsOfUnity` (**Corollary R'**): if `F'` embeds into `ℂ`,
  a map `σ : F → F'` with `σ 1 = 1` which is multiplicative and additive up to roots of unity
  is a ring homomorphism; `MilnorAlgDep.exists_ringEquiv_of_rootsOfUnity`: if it is bijective,
  it is a field isomorphism.
* `MilnorAlgDep.nonempty_ringHom_complex_of_isAlgebraic`: a field algebraic over `ℚ` embeds
  into `ℂ` (an instance, so Corollary R' applies to such `F'` directly).

## Proof of Theorem R

* `φ x = ‖σ x‖` is multiplicative and `σ` is an isometry for it; `σ 0 = 0`.
* `φ 2 = 2` (`Rigidity.norm_map_two`), by the elementary route of the outline: the unit vectors
  `u n = σ (n + 1) - σ n`, `n = 0, …, 3`, satisfy `‖u n + u (n + 1)‖ = r := φ 2`,
  `‖u n + u (n + 1) + u (n + 2)‖ = t := φ 3 ≠ 0` and `‖u 0 + u 1 + u 2 + u 3‖ = φ 4 = r ^ 2`.
  The quotients `w n = u (n + 1) / u n` are all `w` or `conj w` for one unit complex number `w`
  (`Rigidity.eq_or_eq_conj_of_norm_eq`), and the four possible patterns of turns all force
  `Re w = 1`, i.e. `r = 2` (`Rigidity.norm_one_add_eq_two_of_turns`). The case analysis is
  slightly different from the outline: with `w₀ = w`, the patterns are
  `(w, w, w)` (all the same way: `‖1 + w ^ 2‖ = ‖1 + w‖` and `t ≠ 0`),
  `(w, conj w, w)` (alternating: `r ^ 2 = 2 r`), and `(w, w, conj w)`, `(w, conj w, conj w)`
  (`t` computed in two ways: `‖1 + w + w ^ 2‖ = ‖2 + w‖`, so `Re w = ± 1`, and `Re w = -1` would
  give `r = 0`). Everything is reduced to real polynomial identities in `Re w`, `Im w`.
* Midpoints (`Rigidity.eq_midpoint_of_norm`, parallelogram law) give additivity
  (`Rigidity.map_add_of_norm`).
* Multiplicativity (`Rigidity.map_mul_of_norm`): pointwise `σ (x * y)` is `σ x * σ y` or
  `σ x * conj (σ y)`; a group is not the union of two proper subgroups
  (`Rigidity.forall_or_forall_of_forall_or`), applied twice; if `σ (x * y) = σ x * conj (σ y)`
  for all `x`, `y` then `σ` is real-valued.

## Relation to the statement in the notes

The notes also assume `σ x ≠ 0` for `x ≠ 0`. This follows from the other hypotheses
(`1 = ‖σ (x * x⁻¹)‖ = ‖σ x‖ * ‖σ x⁻¹‖`), so it is not assumed here; likewise in Corollary R',
where `F'` need not be assumed of characteristic `0` either (it embeds into `ℂ`).
-/

@[expose] public section

open ComplexConjugate

namespace MilnorAlgDep

namespace Rigidity

/-! ### Plane geometry -/

/-- Squaring an equality of norms of complex numbers. -/
theorem normSq_eq_of_norm_eq {a b : ℂ} (h : ‖a‖ = ‖b‖) : Complex.normSq a = Complex.normSq b := by
  rw [← Complex.sq_norm, ← Complex.sq_norm, h]

theorem re_mul_re_add_im_mul_im_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) :
    w.re * w.re + w.im * w.im = 1 := by
  rw [← Complex.normSq_apply, ← Complex.sq_norm, hw, one_pow]

theorem mul_conj_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : w * conj w = 1 := by
  rw [Complex.mul_conj', hw]; simp

/-- Two complex numbers with the same norm and with `‖z + 1‖ = ‖s + 1‖` (that is, with the same
real part) are equal or complex conjugate. -/
theorem eq_or_eq_conj_of_norm_eq {z s : ℂ} (h₁ : ‖z‖ = ‖s‖) (h₂ : ‖z + 1‖ = ‖s + 1‖) :
    z = s ∨ z = conj s := by
  have e₁ := normSq_eq_of_norm_eq h₁
  have e₂ := normSq_eq_of_norm_eq h₂
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, add_zero] at e₁ e₂
  have hre : z.re = s.re := by linarith
  have him : (z.im - s.im) * (z.im + s.im) = 0 := by linear_combination e₁ - hre * (z.re + s.re)
  rcases mul_eq_zero.1 him with h | h
  · exact Or.inl (Complex.ext hre (by linarith))
  · exact Or.inr (Complex.ext (by simp [hre]) (by simp; linarith))

theorem norm_one_add_eq_two {w : ℂ} (hw : ‖w‖ = 1) (h : w.re = 1) : ‖1 + w‖ = 2 := by
  have e₀ := re_mul_re_add_im_mul_im_of_norm_eq_one hw
  have : ‖1 + w‖ ^ 2 = 2 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    linear_combination 2 * h + e₀
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_two two_ne_zero).1 this

/-- Three turns the same way: `‖1 + w ^ 2‖ = ‖1 + w‖` forces `w = 1` or `w` a primitive cube
root of unity, and the second case is excluded by `1 + w + w ^ 2 ≠ 0`. -/
theorem re_eq_one_of_norm_one_add_mul_self {w : ℂ} (hw : ‖w‖ = 1) (ht : ‖1 + w + w * w‖ ≠ 0)
    (h : ‖1 + w * w‖ = ‖1 + w‖) : w.re = 1 := by
  have e₀ := re_mul_re_add_im_mul_im_of_norm_eq_one hw
  have e := normSq_eq_of_norm_eq h
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im] at e
  have key : (w.re - 1) * (2 * w.re + 1) = 0 := by
    linear_combination (1 / 2 : ℝ) * e - (1 / 2 : ℝ) * (w.re * w.re + w.im * w.im - 2) * e₀
  rcases mul_eq_zero.1 key with h' | h'
  · linarith
  · refine absurd (norm_eq_zero.2 (Complex.ext ?_ ?_)) ht
    · simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.zero_re]
      linear_combination w.re * h' - e₀
    · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.zero_im]
      linear_combination w.im * h'

/-- Two consecutive turns the same way and two the opposite way: `‖1 + w + w ^ 2‖ = ‖2 + w‖`
forces `Re w = ± 1`, and `Re w = -1` is excluded by `1 + w ≠ 0`. -/
theorem re_eq_one_of_norm_one_add_add_mul_self {w : ℂ} (hw : ‖w‖ = 1) (hr : ‖1 + w‖ ≠ 0)
    (h : ‖1 + w + w * w‖ = ‖2 + w‖) : w.re = 1 := by
  have e₀ := re_mul_re_add_im_mul_im_of_norm_eq_one hw
  have e := normSq_eq_of_norm_eq h
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at e
  have key : (w.re - 1) * (w.re + 1) = 0 := by
    linear_combination (1 / 4 : ℝ) * e -
      (1 / 4 : ℝ) * (2 * w.re - 1 + w.re * w.re + w.im * w.im) * e₀
  rcases mul_eq_zero.1 key with h' | h'
  · linarith
  · refine absurd (norm_eq_zero.2 ?_) hr
    rw [← Complex.normSq_eq_zero, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    linear_combination 2 * h' + e₀

/-- The planar lemma in terms of the turns `w₀, w₁, w₂` (unit complex numbers): if
`‖1 + wᵢ‖ = r ≠ 0` for all `i`, `‖1 + w₀ + w₀ w₁‖ = ‖1 + w₁ + w₁ w₂‖ ≠ 0` and
`‖1 + w₀ + w₀ w₁ + w₀ w₁ w₂‖ = r ^ 2`, then `r = 2`. -/
theorem norm_one_add_eq_two_of_turns {w₀ w₁ w₂ : ℂ} (h₀ : ‖w₀‖ = 1) (h₁ : ‖w₁‖ = 1)
    (h₂ : ‖w₂‖ = 1) (h01 : ‖1 + w₁‖ = ‖1 + w₀‖) (h02 : ‖1 + w₂‖ = ‖1 + w₀‖) (hr : ‖1 + w₀‖ ≠ 0)
    (ht : ‖1 + w₁ + w₁ * w₂‖ = ‖1 + w₀ + w₀ * w₁‖) (ht₀ : ‖1 + w₀ + w₀ * w₁‖ ≠ 0)
    (h4 : ‖1 + w₀ + w₀ * w₁ + w₀ * w₁ * w₂‖ = ‖1 + w₀‖ ^ 2) : ‖1 + w₀‖ = 2 := by
  have hc := mul_conj_of_norm_eq_one h₀
  have hconj : ∀ {v : ℂ}, ‖v‖ = 1 → ‖1 + v‖ = ‖1 + w₀‖ → v = w₀ ∨ v = conj w₀ := fun hv h ↦
    eq_or_eq_conj_of_norm_eq (by rw [hv, h₀]) (by rw [add_comm, h, add_comm])
  rcases hconj h₁ h01 with h | h <;> subst w₁ <;> rcases hconj h₂ h02 with h | h <;> subst w₂
  · -- three turns the same way
    refine norm_one_add_eq_two h₀ (re_eq_one_of_norm_one_add_mul_self h₀ ht₀ ?_)
    rw [show 1 + w₀ + w₀ * w₀ + w₀ * w₀ * w₀ = (1 + w₀) * (1 + w₀ * w₀) by ring, norm_mul,
      sq] at h4
    exact mul_left_cancel₀ hr h4
  · -- two turns the same way, then the opposite way
    refine norm_one_add_eq_two h₀ (re_eq_one_of_norm_one_add_add_mul_self h₀ hr ?_)
    rw [← ht, hc, show (1 : ℂ) + w₀ + 1 = 2 + w₀ by ring]
  · -- alternating turns
    rw [hc, one_mul, show 1 + w₀ + 1 + w₀ = (2 : ℂ) * (1 + w₀) by ring, norm_mul, sq] at h4
    simpa using (mul_right_cancel₀ hr h4).symm
  · -- one turn, then two turns the opposite way
    refine norm_one_add_eq_two h₀ (re_eq_one_of_norm_one_add_add_mul_self h₀ hr ?_)
    rw [show 1 + conj w₀ + conj w₀ * conj w₀ = conj (1 + w₀ + w₀ * w₀) by simp,
      Complex.norm_conj, hc, show (1 : ℂ) + w₀ + 1 = 2 + w₀ by ring] at ht
    exact ht

/-- The planar lemma behind `φ 2 = 2`: four unit vectors `u₀, …, u₃` in the plane with
`‖uᵢ + uᵢ₊₁‖ = r ≠ 0`, `‖uᵢ + uᵢ₊₁ + uᵢ₊₂‖ = t ≠ 0` and `‖u₀ + u₁ + u₂ + u₃‖ = r ^ 2` have
`r = 2`. -/
theorem norm_eq_two_of_unit_steps {u₀ u₁ u₂ u₃ : ℂ} {r t : ℝ} (h₀ : ‖u₀‖ = 1) (h₁ : ‖u₁‖ = 1)
    (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1) (h01 : ‖u₀ + u₁‖ = r) (h12 : ‖u₁ + u₂‖ = r)
    (h23 : ‖u₂ + u₃‖ = r) (hr : r ≠ 0) (h012 : ‖u₀ + u₁ + u₂‖ = t) (h123 : ‖u₁ + u₂ + u₃‖ = t)
    (ht : t ≠ 0) (h0123 : ‖u₀ + u₁ + u₂ + u₃‖ = r ^ 2) : r = 2 := by
  have hu : ∀ {u : ℂ}, ‖u‖ = 1 → u ≠ 0 := fun h ↦ norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  have hn : ∀ {u : ℂ} (z : ℂ), ‖u‖ = 1 → ‖u * z‖ = ‖z‖ := fun z h ↦ by rw [norm_mul, h, one_mul]
  have hw : ∀ {u v : ℂ}, ‖u‖ = 1 → ‖v‖ = 1 → ‖v / u‖ = 1 := fun hu hv ↦ by
    rw [norm_div, hu, hv, div_one]
  have hu₀ := hu h₀
  have hu₁ := hu h₁
  have hu₂ := hu h₂
  have k01 : ‖1 + u₁ / u₀‖ = r := by
    rw [← h01, ← hn _ h₀]; congr 1; field_simp
  have k12 : ‖1 + u₂ / u₁‖ = r := by
    rw [← h12, ← hn _ h₁]; congr 1; field_simp
  have k23 : ‖1 + u₃ / u₂‖ = r := by
    rw [← h23, ← hn _ h₂]; congr 1; field_simp
  have k012 : ‖1 + u₁ / u₀ + u₁ / u₀ * (u₂ / u₁)‖ = t := by
    rw [← h012, ← hn _ h₀]; congr 1; field_simp
  have k123 : ‖1 + u₂ / u₁ + u₂ / u₁ * (u₃ / u₂)‖ = t := by
    rw [← h123, ← hn _ h₁]; congr 1; field_simp
  have k0123 : ‖1 + u₁ / u₀ + u₁ / u₀ * (u₂ / u₁) + u₁ / u₀ * (u₂ / u₁) * (u₃ / u₂)‖ = r ^ 2 := by
    rw [← h0123, ← hn _ h₀]; congr 1; field_simp
  rw [← k01]
  refine norm_one_add_eq_two_of_turns (hw h₀ h₁) (hw h₁ h₂) (hw h₂ h₃) (by rw [k01, k12])
    (by rw [k01, k23]) (by rw [k01]; exact hr) (by rw [k012, k123]) (by rw [k012]; exact ht)
    (by rw [k01, k0123])

/-- Strict convexity of `ℂ`: if `‖p - a‖ = ‖p - b‖ = ‖a - b‖ / 2` then `p` is the midpoint of
`a` and `b`. -/
theorem eq_midpoint_of_norm {a b p : ℂ} (ha : ‖p - a‖ = ‖a - b‖ / 2)
    (hb : ‖p - b‖ = ‖a - b‖ / 2) : p = (a + b) / 2 := by
  have h := parallelogram_law_with_norm ℝ (p - a) (p - b)
  rw [show p - a - (p - b) = -(a - b) by ring, norm_neg, ha, hb] at h
  have h' : ‖p - a + (p - b)‖ = 0 := by
    nlinarith [norm_nonneg (p - a + (p - b))]
  rw [norm_eq_zero] at h'
  linear_combination h' / 2

/-- A group is not the union of two proper subgroups, in the form used below: if `P` and `Q`
are closed under subtraction and every element satisfies one of them, then one of them holds
everywhere. -/
theorem forall_or_forall_of_forall_or {G : Type*} [AddCommGroup G] {P Q : G → Prop}
    (hP : ∀ a b, P a → P b → P (a - b)) (hQ : ∀ a b, Q a → Q b → Q (a - b))
    (h : ∀ a, P a ∨ Q a) : (∀ a, P a) ∨ ∀ a, Q a := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hc
  have hQa := (h a).resolve_left ha
  have hPb := (h b).resolve_right hb
  rcases h (a + b) with hab | hab
  · exact ha (by simpa using hP _ _ hab hPb)
  · exact hb (by simpa using hQ _ _ hab hQa)

/-! ### Maps into `ℂ` -/

variable {F : Type*} [Field F] {σ : F → ℂ}

theorem map_zero_of_norm_sub (hsub : ∀ x y, ‖σ x - σ y‖ = ‖σ (x - y)‖) : σ 0 = 0 := by
  simpa using (hsub 0 0).symm

/-- `σ x ≠ 0` for `x ≠ 0` follows from `σ 1 = 1` and the multiplicativity of `‖σ ·‖`. -/
theorem map_ne_zero_of_norm_mul (h1 : σ 1 = 1) (hmul : ∀ x y, ‖σ (x * y)‖ = ‖σ x‖ * ‖σ y‖)
    {x : F} (hx : x ≠ 0) : σ x ≠ 0 := by
  intro h
  have := hmul x x⁻¹
  rw [mul_inv_cancel₀ hx, h1, h, norm_zero, zero_mul, norm_one] at this
  exact one_ne_zero this

/-- Step (b) of the proof of Theorem R: `‖σ 2‖ = 2`. -/
theorem norm_map_two [CharZero F] (h1 : σ 1 = 1) (hmul : ∀ x y, ‖σ (x * y)‖ = ‖σ x‖ * ‖σ y‖)
    (hsub : ∀ x y, ‖σ x - σ y‖ = ‖σ (x - y)‖) : ‖σ 2‖ = 2 := by
  have hd : ∀ a b c : F, a - b = c → ‖σ a - σ b‖ = ‖σ c‖ := fun a b c h ↦ by rw [hsub, h]
  have hone : ∀ a b : F, a - b = 1 → ‖σ a - σ b‖ = 1 := fun a b h ↦ by
    rw [hd a b 1 h, h1, norm_one]
  have h0 : ∀ {x : F}, x ≠ 0 → ‖σ x‖ ≠ 0 := fun hx ↦
    norm_ne_zero_iff.2 (map_ne_zero_of_norm_mul h1 hmul hx)
  refine norm_eq_two_of_unit_steps (u₀ := σ 1 - σ 0) (u₁ := σ 2 - σ 1) (u₂ := σ 3 - σ 2)
    (u₃ := σ 4 - σ 3) (t := ‖σ 3‖) (hone _ _ (by norm_num)) (hone _ _ (by norm_num))
    (hone _ _ (by norm_num)) (hone _ _ (by norm_num)) ?_ ?_ ?_ (h0 two_ne_zero) ?_ ?_
    (h0 (by norm_num)) ?_
  · rw [show σ 1 - σ 0 + (σ 2 - σ 1) = σ 2 - σ 0 by ring, hd 2 0 2 (by norm_num)]
  · rw [show σ 2 - σ 1 + (σ 3 - σ 2) = σ 3 - σ 1 by ring, hd 3 1 2 (by norm_num)]
  · rw [show σ 3 - σ 2 + (σ 4 - σ 3) = σ 4 - σ 2 by ring, hd 4 2 2 (by norm_num)]
  · rw [show σ 1 - σ 0 + (σ 2 - σ 1) + (σ 3 - σ 2) = σ 3 - σ 0 by ring, hd 3 0 3 (by norm_num)]
  · rw [show σ 2 - σ 1 + (σ 3 - σ 2) + (σ 4 - σ 3) = σ 4 - σ 1 by ring, hd 4 1 3 (by norm_num)]
  · rw [show σ 1 - σ 0 + (σ 2 - σ 1) + (σ 3 - σ 2) + (σ 4 - σ 3) = σ 4 - σ 0 by ring,
      hd 4 0 (2 * 2) (by norm_num), hmul, sq]

/-- Step (c) of the proof of Theorem R: `σ` is additive. -/
theorem map_add_of_norm [CharZero F] (h1 : σ 1 = 1) (hmul : ∀ x y, ‖σ (x * y)‖ = ‖σ x‖ * ‖σ y‖)
    (hsub : ∀ x y, ‖σ x - σ y‖ = ‖σ (x - y)‖) (x y : F) : σ (x + y) = σ x + σ y := by
  have h2 := norm_map_two h1 hmul hsub
  have hhalf : ∀ z : F, ‖σ (z / 2)‖ = ‖σ z‖ / 2 := fun z ↦ by
    have := hmul 2 (z / 2)
    rw [mul_div_cancel₀ z two_ne_zero, h2] at this
    linarith
  have hmid : ∀ u v : F, σ ((u + v) / 2) = (σ u + σ v) / 2 := fun u v ↦ by
    apply eq_midpoint_of_norm
    · rw [hsub, show (u + v) / 2 - u = (v - u) / 2 by ring, hhalf, ← hsub, norm_sub_rev]
    · rw [hsub, show (u + v) / 2 - v = (u - v) / 2 by ring, hhalf, ← hsub]
  have hh : ∀ u : F, σ (u / 2) = σ u / 2 := fun u ↦ by
    simpa [map_zero_of_norm_sub hsub] using hmid u 0
  have := hmid x y
  rw [hh] at this
  linear_combination 2 * this

/-- Step (d) of the proof of Theorem R: `σ` is multiplicative. -/
theorem map_mul_of_norm [CharZero F] (h1 : σ 1 = 1) (hmul : ∀ x y, ‖σ (x * y)‖ = ‖σ x‖ * ‖σ y‖)
    (hsub : ∀ x y, ‖σ x - σ y‖ = ‖σ (x - y)‖) (x y : F) : σ (x * y) = σ x * σ y := by
  have hadd := map_add_of_norm h1 hmul hsub
  have hσ0 := map_zero_of_norm_sub hsub
  have hsub' : ∀ a b : F, σ (a - b) = σ a - σ b := fun a b ↦ by
    rw [eq_sub_iff_add_eq, ← hadd, sub_add_cancel]
  -- pointwise, `σ (x * y)` is `σ x * σ y` or `σ x * conj (σ y)`
  have hpt : ∀ x y, σ (x * y) = σ x * σ y ∨ σ (x * y) = σ x * conj (σ y) := by
    intro x y
    by_cases hx : x = 0
    · left; simp [hx, hσ0]
    have hσx := map_ne_zero_of_norm_mul h1 hmul hx
    have hnx : ‖σ x‖ ≠ 0 := norm_ne_zero_iff.2 hσx
    have e₁ : ‖σ (x * y) / σ x‖ = ‖σ y‖ := by rw [norm_div, hmul, mul_div_cancel_left₀ _ hnx]
    have e₂ : ‖σ (x * y) / σ x + 1‖ = ‖σ y + 1‖ := by
      rw [show σ (x * y) / σ x + 1 = σ (x * (y + 1)) / σ x by
          rw [mul_add, mul_one, hadd]; field_simp,
        norm_div, hmul, mul_div_cancel_left₀ _ hnx, hadd, h1]
    rcases eq_or_eq_conj_of_norm_eq e₁ e₂ with h | h
    · left; rw [← h, mul_div_cancel₀ _ hσx]
    · right; rw [← h, mul_div_cancel₀ _ hσx]
  -- the subgroups `T₁`, `T₂` of the outline
  have hT : (∀ x y, σ (x * y) = σ x * σ y) ∨ ∀ x y, σ (x * y) = σ x * conj (σ y) := by
    refine forall_or_forall_of_forall_or (fun a b ha hb y ↦ ?_) (fun a b ha hb y ↦ ?_)
      (fun x ↦ forall_or_forall_of_forall_or (fun a b ha hb ↦ ?_) (fun a b ha hb ↦ ?_) (hpt x))
    · rw [sub_mul, hsub', ha, hb, hsub', sub_mul]
    · rw [sub_mul, hsub', ha, hb, hsub', sub_mul]
    · rw [mul_sub, hsub', ha, hb, hsub', mul_sub]
    · rw [mul_sub, hsub', ha, hb, hsub', map_sub, mul_sub]
  rcases hT with h | h
  · exact h x y
  · have hreal : ∀ z, conj (σ z) = σ z := fun z ↦ by simpa [h1] using (h 1 z).symm
    rw [h, hreal]

end Rigidity

open Rigidity

/-- **Theorem R** (rigidity; work package K3a of the Kronecker programme, issue #35). Let `F` be
a field of characteristic `0` and `σ : F → ℂ` a map with `σ 1 = 1`,
`‖σ (x * y)‖ = ‖σ x‖ * ‖σ y‖` and `‖σ x - σ y‖ = ‖σ (x - y)‖` for all `x y`. Then `σ` is a ring
homomorphism. (The hypothesis `σ x ≠ 0` for `x ≠ 0` of the notes follows from these.) -/
theorem exists_ringHom_complex_of_norm {F : Type*} [Field F] [CharZero F] (σ : F → ℂ)
    (h1 : σ 1 = 1) (hmul : ∀ x y, ‖σ (x * y)‖ = ‖σ x‖ * ‖σ y‖)
    (hsub : ∀ x y, ‖σ x - σ y‖ = ‖σ (x - y)‖) : ∃ f : F →+* ℂ, ∀ x, f x = σ x :=
  ⟨{ toFun := σ
     map_one' := h1
     map_mul' := map_mul_of_norm h1 hmul hsub
     map_zero' := map_zero_of_norm_sub hsub
     map_add' := map_add_of_norm h1 hmul hsub }, fun _ ↦ rfl⟩

/-- A field algebraic over `ℚ` embeds into `ℂ`. This makes Corollary R'
(`exists_ringHom_of_rootsOfUnity`) applicable to such fields. -/
instance nonempty_ringHom_complex_of_isAlgebraic (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Nonempty (K →+* ℂ) :=
  ⟨(IsAlgClosed.lift : K →ₐ[ℚ] ℂ).toRingHom⟩

/-- **Corollary R'** (work package K3a of the Kronecker programme, issue #35). Let `F` be a
field of characteristic `0` and `F'` a field which embeds into `ℂ` (for example a field algebraic
over `ℚ`, see `nonempty_ringHom_complex_of_isAlgebraic`). Let `σ : F → F'` with `σ 1 = 1` be
multiplicative and additive up to roots of unity: for all `x y` there are roots of unity `ζ`,
`ζ'` of `F'` with `σ (x * y) = ζ * σ x * σ y` and `σ x - σ y = ζ' * σ (x - y)`. Then `σ` is a
ring homomorphism. -/
theorem exists_ringHom_of_rootsOfUnity {F F' : Type*} [Field F] [CharZero F] [Field F']
    [Nonempty (F' →+* ℂ)] (σ : F → F') (h1 : σ 1 = 1)
    (hmul : ∀ x y, ∃ ζ : F', (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) ∧ σ (x * y) = ζ * σ x * σ y)
    (hsub : ∀ x y, ∃ ζ : F', (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) ∧ σ x - σ y = ζ * σ (x - y)) :
    ∃ f : F →+* F', ∀ x, f x = σ x := by
  obtain ⟨ι⟩ := ‹Nonempty (F' →+* ℂ)›
  have hζ : ∀ ζ : F', (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) → ‖ι ζ‖ = 1 := by
    rintro ζ ⟨n, hn, hζ⟩
    exact Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, hζ, map_one]) hn
  obtain ⟨f, hf⟩ := exists_ringHom_complex_of_norm (ι ∘ σ) (by simp [h1])
    (fun x y ↦ by
      obtain ⟨ζ, hζ', h⟩ := hmul x y
      simp [h, hζ ζ hζ'])
    (fun x y ↦ by
      obtain ⟨ζ, hζ', h⟩ := hsub x y
      simp [← map_sub, h, hζ ζ hζ'])
  have hι : ∀ x, ι (σ x) = f x := fun x ↦ (hf x).symm
  refine ⟨{ toFun := σ
            map_one' := h1
            map_mul' := fun x y ↦ ι.injective ?_
            map_zero' := ι.injective ?_
            map_add' := fun x y ↦ ι.injective ?_ }, fun _ ↦ rfl⟩
  · simp [hι]
  · simp [hι]
  · simp [hι]

/-- **Corollary R'**, bijective case (work package K3a of the Kronecker programme, issue #35):
a bijection `σ : F → F'` as in `exists_ringHom_of_rootsOfUnity` is a field isomorphism. -/
theorem exists_ringEquiv_of_rootsOfUnity {F F' : Type*} [Field F] [CharZero F] [Field F']
    [Nonempty (F' →+* ℂ)] (σ : F → F') (hσ : Function.Bijective σ) (h1 : σ 1 = 1)
    (hmul : ∀ x y, ∃ ζ : F', (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) ∧ σ (x * y) = ζ * σ x * σ y)
    (hsub : ∀ x y, ∃ ζ : F', (∃ n : ℕ, n ≠ 0 ∧ ζ ^ n = 1) ∧ σ x - σ y = ζ * σ (x - y)) :
    ∃ e : F ≃+* F', ∀ x, e x = σ x := by
  obtain ⟨f, hf⟩ := exists_ringHom_of_rootsOfUnity σ h1 hmul hsub
  have hfσ : ⇑f = σ := funext hf
  exact ⟨RingEquiv.ofBijective f (hfσ ▸ hσ), hf⟩

end MilnorAlgDep
