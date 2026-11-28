module

public import MilnorAlgDep.CharP.StepA
public import MilnorAlgDep.CharP.DLogA

/-!
# Proposition 6.1 with two `ψ`-independent elements

Blueprint Proposition 6.1 (`prop:levels`): for `H : CharPHyp K l L` with `K` perfect,
`lev ψ(1 - s) = lev ψ(s)`, i.e. `n(s) = 0`, for every `s ∈ K \ k`.

This file replaces the blueprint's proof of Proposition 6.1. The blueprint deduces it from the
gauge (Lemma 6.2) and the cocycle (Lemma 6.3) relations, which need three `ψ`-independent
elements; the argument below needs only two, and none of the gauge, cocycle or quadrangle
machinery. As the other use of the third element (Lemma 6.5(c)) also goes through with two
(`MilnorAlgDep.CharPHyp.exists_Δhom_notMem_span`), Theorem A holds with `d = 2` in every
characteristic.

## The argument

Call `x ∉ k` *small* if `n(x) > 0`. Since `n` is a difference of heights in any model
(`hgtV_sub_hgtV`), it can be computed in a model adapted to the problem at hand.

* Step 0 (`exists_trBasis_pair`): for `ψ`-independent `x, y` there is a transcendence basis `B`
  of `L / l` in which `ψ(x)`, `ψ(y)` have height `0` and `σ_x = dlog_A ψ(x)`,
  `σ_y = dlog_A ψ(y)` are linearly independent over `L_B`.
* Step 1 (`symbolV_mem_span`): the *symbol* `symbolV p B v = dlog_A (p^{-ht v} • v)` of `v ≠ 0`
  is a non-zero vector on the line `ω_B(Q_v)`; if `Q_v = Q_w` and `ht v = 0`, the symbol of `w`
  lies on `L_B · dlog_A v`.
* Step 2 (`ite_symbolV_add`, `hgtV_lt_of_add_eq`, `hgtV_eq_of_add_eq`): if `v₁ + v₂ = v₃` and
  `m` is the least of the three heights, the symbols of those `vᵢ` of height `m` satisfy the
  same relation (apply `dlog_A` to `p^{-m} • vᵢ ∈ W`).
* Lemma P (`n_lt_n_mul`): if `x, y` are `ψ`-independent and small, then `n(x y) > n(x)`. Put
  `u = x (1 - y) / (x - 1)`, so that `1 - x y = (1 - x)(1 - u)`. In the model of Step 0,
  `dlog_A ψ(u) = σ_x` and `dlog_A ψ(x y) = σ_x + σ_y`; Step 2 for
  `ψ(1 - x y) = ψ(1 - x) + ψ(1 - u)` (heights `n(x y)`, `n(x)`, `n(u)`, symbols on the lines
  `σ_x + σ_y`, `σ_x`, `σ_x`) forces `n(x y) > n(x)`.
* Lemma M (`n_mul_eq`): if `x, y` are `ψ`-independent, `x` small, `n(y) = n(1/y) = 0`, then
  `n(x y) = n(x)`: the same relation, now with symbols on three distinct lines
  `σ_x`, `σ_x + μ σ_y`, `σ_x + σ_y` (`μ ≠ 0, 1`), forces the heights `n(x)` and `n(x y)` to be
  equal.
* Lemma F (`n_eq_of_pow_eq`): `n(x) = n(x')` if `x = x'^M`, `1 - x = (1 - x')^M`; with `K`
  perfect of characteristic `q`, every `x` has `q^N`-th roots of this kind (`exists_pow_eq`).
* `n_pow_mul_ge`: iterating Lemma P, `n(x^m y) ≥ n(y) + m` for `ψ`-independent small `x, y`.
* `not_vAlgIndep_of_pos`: hence there are no two `ψ`-independent small elements (apply the
  previous point to a `q^N`-th root of `x` with `q^N > n(x y) - n(y)`).
* `n_eq_zero`: if `n(s₀) ≠ 0`, then `s₀` or `1 - s₀` is small; with one of the two elements of
  (A3), `r`, `ψ`-independent of it, Lemma M (if `n(r) = n(1/r) = 0`) or one of `r, 1 - r, 1/r`
  provides a second small element `ψ`-independent of the first, a contradiction.

## Main statements

* `CharPHyp.n_eq_zero`, `CharPHyp.levDiffV_one_sub`, `CharPHyp.hgtV_one_sub`:
  Proposition 6.1.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf IntermediateField KaehlerDifferential

variable {l L : Type*} [Field l] [Field L] [Algebra l L] {ι : Type*}

/-! ### Two lines in a plane -/

section Lines

variable {F Ω : Type*} [Field F] [AddCommGroup Ω] [Module F Ω] {e₀ e₁ : Ω}

/-- If `e₀, e₁` are linearly independent and `a d - b c ≠ 0`, the lines `F · (a e₀ + b e₁)` and
`F · (c e₀ + d e₁)` meet only in `0`. -/
theorem eq_zero_of_mem_span_of_mem_span (h : LinearIndependent F ![e₀, e₁]) {a b c d : F}
    (hdet : a * d - b * c ≠ 0) {z : Ω} (hz₁ : z ∈ F ∙ (a • e₀ + b • e₁))
    (hz₂ : z ∈ F ∙ (c • e₀ + d • e₁)) : z = 0 := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz₁
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hz₂
  have key : (s * a - t * c) • e₀ + (s * b - t * d) • e₁ = 0 := by
    linear_combination (norm := module) -ht
  obtain ⟨h₀, h₁⟩ := LinearIndependent.pair_iff.1 h _ _ key
  have hs : s * (a * d - b * c) = 0 := by linear_combination d * h₀ - c * h₁
  rw [(mul_eq_zero.1 hs).resolve_right hdet, zero_smul]

/-- If `e₀, e₁` are linearly independent, then `e₀ + b e₁ ≠ 0`. -/
theorem add_smul_ne_zero_of_linearIndependent (h : LinearIndependent F ![e₀, e₁]) (b : F) :
    e₀ + b • e₁ ≠ 0 := by
  intro h0
  have := (LinearIndependent.pair_iff.1 h 1 b (by rw [one_smul]; exact h0)).1
  exact one_ne_zero this

end Lines

/-! ### Heights and `dlog_A` -/

section Symbol

variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectField L]

/-- The *symbol* of `v ∈ V_{L|l}` in the model `L_B`: `dlog_A (p^{-ht v} • v)`. For `v ≠ 0`, the
element `p^{-ht v} • v` has height `0`, so its symbol is a non-zero vector on the line
`ω_B(Q_v)` (`symbolV_ne_zero`, `symbolV_mem_span`). -/
noncomputable def symbolV (B : ι → L) (v : V l L) : Ω[model l B⁄l] :=
  dlogA p B (((p : ℚ) ^ (-hgtV p B v)) • v)

variable [IsRelAlgClosed l L] {B : ι → L} {v w v₁ v₂ v₃ : V l L}

omit [CharP L p] [PerfectField L] [IsRelAlgClosed l L] in
theorem zpow_smul_ne_zero (hv : v ≠ 0) (j : ℤ) : ((p : ℚ) ^ j) • v ≠ 0 :=
  smul_ne_zero (zpow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)) hv

/-- `ht(p^j • v) = ht(v) + j`. -/
theorem hgtV_zpow_smul (hB : IsTranscendenceBasis l B) (hv : v ≠ 0) (j : ℤ) :
    hgtV p B (((p : ℚ) ^ j) • v) = hgtV p B v + j := by
  have hp := (Fact.out : p.Prime)
  rw [hgtV_smul p hB hv (zpow_ne_zero j (Nat.cast_ne_zero.2 hp.ne_zero)), padicValRat.zpow,
    padicValRat.self hp.one_lt, mul_one]

/-- If `m ≤ ht(v)`, then `p^{-m} • v ∈ W`. -/
theorem zpow_smul_mem_W (hB : IsTranscendenceBasis l B) (hv : v ≠ 0) {m : ℤ}
    (hm : m ≤ hgtV p B v) : ((p : ℚ) ^ (-m)) • v ∈ W l p B :=
  (mem_W_iff p hB).2 (Or.inr (by rw [hgtV_zpow_smul p hB hv]; omega))

/-- An element of positive height lies in `W` and is killed by `dlog_A` (Lemma 6.4(b)). -/
theorem dlogA_eq_zero_of_hgtV_pos (hB : IsTranscendenceBasis l B) (hv : v ≠ 0)
    (h : 0 < hgtV p B v) : v ∈ W l p B ∧ dlogA p B v = 0 := by
  have hW : v ∈ W l p B := (mem_W_iff p hB).2 (Or.inr h.le)
  refine ⟨hW, ?_⟩
  by_contra hne
  have := (dlogA_ne_zero_iff p hB hW hv).1 hne
  omega

/-- An element of `W` with `dlog_A v ≠ 0` is non-zero of height `0` (Lemma 6.4(b)). -/
theorem hgtV_eq_zero_of_dlogA_ne_zero (hB : IsTranscendenceBasis l B) (hW : v ∈ W l p B)
    (h : dlogA p B v ≠ 0) : v ≠ 0 ∧ hgtV p B v = 0 := by
  have hv : v ≠ 0 := by
    rintro rfl
    exact h (dlogA_zero p)
  exact ⟨hv, (dlogA_ne_zero_iff p hB hW hv).1 h⟩

/-- The symbol of `v ≠ 0` is non-zero. -/
theorem symbolV_ne_zero (hB : IsTranscendenceBasis l B) (hv : v ≠ 0) : symbolV p B v ≠ 0 := by
  have h0 : hgtV p B (((p : ℚ) ^ (-hgtV p B v)) • v) = 0 := by
    rw [hgtV_zpow_smul p hB hv]
    ring
  exact (dlogA_ne_zero_iff p hB (zpow_smul_mem_W p hB hv le_rfl) (zpow_smul_ne_zero p hv _)).2 h0

/-- `dlog_A (p^{-m} • v)` is the symbol of `v` if `m = ht v` and `0` if `m < ht v`. -/
theorem dlogA_zpow_smul (hB : IsTranscendenceBasis l B) (hv : v ≠ 0) {m : ℤ}
    (hm : m ≤ hgtV p B v) :
    dlogA p B (((p : ℚ) ^ (-m)) • v) = if hgtV p B v = m then symbolV p B v else 0 := by
  split_ifs with h
  · rw [symbolV, h]
  · have hpos : 0 < hgtV p B (((p : ℚ) ^ (-m)) • v) := by
      rw [hgtV_zpow_smul p hB hv]
      omega
    exact (dlogA_eq_zero_of_hgtV_pos p hB (zpow_smul_ne_zero p hv _) hpos).2

/-- **Step 1** of the proof of Proposition 6.1: if `Q_v = Q_w` and `ht v = 0`, then the symbol of
`w` lies on the line `L_B · dlog_A v` (both span `ω_B(Q_v)`, Lemma 6.4(b)). -/
theorem symbolV_mem_span (hB : IsTranscendenceBasis l B) (h : SamePointV l v w)
    (hv : hgtV p B v = 0) : symbolV p B w ∈ (model l B) ∙ dlogA p B v := by
  have hw := h.ne_zero_right
  have hw' : hgtV p B (((p : ℚ) ^ (-hgtV p B w)) • w) = 0 := by
    rw [hgtV_zpow_smul p hB hw]
    ring
  have hsp : SamePointV l (((p : ℚ) ^ (-hgtV p B w)) • w) v :=
    h.symm.smul_left (zpow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  have e : (model l B) ∙ symbolV p B w = (model l B) ∙ dlogA p B v := by
    rw [symbolV, span_dlogA_eq_omega p hB hw', span_dlogA_eq_omega p hB hv]
    exact omega_eq_of_samePoint p hB (hsp.samePoint_vRep p)
  rw [← e]
  exact Submodule.mem_span_singleton_self _

/-- Step 1, for two elements of height `0` of the same point. -/
theorem dlogA_mem_span (hB : IsTranscendenceBasis l B) (h : SamePointV l v w)
    (hv : hgtV p B v = 0) (hw : hgtV p B w = 0) : dlogA p B w ∈ (model l B) ∙ dlogA p B v := by
  have := symbolV_mem_span p hB h hv
  rwa [symbolV, hw, neg_zero, zpow_zero, one_smul] at this

/-- **Step 2** of the proof of Proposition 6.1: if `v₁ + v₂ = v₃` and `m` is at most each of the
three heights, then the symbols of the `vᵢ` of height `m` satisfy the same relation (apply
`dlog_A` to `p^{-m} • v₃ = p^{-m} • v₁ + p^{-m} • v₂` in `W`). -/
theorem ite_symbolV_add (hB : IsTranscendenceBasis l B) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (h₃ : v₃ ≠ 0) (hsum : v₁ + v₂ = v₃) {m : ℤ} (hm₁ : m ≤ hgtV p B v₁) (hm₂ : m ≤ hgtV p B v₂)
    (hm₃ : m ≤ hgtV p B v₃) :
    (if hgtV p B v₃ = m then symbolV p B v₃ else 0) =
      (if hgtV p B v₁ = m then symbolV p B v₁ else 0) +
        (if hgtV p B v₂ = m then symbolV p B v₂ else 0) := by
  rw [← dlogA_zpow_smul p hB h₁ hm₁, ← dlogA_zpow_smul p hB h₂ hm₂, ← dlogA_zpow_smul p hB h₃ hm₃,
    ← dlogA_add p (zpow_smul_mem_W p hB h₁ hm₁) (zpow_smul_mem_W p hB h₂ hm₂), ← smul_add, hsum]

/-- Step 2, first consequence (used for Lemma P): if `v₁ + v₂ = v₃`, the symbols of `v₁, v₂` lie
in a subspace `S` and that of `v₃` does not, then `ht v₁ < ht v₃`. -/
theorem hgtV_lt_of_add_eq (hB : IsTranscendenceBasis l B) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (h₃ : v₃ ≠ 0) (hsum : v₁ + v₂ = v₃) {S : Submodule (model l B) Ω[model l B⁄l]}
    (hs₁ : symbolV p B v₁ ∈ S) (hs₂ : symbolV p B v₂ ∈ S) (hs₃ : symbolV p B v₃ ∉ S) :
    hgtV p B v₁ < hgtV p B v₃ := by
  set m := min (hgtV p B v₁) (min (hgtV p B v₂) (hgtV p B v₃)) with hm
  have key := ite_symbolV_add p hB h₁ h₂ h₃ hsum (m := m) (by omega) (by omega) (by omega)
  have hR : ((if hgtV p B v₁ = m then symbolV p B v₁ else 0) +
      (if hgtV p B v₂ = m then symbolV p B v₂ else 0)) ∈ S := by
    refine S.add_mem ?_ ?_ <;> split_ifs <;> simp [hs₁, hs₂]
  by_cases e₃ : hgtV p B v₃ = m
  · rw [ite_eq_left e₃] at key
    exact absurd (key ▸ hR) hs₃
  by_cases e₁ : hgtV p B v₁ = m
  · omega
  have e₂ : hgtV p B v₂ = m := by omega
  rw [ite_eq_right e₃, ite_eq_right e₁, ite_eq_left e₂, zero_add] at key
  exact absurd key.symm (symbolV_ne_zero p hB h₂)

/-- Step 2, second consequence (used for Lemma M): if `v₁ + v₂ = v₃`, the symbols lie on subspaces
`S₁, S₂, S₃` with `S₁ ∩ S₂ = S₂ ∩ S₃ = 0`, then `ht v₁ = ht v₃`. -/
theorem hgtV_eq_of_add_eq (hB : IsTranscendenceBasis l B) (h₁ : v₁ ≠ 0) (h₂ : v₂ ≠ 0)
    (h₃ : v₃ ≠ 0) (hsum : v₁ + v₂ = v₃) {S₁ S₂ S₃ : Submodule (model l B) Ω[model l B⁄l]}
    (hs₁ : symbolV p B v₁ ∈ S₁) (hs₂ : symbolV p B v₂ ∈ S₂) (hs₃ : symbolV p B v₃ ∈ S₃)
    (h₁₂ : ∀ z ∈ S₁, z ∈ S₂ → z = 0) (h₂₃ : ∀ z ∈ S₂, z ∈ S₃ → z = 0) :
    hgtV p B v₁ = hgtV p B v₃ := by
  set m := min (hgtV p B v₁) (min (hgtV p B v₂) (hgtV p B v₃)) with hm
  have key := ite_symbolV_add p hB h₁ h₂ h₃ hsum (m := m) (by omega) (by omega) (by omega)
  have n₁ := symbolV_ne_zero p hB h₁
  have n₂ := symbolV_ne_zero p hB h₂
  have n₃ := symbolV_ne_zero p hB h₃
  by_cases e₁ : hgtV p B v₁ = m
  · by_cases e₃ : hgtV p B v₃ = m
    · omega
    by_cases e₂ : hgtV p B v₂ = m
    · rw [ite_eq_right e₃, ite_eq_left e₁, ite_eq_left e₂] at key
      refine absurd (h₁₂ _ hs₁ ?_) n₁
      rw [eq_neg_of_add_eq_zero_left key.symm]
      exact S₂.neg_mem hs₂
    · rw [ite_eq_right e₃, ite_eq_left e₁, ite_eq_right e₂, add_zero] at key
      exact absurd key.symm n₁
  · by_cases e₂ : hgtV p B v₂ = m
    · by_cases e₃ : hgtV p B v₃ = m
      · rw [ite_eq_left e₃, ite_eq_right e₁, ite_eq_left e₂, zero_add] at key
        refine absurd (h₂₃ _ hs₂ ?_) n₂
        rw [← key]
        exact hs₃
      · rw [ite_eq_right e₃, ite_eq_right e₁, ite_eq_left e₂, zero_add] at key
        exact absurd key.symm n₂
    · have e₃ : hgtV p B v₃ = m := by omega
      rw [ite_eq_left e₃, ite_eq_right e₁, ite_eq_right e₂, add_zero] at key
      exact absurd key n₃

/-- **Step 0** of the proof of Proposition 6.1: for an algebraically independent family `v` of
elements of `V`, there is a transcendence basis `B` of `L / l` (containing the chosen
representatives of the `v i`) in which every `v i` has height `0` and the `dlog_A (v i)` are
linearly independent over `L_B`. -/
theorem exists_trBasis_dlogA {κ : Type*} {v : κ → V l L} (h : VAlgIndep l v) :
    ∃ s : Set L, IsTranscendenceBasis l ((↑) : s → L) ∧ (∀ i, hgtV p ((↑) : s → L) (v i) = 0) ∧
      LinearIndependent (model l ((↑) : s → L)) fun i ↦ dlogA p ((↑) : s → L) (v i) := by
  have hr := (vAlgIndep_iff_algebraicIndependent_vRep p).1 h
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset hr.to_subtype_range
  have hmemt (i : κ) : (vRep p (v i) : L) ∈ t := hst ⟨i, rfl⟩
  refine ⟨t, ht, fun i ↦ hgt_apply p ht ⟨_, hmemt i⟩, ?_⟩
  -- the representatives `vRep (v i)` are distinct elements of the transcendence basis
  let f : κ → t := fun i ↦ ⟨_, hmemt i⟩
  have hf : Function.Injective f := fun i j hij ↦ hr.injective (congrArg Subtype.val hij)
  have hmem (i : κ) : (vRep p (v i) : L) ∈ model l ((↑) : t → L) := self_mem_model _ (f i)
  have hne (i : κ) : (⟨_, hmem i⟩ : model l ((↑) : t → L)) ≠ 0 :=
    fun h0 ↦ Units.ne_zero _ (congrArg Subtype.val h0)
  have hN (i : κ) := natCast_model_ne_zero p (B := ((↑) : t → L)) (isVRep_vRep p (v i))
  -- `dlog_A (v i) = (N i)⁻¹ (a i)⁻¹ • d (a i)`
  let w : κ → (model l ((↑) : t → L))ˣ := fun i ↦
    Units.mk0 (((vRepNat p (v i) : ℕ) : model l ((↑) : t → L))⁻¹ *
      (⟨_, hmem i⟩ : model l ((↑) : t → L))⁻¹)
      (mul_ne_zero (inv_ne_zero (hN i)) (inv_ne_zero (hne i)))
  have hfun : (fun i ↦ dlogA p ((↑) : t → L) (v i)) =
      w • fun i ↦ modelD l ((↑) : t → L) ((f i : t) : L) := by
    ext i
    rw [Pi.smul_apply', Units.smul_def, Units.val_mk0, mul_smul,
      dlogA_eq p (isVRep_vRep p (v i)) (hmem i), modelDLog_of_mem (hmem i)]
  rw [hfun, LinearIndependent.units_smul_iff]
  exact (linearIndependent_modelD ht.1).comp f hf

/-- **Step 0** for a pair: for algebraically independent `v, w` there is a transcendence basis
`B` with `ht v = ht w = 0` and `dlog_A v`, `dlog_A w` linearly independent over `L_B`. -/
theorem exists_trBasis_pair {v w : V l L} (h : VAlgIndep l ![v, w]) :
    ∃ s : Set L, IsTranscendenceBasis l ((↑) : s → L) ∧ hgtV p ((↑) : s → L) v = 0 ∧
      hgtV p ((↑) : s → L) w = 0 ∧ LinearIndependent (model l ((↑) : s → L))
        ![dlogA p ((↑) : s → L) v, dlogA p ((↑) : s → L) w] := by
  obtain ⟨s, hB, hh, hli⟩ := exists_trBasis_dlogA p h
  refine ⟨s, hB, hh 0, hh 1, ?_⟩
  convert hli using 1
  ext i
  fin_cases i <;> rfl

end Symbol

namespace CharPHyp

variable {K : Type*} [Field K] (H : CharPHyp K l L)
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectField L] [IsRelAlgClosed l L]

/-! ### Heights of `ψ(1 - s)` and the element `u` -/

/-- `ht ψ(1 - s) = ht ψ(s) + n(s)`, in any model. -/
theorem hgtV_ψK_one_sub {B : ι → L} (hB : IsTranscendenceBasis l B) {s : K} (hs : s ∉ H.k) :
    hgtV p B (H.ψK (1 - s)) = hgtV p B (H.ψK s) + H.n p s := by
  have := hgtV_sub_hgtV p hB (H.samePointV_one_sub hs)
  rw [n]
  omega

omit [PerfectField L] [IsRelAlgClosed l L] in
/-- `ψ(u) = ψ(x) + ψ(1 - y) - ψ(1 - x)` for `u = x (1 - y) / (x - 1)`. -/
theorem ψK_u {x y : K} (hx : x ∉ H.k) (hy : 1 - y ≠ 0) :
    H.ψK (x * (1 - y) / (x - 1)) = H.ψK x + H.ψK (1 - y) - H.ψK (1 - x) := by
  have hx0 := H.ne_zero_of_notMem hx
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hx (h ▸ one_mem _)
  rw [H.ψK_div (mul_ne_zero hx0 hy) hx1, H.ψK_mul hx0 hy, show x - 1 = -(1 - x) by ring, ψK_neg]

omit [PerfectField L] [IsRelAlgClosed l L] in
/-- `ψ(1 - x y) = ψ(1 - x) + ψ(1 - u)` for `u = x (1 - y) / (x - 1)`, from
`1 - x y = (1 - x)(1 - u)`. -/
theorem ψK_one_sub_mul {x y : K} (hx : x ∉ H.k) (hu : x * (1 - y) / (x - 1) ∉ H.k) :
    H.ψK (1 - x * y) = H.ψK (1 - x) + H.ψK (1 - x * (1 - y) / (x - 1)) := by
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.2 fun h ↦ hx (h ▸ one_mem _)
  have e : 1 - x * y = (1 - x) * (1 - x * (1 - y) / (x - 1)) := by
    field_simp
    ring
  rw [e, H.ψK_mul (H.ne_zero_of_notMem (H.one_sub_notMem hx))
    (H.ne_zero_of_notMem (H.one_sub_notMem hu))]

/-- The element `u = x (1 - y) / (x - 1)` in a model where `ψ(x)` has height `0`, for `x` small:
as `ψ(1 - x)` has positive height, `dlog_A ψ(u) = dlog_A ψ(x) + dlog_A ψ(1 - y)`; if this is
non-zero, then `u ∉ k` and `ψ(u)` has height `0`. -/
theorem u_spec {x y : K} (hx : x ∉ H.k) (hxpos : 0 < H.n p x) (hy : 1 - y ≠ 0) {B : ι → L}
    (hB : IsTranscendenceBasis l B) (hx0 : hgtV p B (H.ψK x) = 0)
    (hW : H.ψK (1 - y) ∈ W l p B) (hne : dlogA p B (H.ψK x) + dlogA p B (H.ψK (1 - y)) ≠ 0) :
    x * (1 - y) / (x - 1) ∉ H.k ∧ hgtV p B (H.ψK (x * (1 - y) / (x - 1))) = 0 ∧
      dlogA p B (H.ψK (x * (1 - y) / (x - 1))) =
        dlogA p B (H.ψK x) + dlogA p B (H.ψK (1 - y)) := by
  have hxW : H.ψK x ∈ W l p B := (mem_W_iff p hB).2 (Or.inr hx0.ge)
  obtain ⟨h1W, h1d⟩ := dlogA_eq_zero_of_hgtV_pos p hB (H.ψK_ne_zero (H.one_sub_notMem hx))
    (by rw [H.hgtV_ψK_one_sub p hB hx, hx0, zero_add]; exact hxpos)
  have hd : dlogA p B (H.ψK (x * (1 - y) / (x - 1))) =
      dlogA p B (H.ψK x) + dlogA p B (H.ψK (1 - y)) := by
    rw [H.ψK_u hx hy, dlogA_sub p (add_mem hxW hW) h1W, dlogA_add p hxW hW, h1d, sub_zero]
  have huW : H.ψK (x * (1 - y) / (x - 1)) ∈ W l p B := by
    rw [H.ψK_u hx hy]
    exact sub_mem (add_mem hxW hW) h1W
  obtain ⟨hu0, huh⟩ := hgtV_eq_zero_of_dlogA_ne_zero p hB huW (hd ▸ hne)
  exact ⟨fun hk ↦ hu0 (H.ψK_eq_zero_iff.2 hk), huh, hd⟩

/-- The product `x y` in a model where `ψ(x)`, `ψ(y)` have height `0`: if
`dlog_A ψ(x) + dlog_A ψ(y) ≠ 0`, then `x y ∉ k`, `ψ(x y)` has height `0` and
`dlog_A ψ(x y) = dlog_A ψ(x) + dlog_A ψ(y)`. -/
theorem mul_spec {x y : K} (hx : x ∉ H.k) (hy : y ∉ H.k) {B : ι → L}
    (hB : IsTranscendenceBasis l B) (hx0 : hgtV p B (H.ψK x) = 0) (hy0 : hgtV p B (H.ψK y) = 0)
    (hne : dlogA p B (H.ψK x) + dlogA p B (H.ψK y) ≠ 0) :
    x * y ∉ H.k ∧ hgtV p B (H.ψK (x * y)) = 0 ∧
      dlogA p B (H.ψK (x * y)) = dlogA p B (H.ψK x) + dlogA p B (H.ψK y) := by
  have hxW : H.ψK x ∈ W l p B := (mem_W_iff p hB).2 (Or.inr hx0.ge)
  have hyW : H.ψK y ∈ W l p B := (mem_W_iff p hB).2 (Or.inr hy0.ge)
  have e := H.ψK_mul (H.ne_zero_of_notMem hx) (H.ne_zero_of_notMem hy)
  have hd : dlogA p B (H.ψK (x * y)) = dlogA p B (H.ψK x) + dlogA p B (H.ψK y) := by
    rw [e, dlogA_add p hxW hyW]
  have hW : H.ψK (x * y) ∈ W l p B := by
    rw [e]
    exact add_mem hxW hyW
  obtain ⟨h0, hh⟩ := hgtV_eq_zero_of_dlogA_ne_zero p hB hW (hd ▸ hne)
  exact ⟨fun hk ↦ h0 (H.ψK_eq_zero_iff.2 hk), hh, hd⟩

/-! ### Lemmas P, M and F -/

/-- **Lemma P** (proof of Proposition 6.1): if `x, y` are `ψ`-independent and both *small*
(`n(x), n(y) > 0`), then `n(x y) > n(x)`. -/
theorem n_lt_n_mul {x y : K} (hxy : VAlgIndep l ![H.ψK x, H.ψK y]) (hx : 0 < H.n p x)
    (hy : 0 < H.n p y) : H.n p x < H.n p (x * y) := by
  have hxk : x ∉ H.k := fun hk ↦ hxy.ne_zero 0 (H.ψK_eq_zero_iff.2 hk)
  have hyk : y ∉ H.k := fun hk ↦ hxy.ne_zero 1 (H.ψK_eq_zero_iff.2 hk)
  obtain ⟨s, hB, hx0, hy0, hli⟩ := exists_trBasis_pair p hxy
  -- `ψ(1 - y)` has positive height, so `dlog_A ψ(1 - y) = 0` and `dlog_A ψ(u) = σ_x`
  obtain ⟨hy1W, hy1d⟩ := dlogA_eq_zero_of_hgtV_pos p hB
    (H.ψK_ne_zero (H.one_sub_notMem hyk))
    (by rw [H.hgtV_ψK_one_sub p hB hyk, hy0, zero_add]; exact hy)
  have hσx : dlogA p ((↑) : s → L) (H.ψK x) ≠ 0 := hli.ne_zero 0
  obtain ⟨hu, hu0, hud⟩ := H.u_spec p hxk hx (H.ne_zero_of_notMem (H.one_sub_notMem hyk)) hB
    hx0 hy1W (by rwa [hy1d, add_zero])
  rw [hy1d, add_zero] at hud
  -- `dlog_A ψ(x y) = σ_x + σ_y`
  have hne : dlogA p ((↑) : s → L) (H.ψK x) + dlogA p ((↑) : s → L) (H.ψK y) ≠ 0 := by
    simpa using add_smul_ne_zero_of_linearIndependent hli 1
  obtain ⟨hxyk, hxy0, hxyd⟩ := H.mul_spec p hxk hyk hB hx0 hy0 hne
  -- Step 2 for `ψ(1 - x y) = ψ(1 - x) + ψ(1 - u)`
  have key := hgtV_lt_of_add_eq p hB (H.ψK_ne_zero (H.one_sub_notMem hxk))
    (H.ψK_ne_zero (H.one_sub_notMem hu)) (H.ψK_ne_zero (H.one_sub_notMem hxyk))
    (H.ψK_one_sub_mul hxk hu).symm (S := (model l ((↑) : s → L)) ∙ dlogA p _ (H.ψK x))
    (symbolV_mem_span p hB (H.samePointV_one_sub hxk).symm hx0)
    (hud ▸ symbolV_mem_span p hB (H.samePointV_one_sub hu).symm hu0) ?_
  · rwa [H.hgtV_ψK_one_sub p hB hxk, H.hgtV_ψK_one_sub p hB hxyk, hx0, hxy0, zero_add,
      zero_add] at key
  · -- the symbol of `ψ(1 - x y)` is a non-zero multiple of `σ_x + σ_y`
    intro hmem
    have h₃ := symbolV_mem_span p hB (H.samePointV_one_sub hxyk).symm hxy0
    rw [hxyd] at h₃
    refine symbolV_ne_zero p hB (H.ψK_ne_zero (H.one_sub_notMem hxyk))
      (eq_zero_of_mem_span_of_mem_span hli (a := 1) (b := 0) (c := 1) (d := 1) (by simp) ?_ ?_)
    · rwa [one_smul, zero_smul, add_zero]
    · rwa [one_smul, one_smul]

/-- **Lemma M** (proof of Proposition 6.1): if `x, y` are `ψ`-independent, `x` is small and `y`
has no defect (`n(y) = n(1/y) = 0`), then `n(x y) = n(x)`. -/
theorem n_mul_eq {x y : K} (hxy : VAlgIndep l ![H.ψK x, H.ψK y]) (hx : 0 < H.n p x)
    (hy : H.n p y = 0) (hy' : H.n p y⁻¹ = 0) : H.n p (x * y) = H.n p x := by
  have hxk : x ∉ H.k := fun hk ↦ hxy.ne_zero 0 (H.ψK_eq_zero_iff.2 hk)
  have hyk : y ∉ H.k := fun hk ↦ hxy.ne_zero 1 (H.ψK_eq_zero_iff.2 hk)
  obtain ⟨s, hB, hx0, hy0, hli⟩ := exists_trBasis_pair p hxy
  set σx := dlogA p ((↑) : s → L) (H.ψK x)
  set σy := dlogA p ((↑) : s → L) (H.ψK y)
  -- `ψ(1 - y)` has height `0` and `dlog_A ψ(1 - y) = μ σ_y` with `μ ≠ 0`
  have hyW : H.ψK y ∈ W l p ((↑) : s → L) := (mem_W_iff p hB).2 (Or.inr hy0.ge)
  have hy1k := H.one_sub_notMem hyk
  have hy1h : hgtV p ((↑) : s → L) (H.ψK (1 - y)) = 0 := by
    rw [H.hgtV_ψK_one_sub p hB hyk, hy0, hy, add_zero]
  have hy1W : H.ψK (1 - y) ∈ W l p ((↑) : s → L) := (mem_W_iff p hB).2 (Or.inr hy1h.ge)
  have hτ0 : dlogA p ((↑) : s → L) (H.ψK (1 - y)) ≠ 0 :=
    (dlogA_ne_zero_iff p hB hy1W (H.ψK_ne_zero hy1k)).2 hy1h
  obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1
    (dlogA_mem_span p hB (H.samePointV_one_sub hyk).symm hy0 hy1h)
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hμ
    exact hτ0 hμ.symm
  -- `μ ≠ 1`, as `ψ(1 - y) - ψ(y) = ψ(1 - 1/y)` has height `0` (`n(1/y) = 0`)
  have hμ1 : μ ≠ 1 := by
    rintro rfl
    have hsp := H.samePointV_one_sub_sub hyk
    have hh : hgtV p ((↑) : s → L) (H.ψK (1 - y) - H.ψK y) = 0 := by
      have := hgtV_sub_hgtV p hB hsp
      rw [← H.n_inv p hyk, hy', hy0] at this
      omega
    have := (dlogA_ne_zero_iff p hB (sub_mem hy1W hyW) hsp.ne_zero_left).2 hh
    rw [dlogA_sub p hy1W hyW, ← hμ, one_smul, sub_self] at this
    exact this rfl
  -- `dlog_A ψ(u) = σ_x + μ σ_y` and `dlog_A ψ(x y) = σ_x + σ_y`
  obtain ⟨hu, hu0, hud⟩ := H.u_spec p hxk hx (H.ne_zero_of_notMem hy1k) hB hx0 hy1W
    (by rw [← hμ]; exact add_smul_ne_zero_of_linearIndependent hli μ)
  rw [← hμ] at hud
  have hne : σx + σy ≠ 0 := by simpa using add_smul_ne_zero_of_linearIndependent hli 1
  obtain ⟨hxyk, hxy0, hxyd⟩ := H.mul_spec p hxk hyk hB hx0 hy0 hne
  -- Step 2 for `ψ(1 - x y) = ψ(1 - x) + ψ(1 - u)`, with symbols on three distinct lines
  have key := hgtV_eq_of_add_eq p hB (H.ψK_ne_zero (H.one_sub_notMem hxk))
    (H.ψK_ne_zero (H.one_sub_notMem hu)) (H.ψK_ne_zero (H.one_sub_notMem hxyk))
    (H.ψK_one_sub_mul hxk hu).symm (S₁ := (model l ((↑) : s → L)) ∙ σx)
    (S₂ := (model l ((↑) : s → L)) ∙ (σx + μ • σy))
    (S₃ := (model l ((↑) : s → L)) ∙ (σx + σy))
    (symbolV_mem_span p hB (H.samePointV_one_sub hxk).symm hx0)
    (hud ▸ symbolV_mem_span p hB (H.samePointV_one_sub hu).symm hu0)
    (hxyd ▸ symbolV_mem_span p hB (H.samePointV_one_sub hxyk).symm hxy0) ?_ ?_
  · rw [H.hgtV_ψK_one_sub p hB hxk, H.hgtV_ψK_one_sub p hB hxyk, hx0, hxy0] at key
    omega
  · intro z hz₁ hz₂
    refine eq_zero_of_mem_span_of_mem_span hli (a := 1) (b := 0) (c := 1) (d := μ)
      (by simpa using hμ0) ?_ ?_
    · rwa [one_smul, zero_smul, add_zero]
    · rwa [one_smul]
  · intro z hz₂ hz₃
    refine eq_zero_of_mem_span_of_mem_span hli (a := 1) (b := μ) (c := 1) (d := 1)
      (by rw [mul_one, mul_one, sub_ne_zero]; exact hμ1.symm) ?_ ?_
    · rwa [one_smul]
    · rwa [one_smul, one_smul]

/-- **Lemma F** (proof of Proposition 6.1): if `x = x'^M` and `1 - x = (1 - x')^M` with `M ≥ 1`
(e.g. `M` a power of the characteristic of `K`), then `n(x) = n(x')`: both arguments of the level
difference are multiplied by `M`. -/
theorem n_eq_of_pow_eq {x x' : K} (hx' : x' ∉ H.k) {M : ℕ} (hM : 0 < M)
    (h₁ : x' ^ M = x) (h₂ : (1 - x') ^ M = 1 - x) : H.n p x = H.n p x' := by
  have hM' : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have e₁ : H.ψK x = (M : ℚ) • H.ψK x' := by rw [← h₁, ψK_pow, Nat.cast_smul_eq_nsmul]
  have e₂ : H.ψK (1 - x) = (M : ℚ) • H.ψK (1 - x') := by rw [← h₂, ψK_pow, Nat.cast_smul_eq_nsmul]
  have hsp := H.samePointV_one_sub hx'
  rw [n, n, e₁, e₂, levDiffV_smul_left p hM' (hsp.smul_right hM'), levDiffV_smul_right p hM' hsp]
  ring

omit [PerfectField L] [IsRelAlgClosed l L] in
include H in
/-- In the perfect field `K` of characteristic `q > 0` (A4), every `x` has a `q^N`-th root `x'`,
and then `(1 - x')^{q^N} = 1 - x`. -/
theorem exists_pow_eq [PerfectField K] (x : K) (N : ℕ) :
    ∃ x' : K, x' ^ ringChar K ^ N = x ∧ (1 - x') ^ ringChar K ^ N = 1 - x := by
  set q := ringChar K
  have hq : q.Prime := (CharP.char_is_prime_or_zero K q).resolve_right H.A4
  have : Fact q.Prime := ⟨hq⟩
  have : CharP K q := ringChar.charP K
  have h₁ : (iterateFrobeniusEquiv K q N).symm x ^ q ^ N = x := by
    rw [← iterateFrobenius_def, ← coe_iterateFrobeniusEquiv, RingEquiv.apply_symm_apply]
  exact ⟨_, h₁, by rw [sub_pow_char_pow, one_pow, h₁]⟩

/-- Iterating Lemma P: if `x, y` are `ψ`-independent and small, then `n(x^m y) ≥ n(y) + m`, and
`x^m y` is `ψ`-independent of `x`. -/
theorem n_pow_mul_ge {x y : K} (hxy : VAlgIndep l ![H.ψK x, H.ψK y]) (hx : 0 < H.n p x)
    (hy : 0 < H.n p y) (m : ℕ) :
    H.n p y + m ≤ H.n p (x ^ m * y) ∧ VAlgIndep l ![H.ψK x, H.ψK (x ^ m * y)] := by
  have hx0 : x ≠ 0 := fun h0 ↦ hxy.ne_zero 0 (by simp [h0])
  have hy0 : y ≠ 0 := fun h0 ↦ hxy.ne_zero 1 (by simp [h0])
  induction m with
  | zero =>
    rw [pow_zero, one_mul, Nat.cast_zero, add_zero]
    exact ⟨le_rfl, hxy⟩
  | succ m ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hz : x ^ m * y ≠ 0 := mul_ne_zero (pow_ne_zero m hx0) hy0
    have e : x ^ (m + 1) * y = x ^ m * y * x := by ring
    have hlt := H.n_lt_n_mul p ih₂.pair_swap (by omega) hx
    rw [e]
    refine ⟨by push_cast; omega, ?_⟩
    rw [H.ψK_mul hz hx0]
    exact ih₂.add_of_mem_pointGroup (mem_pointGroup_pointV _)

/-- There are no two `ψ`-independent small elements (proof of Proposition 6.1): for a
`q^N`-th root `x'` of `x`, `n(x') = n(x) > 0` (Lemma F), so `n(x y) = n(x'^{q^N} y) ≥ n(y) + q^N`
for all `N`. -/
theorem not_vAlgIndep_of_pos [PerfectField K] {x y : K} (hx : 0 < H.n p x) (hy : 0 < H.n p y) :
    ¬ VAlgIndep l ![H.ψK x, H.ψK y] := by
  intro hxy
  have hxk : x ∉ H.k := fun hk ↦ hxy.ne_zero 0 (H.ψK_eq_zero_iff.2 hk)
  have hyk : y ∉ H.k := fun hk ↦ hxy.ne_zero 1 (H.ψK_eq_zero_iff.2 hk)
  have hq : (ringChar K).Prime := (CharP.char_is_prime_or_zero K _).resolve_right H.A4
  set N := (H.n p (x * y) - H.n p y).toNat
  have hN : N < ringChar K ^ N := Nat.lt_pow_self hq.one_lt
  obtain ⟨x', h₁, h₂⟩ := H.exists_pow_eq x N
  have hx' : x' ∉ H.k := fun hk ↦ hxk (h₁ ▸ pow_mem hk _)
  have hn := H.n_eq_of_pow_eq p hx' (pow_pos hq.pos N) h₁ h₂
  -- `x'` and `y` are `ψ`-independent, as `Q_{x'} = Q_x`
  have hpt : pointV l (H.ψK x') = pointV l (H.ψK x) := by
    rw [← h₁, ψK_pow, ← Nat.cast_smul_eq_nsmul ℚ,
      pointV_smul (Nat.cast_ne_zero.2 (pow_ne_zero _ hq.ne_zero))]
  have hx'y : VAlgIndep l ![H.ψK x', H.ψK y] := by
    rw [vAlgIndep_pair_iff (H.ψK_ne_zero hx') (H.ψK_ne_zero hyk), hpt]
    exact (vAlgIndep_pair_iff (H.ψK_ne_zero hxk) (H.ψK_ne_zero hyk)).1 hxy
  have key := (H.n_pow_mul_ge p hx'y (hn ▸ hx) hy (ringChar K ^ N)).1
  rw [h₁] at key
  have hN' : (N : ℤ) < ((ringChar K ^ N : ℕ) : ℤ) := by exact_mod_cast hN
  omega

/-! ### Proposition 6.1 -/

/-- **Blueprint Proposition 6.1**: `n(s) = 0`, i.e. `lev ψ(1 - s) = lev ψ(s)`, for every
`s ∈ K \ k`.

This proof replaces the blueprint's and needs only the two elements `x 0`, `x 1` of (A3). If
`n(s) ≠ 0`, then `x = s` or `x = 1 - s` is small, and one of `x 0`, `x 1`, say `r`, is
`ψ`-independent of `x`. If `n(r) = n(1/r) = 0`, then `x r` is small (Lemma M) and
`ψ`-independent of `x`; otherwise one of `r`, `1 - r`, `1/r` is small, and it lies in the point
of `r`. Either way there are two `ψ`-independent small elements, which is impossible
(`not_vAlgIndep_of_pos`). -/
theorem n_eq_zero [PerfectField K] {s : K} (hs : s ∉ H.k) : H.n p s = 0 := by
  by_contra hn
  -- a small element `x`
  obtain ⟨x, hxk, hx⟩ : ∃ x, x ∉ H.k ∧ 0 < H.n p x := by
    rcases lt_or_gt_of_ne hn with h | h
    · exact ⟨1 - s, H.one_sub_notMem hs, by rw [H.n_one_sub p hs]; omega⟩
    · exact ⟨s, hs, h⟩
  -- an element `r` of (A3) which is `ψ`-independent of `x`
  obtain ⟨i, hi⟩ := H.exists_vAlgIndep_x hxk
  set r : K := (H.x i : K)
  have hrk : r ∉ H.k := H.x_notMem i
  have htr : ∀ t : K, t ∉ H.k → pointV l (H.ψK t) = pointV l (H.ψK r) →
      VAlgIndep l ![H.ψK x, H.ψK t] := by
    intro t ht hpt
    rw [vAlgIndep_pair_iff (H.ψK_ne_zero hxk) (H.ψK_ne_zero ht), hpt]
    exact (vAlgIndep_pair_iff (H.ψK_ne_zero hxk) (H.ψK_ne_zero hrk)).1 hi
  by_cases hdef : H.n p r = 0 ∧ H.n p r⁻¹ = 0
  · -- `r` has no defect: `x r` is small (Lemma M) and `ψ`-independent of `x`
    have hxr := H.n_mul_eq p hi hx hdef.1 hdef.2
    have hind : VAlgIndep l ![H.ψK x, H.ψK (x * r)] := by
      rw [H.ψK_mul (H.ne_zero_of_notMem hxk) (H.ne_zero_of_notMem hrk), add_comm]
      exact hi.add_of_mem_pointGroup (mem_pointGroup_pointV _)
    exact H.not_vAlgIndep_of_pos p hx (hxr ▸ hx) hind
  · -- otherwise one of `r`, `1 - r`, `1/r` is small
    obtain ⟨t, htk, ht, hpt⟩ : ∃ t, t ∉ H.k ∧ 0 < H.n p t ∧
        pointV l (H.ψK t) = pointV l (H.ψK r) := by
      rcases lt_trichotomy (H.n p r) 0 with h | h | h
      · exact ⟨1 - r, H.one_sub_notMem hrk, by rw [H.n_one_sub p hrk]; omega,
          H.pointV_ψK_one_sub hrk⟩
      · have h' := H.n_inv_nonneg_of_n_eq_zero p hrk h
        have h'' : H.n p r⁻¹ ≠ 0 := fun h0 ↦ hdef ⟨h, h0⟩
        exact ⟨r⁻¹, H.inv_notMem hrk, by omega, by rw [ψK_inv, pointV_neg]⟩
      · exact ⟨r, hrk, h, rfl⟩
    exact H.not_vAlgIndep_of_pos p hx ht (htr t htk hpt)

/-- **Blueprint Proposition 6.1** (`prop:levels`): for every `x ∈ K \ k`,
`lev ψ(1 - x) = lev ψ(x)`. -/
theorem levDiffV_one_sub [PerfectField K] {x : K} (hx : x ∉ H.k) :
    levDiffV p (H.ψK (1 - x)) (H.ψK x) = 0 :=
  H.n_eq_zero p hx

/-- **Blueprint Proposition 6.1**, in terms of heights: `ψ(1 - x)` and `ψ(x)` have the same
height with respect to any transcendence basis. -/
theorem hgtV_one_sub [PerfectField K] {B : ι → L} (hB : IsTranscendenceBasis l B)
    {x : K} (hx : x ∉ H.k) : hgtV p B (H.ψK (1 - x)) = hgtV p B (H.ψK x) := by
  rw [H.hgtV_ψK_one_sub p hB hx, H.n_eq_zero p hx, add_zero]

end CharPHyp

end MilnorAlgDep
