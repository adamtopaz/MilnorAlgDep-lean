module

public import MilnorAlgDep.Kronecker.Integral.TamePair
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# The integral local theory

Blueprint Section 9.6: Lemmas 9.17, 9.18 and Proposition 9.19.

Let `DK`, `DL` be curve data for `(K, k)` and `(L, l)`, and `ψ : Kˣ →* Lˣ` tame-compatible,
torsion-injective, with `ψ (kˣ) ⊆ lˣ`.

* Blueprint Lemma 9.17 (`Kronecker.exists_ord_map_eq_mul`): for every point `P` of `L` at which
  `ord_P ∘ ψ ≠ 0` there are a point `Q` of `K` and `r ∈ ℤ ∖ 0` with `ord_P ∘ ψ = r · ord_Q`.
* Blueprint Lemma 9.18 and Proposition 9.19 (`Kronecker.map_mem_oneUnits_of_ord_eq`,
  `Kronecker.LocalCorrespondence`, `Kronecker.exists_localCorrespondence`): if `ψ` is a
  group isomorphism, `ψ` and `ψ⁻¹` are tame-compatible and `ψ (kˣ) = lˣ`, there are a bijection
  `π` from the points of `L` to the points of `K` and signs `r_P = ±1` with
  `ord_P ∘ ψ = r_P · ord_{π P}`, and `ψ w ≡ 1` at `P` if and only if `w ≡ 1` at `π P`.
-/

@[expose] public section

namespace MilnorAlgDep

namespace Kronecker

open WithZero Function CurveData

variable {K L : Type*} [Field K] [Field L] {k : Subfield K} {l : Subfield L} {X Y : Type*}

/-! ### Blueprint Lemma 9.17: the point under a point -/

section E8

variable (DK : CurveData K k X) {DL : CurveData L l Y} {ψ : Kˣ →* Lˣ}

/-- The values of a homomorphism `Kˣ → ℤ` are the multiples of one of them, which may be chosen
with a prescribed sign. -/
lemma exists_eq_mul_of_ne_zero (φ : Kˣ → ℤ) (hφ : ∀ x y, φ (x * y) = φ x + φ y)
    (h0 : ∃ x, φ x ≠ 0) {ε : ℚ} (hε : ε = 1 ∨ ε = -1) :
    ∃ x₀ : Kˣ, 0 < ε * φ x₀ ∧ ∀ x, ∃ n : ℤ, φ x = n * φ x₀ := by
  let f : Additive Kˣ →+ ℤ :=
    { toFun := fun x ↦ φ x.toMul
      map_zero' := by
        have := hφ 1 1
        simp only [mul_one] at this
        simpa using this
      map_add' := fun x y ↦ hφ x.toMul y.toMul }
  have : IsAddCyclic f.range := AddSubgroup.isAddCyclic f.range
  obtain ⟨⟨g, x₁, hx₁⟩, hg⟩ := exists_zsmul_surjective f.range
  have hmul (x : Kˣ) : ∃ n : ℤ, φ x = n * φ x₁.toMul := by
    obtain ⟨n, hn⟩ := hg ⟨f (.ofMul x), AddMonoidHom.mem_range.2 ⟨_, rfl⟩⟩
    refine ⟨n, ?_⟩
    have := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul, smul_eq_mul] at this
    have e1 : f (.ofMul x) = φ x := rfl
    have e2 : f x₁ = φ x₁.toMul := rfl
    rw [← e1, ← this, ← hx₁, e2]
  have hinv (x : Kˣ) : φ x⁻¹ = -φ x := by
    have := hφ x x⁻¹
    rw [mul_inv_cancel] at this
    have h1 : φ 1 = 0 := by
      have := hφ 1 1
      simp only [mul_one] at this
      linarith
    linarith
  have hne : φ x₁.toMul ≠ 0 := by
    obtain ⟨x, hx⟩ := h0
    obtain ⟨n, hn⟩ := hmul x
    intro h
    rw [h, mul_zero] at hn
    exact hx hn
  rcases hε with rfl | rfl
  · rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨x₁.toMul⁻¹, by rw [hinv, one_mul]; exact_mod_cast neg_pos.2 h, fun x ↦ ?_⟩
      obtain ⟨n, hn⟩ := hmul x
      exact ⟨-n, by rw [hn, hinv]; ring⟩
    · exact ⟨x₁.toMul, by rw [one_mul]; exact_mod_cast h, hmul⟩
  · rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨x₁.toMul, by linarith [(show ((φ x₁.toMul : ℤ) : ℚ) < 0 by
        exact_mod_cast h)], hmul⟩
    · refine ⟨x₁.toMul⁻¹, ?_, fun x ↦ ?_⟩
      · rw [hinv]
        push_cast
        linarith [(show (0 : ℚ) < (φ x₁.toMul : ℤ) by exact_mod_cast h)]
      · obtain ⟨n, hn⟩ := hmul x
        exact ⟨-n, by rw [hn, hinv]; ring⟩

/-- **Blueprint Lemma 9.17** (The point under a point). Let `ψ`
be tame-compatible and torsion-injective with `ψ (kˣ) ⊆ lˣ`, and `P` a point of `L` at which
`ord_P ∘ ψ ≠ 0`. Then there are a point `Q` of `K` and `r ∈ ℤ ∖ 0` with
`ord_P (ψ x) = r · ord_Q x` for all `x`.

Proof: the tame pair `(ord_P ∘ ψ, [ψ])` for `k ⊆ K` (Blueprint Lemma 9.9) has a valuation ring
`O ≠ K` containing `k` whose units are the kernel of `m = ord_P ∘ ψ`, and a sign `ε` with `ε m > 0`
on the maximal ideal (places theorem, Blueprint Theorem 9.12 (b); `trdeg (K | k) ≤ 1`). `m` takes
the values `r ℤ`; if `ε m x₀ = r`, every `x` is `x₀ⁿ` times a unit of `O`, so `O` is discrete and by
(C2) it is `O_Q`. -/
theorem exists_ord_map_eq_mul [CharZero K] (hψ : IsTameCompatible DL ψ)
    (hT1 : ∀ c : Kˣ, (c : K) ∈ k → (ψ c : L) ∈ l)
    (hinj : ∀ c : Kˣ, ψ c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1)
    (P : Y) (hP : ∃ x : Kˣ, DL.ord P (ψ x : L) ≠ 0) :
    ∃ Q : X, ∃ r : ℤ, r ≠ 0 ∧ ∀ x : Kˣ, DL.ord P (ψ x : L) = r * DK.ord Q x := by
  set T := tamePair DL hψ P k hT1 (fun c _ h ↦ hinj c h)
  have hm (x : Kˣ) : T.m x = DL.ord P (ψ x : L) := tamePair_m_units hψ x
  have halg := DK.not_algebraicIndependent
  have hm0 : ∃ z, z ≠ 0 ∧ T.m z ≠ 0 := by
    obtain ⟨x, hx⟩ := hP
    exact ⟨x, x.ne_zero, by rw [hm]; exact_mod_cast hx⟩
  obtain ⟨ε, hε, hS⟩ := TamePair.exists_sign (P := T) halg hm0
  set φ : Kˣ → ℤ := fun x ↦ DL.ord P (ψ x : L)
  have hφ (x y : Kˣ) : φ (x * y) = φ x + φ y := by
    simp only [φ, map_mul, Units.val_mul]
    exact ord_mul (ψ x).ne_zero (ψ y).ne_zero
  obtain ⟨x₀, hx₀pos, hmult⟩ := exists_eq_mul_of_ne_zero φ hφ hP hε
  set O := T.valuationSubring
  -- `m` on quotients by powers of `x₀`
  have hmdiv (x : Kˣ) (n : ℤ) : T.m ((x / x₀ ^ n : Kˣ) : K) = φ x - n * φ x₀ := by
    rw [hm]
    simp only [φ, map_div, map_zpow, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val]
    rw [ord_div (ψ x).ne_zero (zpow_ne_zero _ (ψ x₀).ne_zero), ord_zpow]
    push_cast
    ring
  have hunit (x : Kˣ) : ∃ n : ℤ, O.valuation ((x / x₀ ^ n : Kˣ) : K) = 1 ∧ φ x = n * φ x₀ := by
    obtain ⟨n, hn⟩ := hmult x
    refine ⟨n, (TamePair.valuation_eq_one_iff halg (Units.ne_zero _)).2 ?_, hn⟩
    rw [hmdiv, hn]
    push_cast
    ring
  have hO : O ≠ ⊤ := by
    rw [Ne, TamePair.valuationSubring_eq_top_iff]
    push Not
    exact hm0
  have hk : ∀ c ∈ k, c ∈ O := fun c hc ↦ TamePair.mem_valuationSubring_of_mem hc
  have hcyc : ∃ ϖ : K, ∀ x : K, x ≠ 0 → ∃ n : ℤ, O.valuation (x / ϖ ^ n) = 1 := by
    refine ⟨x₀, fun x hx ↦ ?_⟩
    obtain ⟨n, hn, -⟩ := hunit (Units.mk0 x hx)
    refine ⟨n, ?_⟩
    simpa [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val] using hn
  obtain ⟨Q, hQ⟩ := DK.exists_valuationSubring_eq O hO hk hcyc
  have heq := (DK.v Q).isEquiv_valuation_valuationSubring
  rw [hQ] at heq
  -- `ord_Q (x / x₀ ^ n) = 0` for the `n` of `hunit`
  have hordQ (x : Kˣ) : ∃ n : ℤ, DK.ord Q x = n * DK.ord Q x₀ ∧ φ x = n * φ x₀ := by
    obtain ⟨n, hn, hφn⟩ := hunit x
    refine ⟨n, ?_, hφn⟩
    have h1 : DK.v Q ((x / x₀ ^ n : Kˣ) : K) = 1 := heq.eq_one_iff_eq_one.2 hn
    rw [← ord_eq_zero_iff (Units.ne_zero _)] at h1
    simp only [Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val] at h1
    rw [ord_div x.ne_zero (zpow_ne_zero _ x₀.ne_zero), ord_zpow] at h1
    linarith
  -- `x₀` is a uniformizer at `Q`
  have hx₀Q : DK.ord Q x₀ = 1 := by
    have hpos : 0 < DK.ord Q x₀ := by
      rw [ord_pos_iff x₀.ne_zero]
      exact heq.lt_one_iff_lt_one.2
        ((TamePair.valuation_lt_one_iff_pos halg hS x₀.ne_zero).2 (by rw [hm]; exact hx₀pos))
    obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DK) Q
    obtain ⟨n, hn, -⟩ := hordQ (Units.mk0 ϖ hϖ0)
    rw [Units.val_mk0, hϖ] at hn
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hn.symm with h | h
    · exact h.2
    · linarith [h.2]
  refine ⟨Q, φ x₀, fun h ↦ ?_, fun x ↦ ?_⟩
  · rw [show ((φ x₀ : ℤ) : ℚ) = 0 by exact_mod_cast h, mul_zero] at hx₀pos
    exact lt_irrefl 0 hx₀pos
  obtain ⟨n, hn, hφn⟩ := hordQ x
  rw [hx₀Q, mul_one] at hn
  change φ x = _
  rw [hφn, hn, mul_comm]

end E8

/-! ### Blueprint Lemma 9.18 and Proposition 9.19: the correspondence of points -/

section Forward

variable {DK : CurveData K k X} {DL : CurveData L l Y} {ψ : Kˣ →* Lˣ}

/-- **Blueprint Lemma 9.18** (Exactness):
if `ord_P ∘ ψ = r · ord_Q` with `r = ±1`, then `ψ (1 + 𝔪_Q) ⊆ 1 + 𝔪_P`. For `ord_Q z = 1`, the
tame symbol of `{ψ z, ψ (1 - z)}` at `P` is `ψ (1 - z) (P) ^ (-r)` (one entry is a unit), which
is trivial; so `ψ (1 - z) ≡ 1` exactly, because `r = ±1`. Then use Blueprint Lemma 9.16. -/
theorem map_mem_oneUnits_of_ord_eq (h2 : (2 : K) ≠ 0) (hψ : IsTameCompatible DL ψ) {P : Y}
    {Q : X} {r : ℤ} (hr : r = 1 ∨ r = -1) (hord : ∀ x : Kˣ, DL.ord P (ψ x : L) = r * DK.ord Q x)
    {w : Kˣ} (hw : w ∈ DK.oneUnits Q) : ψ w ∈ DL.oneUnits P := by
  refine map_mem_of_oneUnits h2 (DL.oneUnits P) ψ (fun z hz hzv ↦ ?_) hw
  have hz0 : DL.ord P (ψ (Units.mk0 _ hz) : L) = 0 := by
    rw [hord, Units.val_mk0, (ord_eq_zero_iff hz).2 (Valuation.map_one_sub_of_lt _ (by
      rw [hzv]; simp)), mul_zero]
  have h := hψ.zpow_mem_oneUnits P z hz hz0
  rw [hord, (ord_eq_one_iff z.ne_zero).2 hzv, mul_one] at h
  rcases hr with rfl | rfl
  · rwa [zpow_one] at h
  · rw [zpow_neg_one] at h
    simpa using (DL.oneUnits P).inv_mem h

end Forward

/-- The output of Blueprint Proposition 9.19 (Local correspondence), properties (i) and (ii): a
bijection `π` from the points of `L` to the points of `K` and signs `r_P = ±1`
with `ord_P ∘ ψ = r_P · ord_{π P}`, such that `ψ w ≡ 1` at `P` if and only if `w ≡ 1` at `π P`. -/
structure LocalCorrespondence (DK : CurveData K k X) (DL : CurveData L l Y) (ψ : Kˣ →* Lˣ) where
  /-- The point of `K` under a point of `L`. -/
  π : Y → X
  /-- The ramification sign `r_P`. -/
  r : Y → ℤ
  /-- `π` is a bijection from the points of `L` to the points of `K`. -/
  bijective : Bijective π
  /-- Every ramification sign `r_P` is `1` or `-1`. -/
  r_eq : ∀ P, r P = 1 ∨ r P = -1
  /-- `ord_P ∘ ψ = r_P · ord_{π P}`. -/
  ord_map : ∀ (P : Y) (x : Kˣ), DL.ord P (ψ x : L) = r P * DK.ord (π P) x
  /-- Exactness: `ψ x ≡ 1` at `P` if and only if `x ≡ 1` at `π P`. -/
  map_mem_oneUnits_iff : ∀ (P : Y) (x : Kˣ), ψ x ∈ DL.oneUnits P ↔ x ∈ DK.oneUnits (π P)

namespace LocalCorrespondence

variable {DK : CurveData K k X} {DL : CurveData L l Y} {ψ : Kˣ →* Lˣ}
  (C : LocalCorrespondence DK DL ψ)

theorem v_map_eq_one_iff (P : Y) (x : Kˣ) : DL.v P (ψ x : L) = 1 ↔ DK.v (C.π P) x = 1 := by
  rw [← ord_eq_zero_iff (ψ x).ne_zero, ← ord_eq_zero_iff x.ne_zero, C.ord_map]
  rcases C.r_eq P with h | h <;> simp [h]

/-- **Blueprint Proposition 9.19 (iii)**: for a unit `w` at `π P` with residue `c ∈ kˣ`, `ψ w`
has residue `ψ c`. -/
theorem v_map_sub_lt_one (hT1 : ∀ c : Kˣ, (c : K) ∈ k → (ψ c : L) ∈ l) (P : Y) {w c : Kˣ}
    (hc : (c : K) ∈ k) (hw : DK.v (C.π P) ((w : K) - c) < 1) :
    DL.v P ((ψ w : L) - ψ c) < 1 := by
  have hc1 : DK.v (C.π P) (c : K) = 1 := DK.v_eq_one_of_mem _ hc c.ne_zero
  have hmem : w / c ∈ DK.oneUnits (C.π P) := by
    rw [mem_oneUnits, Units.val_div_eq_div_val,
      show (w : K) / c - 1 = ((w : K) - c) / c by field_simp, map_div₀, hc1, div_one]
    exact hw
  have h := (C.map_mem_oneUnits_iff P _).2 hmem
  rw [mem_oneUnits, map_div, Units.val_div_eq_div_val,
    show (ψ w : L) / ψ c - 1 = ((ψ w : L) - ψ c) / ψ c by field_simp, map_div₀,
    DL.v_eq_one_of_mem P (hT1 c hc) (ψ c).ne_zero, div_one] at h
  exact h

end LocalCorrespondence

/-- **Blueprint Proposition 9.19** (Local correspondence), (i) and (ii). Let `ψ : Kˣ ≃* Lˣ` be a
group isomorphism such that `ψ` and `ψ⁻¹` are tame-compatible and `ψ (kˣ) = lˣ`, in characteristic
`0`. Then there are a bijection `π` from the points of `L` to the points of `K` and signs `r_P = ±1`
with `ord_P ∘ ψ = r_P · ord_{π P}`, and `ψ w ≡ 1` at `P` if and only if `w ≡ 1` at `π P`.

Proof: Blueprint Lemma 9.17 for `ψ` and for `ψ⁻¹` gives `π`, `π'`, `r`, `r'`; then
`ord_Q = r'_Q r_{π' Q} ord_{π π' Q}`, and proportional normalized valuations are equal, so
`π π' = id`, `r'_Q r_{π' Q} = 1`; likewise `π' π = id` and `r_P r'_{π P} = 1`.
Exactness: `map_mem_oneUnits_of_ord_eq` (Blueprint Lemma 9.18) for `ψ` and `ψ⁻¹`. -/
theorem exists_localCorrespondence [CharZero K] [CharZero L] (DK : CurveData K k X)
    (DL : CurveData L l Y) (ψ : Kˣ ≃* Lˣ) (hψ : IsTameCompatible DL ψ.toMonoidHom)
    (hψ' : IsTameCompatible DK ψ.symm.toMonoidHom)
    (hT1 : ∀ c : Kˣ, (c : K) ∈ k ↔ (ψ c : L) ∈ l) :
    Nonempty (LocalCorrespondence DK DL ψ.toMonoidHom) := by
  have hT1' : ∀ c : Lˣ, (c : L) ∈ l → (ψ.symm c : K) ∈ k := fun c hc ↦ by
    rw [hT1, MulEquiv.apply_symm_apply]
    exact hc
  have hinj : ∀ c : Kˣ, ψ.toMonoidHom c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1 := fun c hc ↦
    ⟨1, one_ne_zero, by rw [pow_one]; exact ψ.injective (by rw [map_one]; exact hc)⟩
  have hinj' : ∀ c : Lˣ, ψ.symm.toMonoidHom c = 1 → ∃ n : ℕ, n ≠ 0 ∧ c ^ n = 1 := fun c hc ↦
    ⟨1, one_ne_zero, by rw [pow_one]; exact ψ.symm.injective (by rw [map_one]; exact hc)⟩
  have hP (P : Y) : ∃ x : Kˣ, DL.ord P (ψ.toMonoidHom x : L) ≠ 0 := by
    obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DL) P
    refine ⟨ψ.symm (Units.mk0 ϖ hϖ0), ?_⟩
    simp [hϖ]
  have hQ (Q : X) : ∃ y : Lˣ, DK.ord Q (ψ.symm.toMonoidHom y : K) ≠ 0 := by
    obtain ⟨ϖ, hϖ0, hϖ⟩ := exists_ord_eq_one (D := DK) Q
    refine ⟨ψ (Units.mk0 ϖ hϖ0), ?_⟩
    simp [hϖ]
  choose π r hr0 hord using fun P ↦
    exists_ord_map_eq_mul DK hψ (fun c hc ↦ (hT1 c).1 hc) hinj P (hP P)
  choose π' r' hr0' hord' using fun Q ↦
    exists_ord_map_eq_mul DL hψ' hT1' hinj' Q (hQ Q)
  -- `π ∘ π' = id`
  have h1 (Q : X) : r' Q * r (π' Q) = 1 ∧ Q = π (π' Q) := by
    refine eq_of_ord_eq_mul (D := DK) fun x hx ↦ ?_
    have := hord' Q (ψ (Units.mk0 x hx))
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.symm_apply_apply,
      Units.val_mk0] at this
    rw [this, mul_assoc]
    congr 1
    have := hord (π' Q) (Units.mk0 x hx)
    simpa using this
  have h2 (P : Y) : r P * r' (π P) = 1 ∧ P = π' (π P) := by
    refine eq_of_ord_eq_mul (D := DL) fun y hy ↦ ?_
    have := hord P (ψ.symm (Units.mk0 y hy))
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, MulEquiv.apply_symm_apply,
      Units.val_mk0] at this
    rw [this, mul_assoc]
    congr 1
    have := hord' (π P) (Units.mk0 y hy)
    simpa using this
  have hr (P : Y) : r P = 1 ∨ r P = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (h2 P).1
  have hr' (Q : X) : r' Q = 1 ∨ r' Q = -1 := Int.eq_one_or_neg_one_of_mul_eq_one (h1 Q).1
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have h2L : (2 : L) ≠ 0 := two_ne_zero
  refine ⟨⟨π, r, ?_, hr, hord, fun P x ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩⟩
  · refine ⟨fun P₁ P₂ h ↦ ?_, fun Q ↦ ⟨π' Q, (h1 Q).2.symm⟩⟩
    rw [(h2 P₁).2, (h2 P₂).2, h]
  · have := map_mem_oneUnits_of_ord_eq h2L hψ' (P := π P) (Q := π' (π P)) (hr' (π P))
      (hord' (π P)) (w := ψ x) (by rwa [← (h2 P).2])
    simpa using this
  · exact map_mem_oneUnits_of_ord_eq h2K hψ (hr P) (hord P) h

end Kronecker

end MilnorAlgDep
