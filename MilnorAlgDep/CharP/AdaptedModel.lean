module

public import MilnorAlgDep.CharP.StepATwo
public import MilnorAlgDep.StepB.Abstract

/-!
# The adapted model, `K₀` and `Δ`

Blueprint Section 6.3 (`ss:model`) with `Γ = ℤ`, and the application of the abstract Step B
(Sections 6.4, 6.5) to it. The group `W` and `dlog_A` (Lemma 6.4) are in
`MilnorAlgDep.CharP.DLogA`.

## The field `K₀` and `Δ` (Lemma 6.5)

For `H : CharPHyp K l L`:

* `CharPHyp.trBasis p`, `CharPHyp.B p`: a transcendence basis of `L / l` containing the chosen
  representatives `ρ p (x i)` of `ψ(x i)`; `CharPHyp.F p = L_B`.
* `CharPHyp.K₀ p : Subfield K`: `K₀ = {0} ∪ ψ⁻¹(W)` (Lemma 6.5(a); closure under addition uses
  Proposition 6.1 through `CharPHyp.ψK_one_sub_mem_W`, see `CharPHyp.K₀_add_mem`).
* `CharPHyp.Δhom p : K₀ˣ → Ω_B`, `Δ = dlog_A ∘ ψ`, and the hypotheses (H0)-(H3) of the abstract
  Step B: `Δhom_neg_one`, `Δhom_eq_zero_iff_one_sub` and `Δhom_one_sub_mem_span` (Lemma 6.5(b)),
  `linearIndependent_Δhom_x` and `exists_Δhom_notMem_span` (Lemma 6.5(c)).
* `CharPHyp.data p : StepBData K₀ F Ω_B`; `CharPHyp.μ_mem_pointV` (Lemma 6.5(b), `μ(x) ∈ Q_x`).
* `CharPHyp.τ p : K₀ →+* L`, the field embedding of Proposition 6.9, and
  `CharPHyp.ringChar_eq`: `char K = char L`.

## Deviation from the blueprint

Lemma 6.5(c) is proved with the two elements `x₀, x₁` of (A3) instead of three, and with four
elements instead of all `p² + p + 1` monomials: their `Δ`'s are pairwise non-proportional, and a
line contains at most one of them, so one of them avoids any three given lines
(`exists_notMem_span_four`). The four elements are `x₀, x₁, x₀ x₁` and `x₀ / x₁` if `p ≠ 2`,
`x₀ + x₁` if `p = 2` (then `Δ(x₀ + x₁) = μ Δ(x₀) + (1 - μ) Δ(x₁)` with `μ ≠ 0, 1` by
Lemma 6.5(b)).
-/

@[expose] public section

namespace MilnorAlgDep

open VOf IntermediateField KaehlerDifferential

variable {l L : Type*} [Field l] [Field L] [Algebra l L] {ι : Type*}

/-! ### Four vectors avoiding three lines (linear algebra for Lemma 6.5(c)) -/

section FourVectors

variable {F Ω : Type*} [Field F] [AddCommGroup Ω] [Module F Ω]

/-- Blueprint Lemma 6.5(c), linear algebra part: if the four vectors `u₀, u₁, u₂, u₃` are pairwise
linearly independent, then for any three vectors `vₖ` one of the `uᵢ` lies on none of the lines
`F ∙ vₖ` (each line contains at most one of them). -/
theorem exists_notMem_span_four {u₀ u₁ u₂ u₃ : Ω} (h₀₁ : LinearIndependent F ![u₀, u₁])
    (h₀₂ : LinearIndependent F ![u₀, u₂]) (h₀₃ : LinearIndependent F ![u₀, u₃])
    (h₁₂ : LinearIndependent F ![u₁, u₂]) (h₁₃ : LinearIndependent F ![u₁, u₃])
    (h₂₃ : LinearIndependent F ![u₂, u₃]) (v₁ v₂ v₃ : Ω) :
    ∃ i : Fin 4, ![u₀, u₁, u₂, u₃] i ∉ F ∙ v₁ ∧ ![u₀, u₁, u₂, u₃] i ∉ F ∙ v₂ ∧
      ![u₀, u₁, u₂, u₃] i ∉ F ∙ v₃ := by
  set u : Fin 4 → Ω := ![u₀, u₁, u₂, u₃]
  have hu : ∀ i j : Fin 4, i < j → LinearIndependent F ![u i, u j] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
  by_contra hcon
  push Not at hcon
  -- each `u i` lies on one of the three lines, `F ∙ v_{c i}`
  have hc : ∀ i, ∃ k : Fin 3, u i ∈ F ∙ (![v₁, v₂, v₃] k) := by
    intro i
    by_cases h1 : u i ∈ F ∙ v₁
    · exact ⟨0, h1⟩
    by_cases h2 : u i ∈ F ∙ v₂
    · exact ⟨1, h2⟩
    exact ⟨2, hcon i h1 h2⟩
  choose c hc using hc
  -- and distinct `u i` lie on distinct lines
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact notMem_span_singleton_of_mem_of_linearIndependent (hu i j hlt) (hc i) (hij ▸ hc j)
    · exact notMem_span_singleton_of_mem_of_linearIndependent (hu j i hlt) (hc j) (hij ▸ hc i)
  have := Fintype.card_le_of_injective c hinj
  simp at this

/-- Two vectors with coordinates `(α, β)`, `(γ, δ)` in a basis `e₀, e₁` of a plane are linearly
independent if `α δ - β γ ≠ 0`. -/
theorem linearIndependent_pair_of_coords {e₀ e₁ u w : Ω} (h : LinearIndependent F ![e₀, e₁])
    {α β γ δ : F} (hu : u = α • e₀ + β • e₁) (hw : w = γ • e₀ + δ • e₁)
    (hdet : α * δ - β * γ ≠ 0) : LinearIndependent F ![u, w] := by
  rw [hu, hw]
  exact linearIndependent_pair_smul_add h hdet

end FourVectors

/-! ### The adapted model, `K₀` and `Δ` (Lemma 6.5) -/

namespace CharPHyp

variable {K : Type*} [Field K] (H : CharPHyp K l L)
variable (p : ℕ) [Fact p.Prime] [CharP L p] [PerfectField L]

/-- Blueprint Section 6.3: the representatives `ρ p (x i)` of `ψ(x i)` extend to a transcendence
basis of `L / l`. -/
theorem exists_trBasis : ∃ s : Set L, IsTranscendenceBasis l ((↑) : s → L) ∧
    ∀ i, (H.ρ p (H.x i) : L) ∈ s := by
  have h := (vAlgIndep_iff_algebraicIndependent_vRep p).1 H.vAlgIndep_x
  obtain ⟨t, hst, ht⟩ := exists_isTranscendenceBasis_superset h.to_subtype_range
  exact ⟨t, ht, fun i ↦ hst ⟨i, rfl⟩⟩

/-- Blueprint Section 6.3: the transcendence basis `A ⊇ {a₁, a₂}` of `L / l`, as a set. -/
noncomputable def trBasis : Set L :=
  (H.exists_trBasis p).choose

/-- The transcendence basis `A`, as a family. -/
def B : H.trBasis p → L :=
  Subtype.val

theorem isTranscendenceBasis_B : IsTranscendenceBasis l (H.B p) :=
  (H.exists_trBasis p).choose_spec.1

theorem ρ_x_mem_trBasis (i : Fin 2) : (H.ρ p (H.x i) : L) ∈ H.trBasis p :=
  (H.exists_trBasis p).choose_spec.2 i

/-- Blueprint Section 6.3: the adapted model `F = L_A`. -/
noncomputable abbrev F : IntermediateField l L :=
  model l (H.B p)

variable [IsRelAlgClosed l L]

/-- The `x i` have height `0` (their representatives belong to `A`). -/
theorem hgtV_x (i : Fin 2) : hgtV p (H.B p) (H.ψK (H.x i)) = 0 :=
  hgt_apply p (H.isTranscendenceBasis_B p) ⟨_, H.ρ_x_mem_trBasis p i⟩

variable [PerfectField K]

/-- Blueprint Lemma 6.5(b), first assertion: if `x ∈ K₀ \ k` then `1 - x ∈ K₀` (by
Proposition 6.1, `ψ(1 - x)` and `ψ(x)` have the same height). -/
theorem ψK_one_sub_mem_W {x : K} (hx : x ∉ H.k) (h : H.ψK x ∈ W l p (H.B p)) :
    H.ψK (1 - x) ∈ W l p (H.B p) := by
  have hB := H.isTranscendenceBasis_B p
  rw [mem_W_iff p hB] at h ⊢
  rw [H.hgtV_one_sub p hB hx]
  exact Or.inr (h.resolve_left (H.ψK_ne_zero hx))

/-- Blueprint Lemma 6.5(a): `{0} ∪ ψ⁻¹(W)` is closed under addition (this uses
Proposition 6.1 through Lemma 6.5(b)). -/
theorem K₀_add_mem {x y : K} (hx : H.ψK x ∈ W l p (H.B p)) (hy : H.ψK y ∈ W l p (H.B p)) :
    H.ψK (x + y) ∈ W l p (H.B p) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rwa [add_zero]
  rcases eq_or_ne x 0 with rfl | hx0
  · rwa [zero_add]
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · rw [hxy, ψK_zero]
    exact zero_mem _
  -- `x + y = y (1 - s)` with `s = -x/y`
  rw [H.ψK_add hy0 hxy]
  refine add_mem hy ?_
  by_cases hs : -x / y ∈ H.k
  · rw [H.ψK_eq_zero_iff.2 (sub_mem (one_mem _) hs)]
    exact zero_mem _
  refine H.ψK_one_sub_mem_W p hs ?_
  rw [H.ψK_div (neg_ne_zero.2 hx0) hy0, ψK_neg]
  exact sub_mem hx hy

/-- **Blueprint Lemma 6.5(a)**: the subfield `K₀ = {0} ∪ ψ⁻¹(W)` of `K`. (Since `ψK 0 = 0 ∈ W`,
its carrier is `{x | ψK x ∈ W}`.) -/
noncomputable def K₀ : Subfield K where
  carrier := {x | H.ψK x ∈ W l p (H.B p)}
  mul_mem' {x y} hx hy := by
    change H.ψK (x * y) ∈ W l p (H.B p)
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    rcases eq_or_ne y 0 with rfl | hy0
    · simp
    rw [H.ψK_mul hx0 hy0]
    exact add_mem hx hy
  one_mem' := by
    change H.ψK 1 ∈ W l p (H.B p)
    rw [ψK_one]
    exact zero_mem _
  add_mem' hx hy := H.K₀_add_mem p hx hy
  zero_mem' := by
    change H.ψK 0 ∈ W l p (H.B p)
    rw [ψK_zero]
    exact zero_mem _
  neg_mem' {x} hx := by
    change H.ψK (-x) ∈ W l p (H.B p)
    rw [ψK_neg]
    exact hx
  inv_mem' x hx := by
    change H.ψK x⁻¹ ∈ W l p (H.B p)
    rw [ψK_inv]
    exact neg_mem hx

theorem mem_K₀_iff {x : K} : x ∈ H.K₀ p ↔ H.ψK x ∈ W l p (H.B p) :=
  Iff.rfl

theorem mem_K₀_iff_hgtV {x : K} (hx : x ∉ H.k) :
    x ∈ H.K₀ p ↔ 0 ≤ hgtV p (H.B p) (H.ψK x) := by
  rw [mem_K₀_iff, mem_W_iff p (H.isTranscendenceBasis_B p), or_iff_right (H.ψK_ne_zero hx)]

/-- `k ⊆ K₀` (Lemma 6.5(a)). -/
theorem mem_K₀_of_mem {x : K} (hx : x ∈ H.k) : x ∈ H.K₀ p := by
  rw [mem_K₀_iff, H.ψK_eq_zero_iff.2 hx]
  exact zero_mem _

theorem x_mem_K₀ (i : Fin 2) : (H.x i : K) ∈ H.K₀ p := by
  rw [H.mem_K₀_iff_hgtV p (H.x_notMem i), H.hgtV_x p i]

/-- The elements `x i` of (A3), as units of `K₀`. -/
noncomputable def xK₀ (i : Fin 2) : (H.K₀ p)ˣ :=
  Units.mk0 ⟨H.x i, H.x_mem_K₀ p i⟩ fun h ↦ (H.x i).ne_zero (congrArg Subtype.val h)

theorem ψ_units_map_subtype (u : (H.K₀ p)ˣ) :
    H.ψ (.ofMul (Units.map ((H.K₀ p).subtype : H.K₀ p →* K) u)) = H.ψK ((u : H.K₀ p) : K) := by
  rw [← ψK_units, Units.coe_map]
  rfl

/-- `ψ` restricted to `K₀ˣ`, as a homomorphism to `W`. -/
noncomputable def ψW : Additive (H.K₀ p)ˣ →+ W l p (H.B p) :=
  (H.ψ.comp (MonoidHom.toAdditive (Units.map ((H.K₀ p).subtype : H.K₀ p →* K)))).codRestrict
    _ fun x ↦ by
      change H.ψ (.ofMul (Units.map ((H.K₀ p).subtype : H.K₀ p →* K) (Additive.toMul x))) ∈ _
      rw [ψ_units_map_subtype]
      exact (Additive.toMul x : (H.K₀ p)ˣ).val.2

/-- Blueprint Section 6.3: `Δ = dlog_A ∘ ψ : K₀ˣ → Ω_A`. -/
noncomputable def Δhom : Additive (H.K₀ p)ˣ →+ Ω[H.F p⁄l] :=
  (dlogAHom l p (H.B p)).comp (H.ψW p)

theorem Δhom_apply (x : (H.K₀ p)ˣ) :
    H.Δhom p (.ofMul x) = dlogA p (H.B p) (H.ψK ((x : H.K₀ p) : K)) := by
  rw [← ψ_units_map_subtype]
  rfl

/-- (H0): `Δ(-1) = 0`. -/
theorem Δhom_neg_one : H.Δhom p (.ofMul (-1)) = 0 := by
  rw [Δhom_apply, Units.val_neg, Units.val_one, Subfield.coe_neg, Subfield.coe_one, ψK_neg_one,
    dlogA_zero]

/-- (H1), **Blueprint Lemma 6.5(b)**: for `x ∈ K₀`, `x` is primitive iff `1 - x` is (by
Proposition 6.1, `ψ(x)` and `ψ(1 - x)` have the same height). -/
theorem Δhom_eq_zero_iff_one_sub (x : (H.K₀ p)ˣ) (hx : (1 : H.K₀ p) - x ≠ 0) :
    H.Δhom p (.ofMul x) = 0 ↔ H.Δhom p (.ofMul (Units.mk0 (1 - x) hx)) = 0 := by
  have hB := H.isTranscendenceBasis_B p
  have e : (((1 : H.K₀ p) - x : H.K₀ p) : K) = 1 - ((x : H.K₀ p) : K) := rfl
  rw [Δhom_apply, Δhom_apply, Units.val_mk0, e]
  set y : K := ((x : H.K₀ p) : K)
  have hW : H.ψK y ∈ W l p (H.B p) := (H.mem_K₀_iff p).1 (x : H.K₀ p).2
  by_cases hy : y ∈ H.k
  · rw [H.ψK_eq_zero_iff.2 hy, H.ψK_eq_zero_iff.2 (sub_mem (one_mem _) hy)]
  have h1 := dlogA_ne_zero_iff p hB hW (H.ψK_ne_zero hy)
  have h2 := dlogA_ne_zero_iff p hB (H.ψK_one_sub_mem_W p hy hW)
    (H.ψK_ne_zero (H.one_sub_notMem hy))
  rw [H.hgtV_one_sub p hB hy] at h2
  exact not_iff_not.1 (h1.trans h2.symm)

/-- (H2), **Blueprint Lemma 6.5(b)**: for primitive `x`, `Δ(1 - x) ∈ F · Δ(x)` (both span
`ω_A(Q_x)`, by Lemma 6.4(b) and Proposition 6.1). -/
theorem Δhom_one_sub_mem_span (x : (H.K₀ p)ˣ) (hx : (1 : H.K₀ p) - x ≠ 0)
    (h : H.Δhom p (.ofMul x) ≠ 0) :
    H.Δhom p (.ofMul (Units.mk0 (1 - x) hx)) ∈ (H.F p) ∙ H.Δhom p (.ofMul x) := by
  have hB := H.isTranscendenceBasis_B p
  have e : (((1 : H.K₀ p) - x : H.K₀ p) : K) = 1 - ((x : H.K₀ p) : K) := rfl
  rw [Δhom_apply] at h
  rw [Δhom_apply, Δhom_apply, Units.val_mk0, e]
  set y : K := ((x : H.K₀ p) : K)
  have hW : H.ψK y ∈ W l p (H.B p) := (H.mem_K₀_iff p).1 (x : H.K₀ p).2
  have hy : y ∉ H.k := fun hk ↦ h (by rw [H.ψK_eq_zero_iff.2 hk, dlogA_zero])
  -- `ψ(x)` and `ψ(1 - x)` both have height `0` (Proposition 6.1)
  have h0 := (dlogA_ne_zero_iff p hB hW (H.ψK_ne_zero hy)).1 h
  have h1 : hgtV p (H.B p) (H.ψK (1 - y)) = 0 := by rw [H.hgtV_one_sub p hB hy, h0]
  -- so `Δ(x)` and `Δ(1 - x)` both span `ω_A(Q_x)` (Lemma 6.4(b))
  have hspan : (H.F p) ∙ dlogA p (H.B p) (H.ψK (1 - y)) =
      (H.F p) ∙ dlogA p (H.B p) (H.ψK y) := by
    rw [span_dlogA_eq_omega p hB h1, span_dlogA_eq_omega p hB h0]
    exact omega_eq_of_samePoint p hB ((H.samePointV_one_sub hy).samePoint_vRep p)
  rw [← hspan]
  exact Submodule.mem_span_singleton_self _

/-- **Blueprint Lemma 6.5(c)**: the two elements `x 0, x 1` of (A3) are primitive and
`Δ(x 0), Δ(x 1)` are linearly independent: `Δ(x i) = N_i⁻¹ • dlog a_i`, where `(N_i, a_i)` is the
chosen representative of `ψ(x i)` and the `a_i` belong to the transcendence basis `A`. -/
theorem linearIndependent_Δhom_x :
    LinearIndependent (H.F p) fun i ↦ H.Δhom p (.ofMul (H.xK₀ p i)) := by
  have hB := H.isTranscendenceBasis_B p
  -- the representatives `a i = ρ (x i)` are distinct elements of the transcendence basis `A`
  have hinj : Function.Injective fun i ↦ (H.ρ p (H.x i) : L) :=
    ((vAlgIndep_iff_algebraicIndependent_vRep p).1 H.vAlgIndep_x).injective
  let f : Fin 2 → H.trBasis p := fun i ↦ ⟨_, H.ρ_x_mem_trBasis p i⟩
  have hf : Function.Injective f := fun i j hij ↦ hinj (congrArg Subtype.val hij)
  have hmem (i : Fin 2) : (H.ρ p (H.x i) : L) ∈ H.F p := self_mem_model (H.B p) (f i)
  have hne (i : Fin 2) : (⟨_, hmem i⟩ : H.F p) ≠ 0 :=
    fun h0 ↦ Units.ne_zero _ (congrArg Subtype.val h0)
  have hN (i : Fin 2) := natCast_model_ne_zero p (B := H.B p) (H.isVRep_ρ p (H.x i))
  -- `Δ(x i) = (N i)⁻¹ (a i)⁻¹ • d (a i)`
  let w : Fin 2 → (H.F p)ˣ := fun i ↦
    Units.mk0 (((vRepNat p (H.ψK (H.x i)) : ℕ) : H.F p)⁻¹ * (⟨_, hmem i⟩ : H.F p)⁻¹)
      (mul_ne_zero (inv_ne_zero (hN i)) (inv_ne_zero (hne i)))
  have hfun : (fun i ↦ H.Δhom p (.ofMul (H.xK₀ p i))) =
      w • fun i ↦ modelD l (H.B p) (H.B p (f i)) := by
    ext i
    rw [Δhom_apply, Pi.smul_apply', Units.smul_def, Units.val_mk0, mul_smul]
    change dlogA p (H.B p) (H.ψK (H.x i)) = _
    rw [dlogA_eq p (H.isVRep_ρ p (H.x i)) (hmem i), modelDLog_of_mem (hmem i)]
    rfl
  rw [hfun, LinearIndependent.units_smul_iff]
  exact (linearIndependent_modelD hB.1).comp f hf

/-- (H3), **Blueprint Lemma 6.5(c)**: for any three lines (or vectors) in `Ω_A` there is a
primitive `z` such that `F · Δ(z)` is none of them.

Only the two elements `x₀ = x 0`, `x₁ = x 1` of (A3) are used: the four elements `x₀`, `x₁`,
`x₀ x₁` and, if `p ≠ 2`, `x₀ / x₁` (with `Δ = Δ₀ - Δ₁`), if `p = 2`, `x₁ (1 - s) = x₀ + x₁` for
`s = -x₀/x₁` (with `Δ = μ Δ₀ + (1 - μ) Δ₁`, where `Δ(1 - s) = μ Δ(s)` and `μ ≠ 0, 1` by (H1) and
(H2)), have pairwise non-proportional `Δ`'s (`exists_notMem_span_four`). -/
theorem exists_Δhom_notMem_span (v₁ v₂ v₃ : Ω[H.F p⁄l]) : ∃ z : (H.K₀ p)ˣ,
    H.Δhom p (.ofMul z) ∉ (H.F p) ∙ v₁ ∧ H.Δhom p (.ofMul z) ∉ (H.F p) ∙ v₂ ∧
      H.Δhom p (.ofMul z) ∉ (H.F p) ∙ v₃ := by
  set x₀ := H.xK₀ p 0
  set x₁ := H.xK₀ p 1
  have hli : LinearIndependent (H.F p) ![H.Δhom p (.ofMul x₀), H.Δhom p (.ofMul x₁)] := by
    convert H.linearIndependent_Δhom_x p using 1
    ext i
    fin_cases i <;> rfl
  -- it suffices to find two more units whose `Δ`'s are pairwise non-proportional with `Δ₀, Δ₁`
  suffices h : ∃ (z₂ z₃ : (H.K₀ p)ˣ) (a₂ b₂ a₃ b₃ : H.F p),
      H.Δhom p (.ofMul z₂) = a₂ • H.Δhom p (.ofMul x₀) + b₂ • H.Δhom p (.ofMul x₁) ∧
      H.Δhom p (.ofMul z₃) = a₃ • H.Δhom p (.ofMul x₀) + b₃ • H.Δhom p (.ofMul x₁) ∧
      a₂ ≠ 0 ∧ b₂ ≠ 0 ∧ a₃ ≠ 0 ∧ b₃ ≠ 0 ∧ a₂ * b₃ - b₂ * a₃ ≠ 0 by
    obtain ⟨z₂, z₃, a₂, b₂, a₃, b₃, h₂, h₃, ha₂, hb₂, ha₃, hb₃, hdet⟩ := h
    have c₀ : H.Δhom p (.ofMul x₀) =
        (1 : H.F p) • H.Δhom p (.ofMul x₀) + (0 : H.F p) • H.Δhom p (.ofMul x₁) := by simp
    have c₁ : H.Δhom p (.ofMul x₁) =
        (0 : H.F p) • H.Δhom p (.ofMul x₀) + (1 : H.F p) • H.Δhom p (.ofMul x₁) := by simp
    obtain ⟨i, hi⟩ := exists_notMem_span_four
      (linearIndependent_pair_of_coords hli c₀ c₁ (by simp))
      (linearIndependent_pair_of_coords hli c₀ h₂ (by simpa using hb₂))
      (linearIndependent_pair_of_coords hli c₀ h₃ (by simpa using hb₃))
      (linearIndependent_pair_of_coords hli c₁ h₂ (by simpa using ha₂))
      (linearIndependent_pair_of_coords hli c₁ h₃ (by simpa using ha₃))
      (linearIndependent_pair_of_coords hli h₂ h₃ hdet) v₁ v₂ v₃
    fin_cases i
    · exact ⟨x₀, hi⟩
    · exact ⟨x₁, hi⟩
    · exact ⟨z₂, hi⟩
    · exact ⟨z₃, hi⟩
  have hmul : H.Δhom p (.ofMul (x₀ * x₁)) =
      (1 : H.F p) • H.Δhom p (.ofMul x₀) + (1 : H.F p) • H.Δhom p (.ofMul x₁) := by
    rw [ofMul_mul, map_add, one_smul, one_smul]
  by_cases h2 : (2 : H.F p) = 0
  · -- `p = 2`: `s = -x₀/x₁` is primitive and `Δ(1 - s) = μ Δ(s)` with `μ ≠ 0, 1`
    have hneg (z : (H.K₀ p)ˣ) : H.Δhom p (.ofMul (-z)) = H.Δhom p (.ofMul z) := by
      rw [← neg_one_mul, ofMul_mul, map_add, H.Δhom_neg_one p, zero_add]
    have hone (z : (H.K₀ p)ˣ) (hz : H.Δhom p (.ofMul z) ≠ 0) : (1 : H.K₀ p) - z ≠ 0 := by
      intro h0
      refine hz ?_
      rw [show z = 1 from Units.ext (sub_eq_zero.1 h0).symm, ofMul_one, map_zero]
    set s : (H.K₀ p)ˣ := -(x₀ * x₁⁻¹)
    have hΔs : H.Δhom p (.ofMul s) =
        (1 : H.F p) • H.Δhom p (.ofMul x₀) + (-1 : H.F p) • H.Δhom p (.ofMul x₁) := by
      rw [hneg, ofMul_mul, ofMul_inv, map_add, map_neg, one_smul, neg_one_smul]
    have hs0 : H.Δhom p (.ofMul s) ≠ 0 := by
      rw [hΔs, one_smul]
      exact add_smul_ne_zero_of_linearIndependent hli _
    have h1s := hone s hs0
    have h1s0 : H.Δhom p (.ofMul (Units.mk0 _ h1s)) ≠ 0 :=
      fun h ↦ hs0 ((H.Δhom_eq_zero_iff_one_sub p s h1s).2 h)
    obtain ⟨μ, hμ⟩ := Submodule.mem_span_singleton.1 (H.Δhom_one_sub_mem_span p s h1s hs0)
    have hμ0 : μ ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hμ
      exact h1s0 hμ.symm
    have hμ1 : μ ≠ 1 := by
      -- otherwise `Δ(1 - 1/s) = Δ(-(1 - s)/s) = 0`, although `1/s` is primitive
      rintro rfl
      rw [one_smul] at hμ
      have hsi : H.Δhom p (.ofMul s⁻¹) ≠ 0 := by
        rw [ofMul_inv, map_neg, neg_ne_zero]
        exact hs0
      have h1si := hone s⁻¹ hsi
      refine hsi ((H.Δhom_eq_zero_iff_one_sub p s⁻¹ h1si).2 ?_)
      have e : Units.mk0 _ h1si = -(Units.mk0 _ h1s * s⁻¹) := by
        ext
        simp only [Units.val_mk0, Units.val_neg, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [sub_mul, one_mul, mul_inv_cancel₀ s.ne_zero, neg_sub]
      rw [e, hneg, ofMul_mul, ofMul_inv, map_add, map_neg, ← hμ, add_neg_cancel]
    refine ⟨x₀ * x₁, x₁ * Units.mk0 _ h1s, 1, 1, μ, 1 - μ, hmul, ?_, one_ne_zero, one_ne_zero,
      hμ0, sub_ne_zero.2 hμ1.symm, ?_⟩
    · rw [ofMul_mul, map_add, ← hμ, hΔs]
      module
    · intro h
      exact one_ne_zero (by linear_combination h + μ * h2 : (1 : H.F p) = 0)
  · -- `p ≠ 2`: `Δ(x₀ / x₁) = Δ₀ - Δ₁`
    refine ⟨x₀ * x₁, x₀ * x₁⁻¹, 1, 1, 1, -1, hmul, ?_, one_ne_zero, one_ne_zero, one_ne_zero,
      neg_ne_zero.2 one_ne_zero, ?_⟩
    · rw [ofMul_mul, ofMul_inv, map_add, map_neg, one_smul, neg_one_smul]
    · intro h
      exact h2 (by linear_combination -h)

/-- The data of the abstract Step B (blueprint Sections 6.4, 6.5) for `Δ = dlog_A ∘ ψ`, with
`K₀`, `F = L_A` and `Ω = Ω_A`. -/
noncomputable def data : StepBData (H.K₀ p) (H.F p) Ω[H.F p⁄l] :=
  StepBData.ofAddMonoidHom (H.Δhom p) (H.Δhom_neg_one p) (H.Δhom_eq_zero_iff_one_sub p)
    (H.Δhom_one_sub_mem_span p) (H.exists_Δhom_notMem_span p)

theorem data_Δ (x : H.K₀ p) : (H.data p).Δ x = dlogA p (H.B p) (H.ψK x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [(H.data p).Δ_zero, ZeroMemClass.coe_zero, ψK_zero, dlogA_zero]
  · rw [data, StepBData.ofAddMonoidHom_Δ_of_ne_zero _ _ _ _ _ hx, Δhom_apply, Units.val_mk0]

/-- Blueprint Section 6.3: `x ∈ K₀` is *primitive* (`Δ(x) ≠ 0`) iff `x ∉ k` and `ht ψ(x) = 0`. -/
theorem data_Δ_ne_zero_iff (x : H.K₀ p) :
    (H.data p).Δ x ≠ 0 ↔ (x : K) ∉ H.k ∧ hgtV p (H.B p) (H.ψK x) = 0 := by
  rw [data_Δ]
  by_cases hx : (x : K) ∈ H.k
  · simp [hx, H.ψK_eq_zero_iff.2 hx, dlogA_zero]
  · rw [dlogA_ne_zero_iff p (H.isTranscendenceBasis_B p) x.2 (H.ψK_ne_zero hx)]
    simp [hx]

/-- **Blueprint Lemma 6.5(b)**: for primitive `x`, the scalar `μ(x) ∈ F` with
`Δ(1 - x) = μ(x) Δ(x)` lies in the point `Q_x`. -/
theorem μ_mem_pointV {x : H.K₀ p} (hx : (H.data p).Δ x ≠ 0) :
    ((H.data p).μ x : L) ∈ pointV l (H.ψK x) := by
  have hB := H.isTranscendenceBasis_B p
  obtain ⟨hxk, -⟩ := (H.data_Δ_ne_zero_iff p x).1 hx
  set y : K := (x : K)
  have hW : H.ψK y ∈ W l p (H.B p) := (H.mem_K₀_iff p).1 x.2
  have hW1 : H.ψK (1 - y) ∈ W l p (H.B p) := H.ψK_one_sub_mem_W p hxk hW
  -- representatives `(N, a)` of `ψ(x)` and `(M, b)` of `ψ(1 - x)`, in `F`
  set a := vRep p (H.ψK y)
  set N := vRepNat p (H.ψK y)
  set b := vRep p (H.ψK (1 - y))
  set M := vRepNat p (H.ψK (1 - y))
  have hva : IsVRep p (H.ψK y) N a := isVRep_vRep p _
  have hvb : IsVRep p (H.ψK (1 - y)) M b := isVRep_vRep p _
  have ha : (a : L) ∈ H.F p := vRep_mem_model p hW
  have hb : (b : L) ∈ H.F p := vRep_mem_model p hW1
  have hsp : SamePoint l (b : L) (a : L) := (H.samePointV_one_sub hxk).samePoint_vRep p
  -- `b ≈ a` by Proposition 6.1, so `d b = c • d a` with `c` separable over `l(a)`
  have hba : SepEquiv l (b : L) (a : L) :=
    (levDiff_eq_zero_iff p hsp).1 (H.levDiffV_one_sub p hxk)
  obtain ⟨c, hc, hca, hdb⟩ := exists_modelD_eq_smul_of_isSeparable hba.1 ha
  have hN := natCast_model_ne_zero p (B := H.B p) hva
  have hM := natCast_model_ne_zero p (B := H.B p) hvb
  have ha0 : (⟨a, ha⟩ : H.F p) ≠ 0 := fun h0 ↦ Units.ne_zero _ (congrArg Subtype.val h0)
  have hb0 : (⟨b, hb⟩ : H.F p) ≠ 0 := fun h0 ↦ Units.ne_zero _ (congrArg Subtype.val h0)
  -- hence `Δ(1 - x) = (N a c / (M b)) • Δ(x)`
  have hΔ : (H.data p).Δ (1 - x) =
      ((N : H.F p) * ⟨a, ha⟩ * ⟨c, hc⟩ * ((M : H.F p) * ⟨b, hb⟩)⁻¹) • (H.data p).Δ x := by
    rw [data_Δ, data_Δ]
    change dlogA p (H.B p) (H.ψK (1 - y)) = _ • dlogA p (H.B p) (H.ψK y)
    rw [dlogA_eq p hva ha, dlogA_eq p hvb hb, modelDLog_of_mem ha, modelDLog_of_mem hb, hdb]
    simp only [smul_smul]
    congr 1
    field_simp
  -- `N, M ∈ l`, `a, b ∈ Q_a` and `c ∈ L_{(a)} ⊆ Q_a`
  rw [(H.data p).μ_eq_of_Δ_one_sub hx hΔ, hva.pointV_eq p]
  push_cast
  exact mul_mem (mul_mem (mul_mem (IntermediateField.natCast_mem _ N) (self_mem_point _))
    (model_le_point _ hca)) (inv_mem (mul_mem (IntermediateField.natCast_mem _ M) hsp.mem_point))

/-- **Blueprint Proposition 6.9** (`prop:tau`): the field embedding `τ : K₀ → F ⊆ L`, with
`τ(x) = t(x) = μ(x)/(μ(x) - 1)` for primitive `x` (`τ_eq_μ_div`). -/
noncomputable def τ : H.K₀ p →+* L :=
  (algebraMap (H.F p) L).comp (H.data p).τ

theorem τ_apply (x : H.K₀ p) : H.τ p x = ((H.data p).τ x : L) :=
  rfl

theorem τ_mem_F (x : H.K₀ p) : H.τ p x ∈ H.F p :=
  ((H.data p).τ x).2

theorem τ_eq_μ_div {x : H.K₀ p} (hx : (H.data p).Δ x ≠ 0) :
    H.τ p x = ((H.data p).μ x : L) / ((H.data p).μ x - 1 : L) := by
  rw [τ_apply, (H.data p).τ_eq_μ_div hx]
  push_cast
  rfl

include H p in
/-- **Blueprint Proposition 6.9**: `K` and `L` have the same characteristic (`K₀` embeds into
`L`). -/
theorem ringChar_eq : ringChar K = ringChar L := by
  have : CharP (H.K₀ p) p := (H.τ p).charP (H.τ p).injective p
  have : CharP K p := charP_of_injective_ringHom (H.K₀ p).subtype_injective p
  rw [ringChar.eq K p, ringChar.eq L p]

include H in
/-- `K` has characteristic `p` (Proposition 6.9). -/
theorem charP_K : CharP K p := by
  rw [← ringChar.eq_iff, H.ringChar_eq p, ringChar.eq L p]

end CharPHyp

end MilnorAlgDep
