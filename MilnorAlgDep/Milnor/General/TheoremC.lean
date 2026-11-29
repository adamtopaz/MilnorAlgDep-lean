module

public import MilnorAlgDep.Milnor.General.Saturation
public import MilnorAlgDep.Milnor.General.Tame
public import MilnorAlgDep.Milnor.TheoremC

/-!
# Theorem C modulo an arbitrary subgroup of constants

Blueprint Theorem 11.12 generalizes Theorem C (Section 1.2, proved in Section 7.3).
See `notes/general-constants.md`, Theorem G1.

Blueprint Theorem C takes `H = ⊥`, `H' = ⊥` (the absolute rings `𝒦_*(K)`, `𝒦_*(L)`) and
`k`, `l` the relative algebraic closures of the prime fields in `K`, `L`. Blueprint Theorem B
takes `H = kˣ`, `H' = lˣ`. In the general form:

* `L` is a perfect field, `l ⊆ L` a relatively algebraically closed subfield and `H' ≤ lˣ` any
  subgroup;
* `K` is a field, `k ⊆ K` a relatively algebraically closed subfield with `K ≠ k`, and `H ≤ kˣ`
  any subgroup;
* `φ : MilnorKQ H → MilnorKQ H'` is a graded homomorphism with `φ₁` injective, such that
  `ψ : Kˣ → V_{L|l}`, `x ↦ proj (φ₁ [x])`, satisfies (A3), and (A4) holds.

Then there are a field embedding `τ : K → L` and `r ∈ ℚ^×` with `φ₁ [x] = r • [τ x]` in `VOf H'`
for all `x`, and `φ = r^deg ∘ τ_*` after the isomorphism `MilnorKQ H' ≅ MilnorKQ (sat H')`
(`theoremC_general`); if `H'` is saturated, `φ = r^deg ∘ τ_*` (`theoremC_general_of_saturated`).
Blueprint Theorem C is recovered in `theoremC_of_general`.

## The hypothesis on `H`

Some hypothesis on `H` is needed: the conclusion forces `H ⊆ τ⁻¹(l)`, a relatively algebraically
closed proper subfield of `K`. Without it the statement is false: for `K = κ((π))` with
`κ = ℚ(a, b)`, `H = ⟨π⟩ · (1 + π κ[[π]])`, `L = κ`, `l = ℚ`, `H' = ⊥`, the specialization map
`x = π^n u ↦ ū` induces a graded `φ : MilnorKQ H → 𝒦_*(κ)` with `φ₁` bijective which satisfies
(A3) (with `a, b`) and (A4), but there is no field embedding `K → κ`.

## Proof

As for Theorem C, with `l₀` replaced by `l` and `⊥` by `H'`.

1. (`eq:dep`) `ψ(x)`, `ψ(1 - x)` are algebraically dependent (`GeneralC.not_vAlgIndep_psi`).
2. (Lemma 7.3) if `ψ(z) = 0` and `z + y = 1`, then `ψ(y) = 0`, so `k' = {0} ∪ ker ψ` is a subfield
   (`GeneralC.psi_eq_zero_of_add_eq_one`):
   * if `[z] ≠ 0` in `VOf H`, then `φ₁[z] = (1/N)[c]` with `c ∈ l`, `[c] ≠ 0` in `VOf H'`, and the
     tame symbol of a valuation trivial on `l` shows `ψ(y) = 0`
     (`GeneralC.psi_eq_zero_of_add_eq_one_of_cls_ne_zero`, generalizing case (i) of the blueprint);
   * if `[z] = 0` in `VOf H` (so `z ∈ k`), put `c = 1 - z`, assume `a = ψ(c) ≠ 0` and choose
     `x ∉ k` with `ψ(x)` not in the point `Q_a`. The three Steinberg pairs `(x, 1 - x)`,
     `(cx, 1 - cx)` and `(u, 1 - u)` with `u = c(1 - x)/(-z)`, `1 - u = (1 - cx)/z` give
     dependences between `b = ψ(x)`, `b' = ψ(1 - x)`, `a + b`, `a + b'` and `e = ψ(1 - cx)`; the
     exchange property of points (`GeneralC.false_of_not_vAlgIndep`) then forces `a ∈ Q_b`,
     a contradiction (`GeneralC.psi_eq_zero_of_add_eq_one_of_cls_eq_zero`). This replaces cases
     (ii) and (iii) of the blueprint (the logarithmic derivative in characteristic `0`): it is
     the same computation, but uses only the exchange property, so it works in every
     characteristic and does not use (A4).
3. Theorem A (`theoremA_perfect`) gives `τ`, `r` with `ψ(x) = r [τ x]` in `V_{L|l}`.
4. The lift to `VOf H'` (`GeneralC.degOne_cls_eq_of_proj`): `χ(x) = φ₁[x] - r[τ x]` lies in the
   kernel of `VOf H' → V_{L|l}`; applying `φ` to `{x, 1 - x} = 0` and the tame symbol of a
   valuation trivial on `l` and positive on `τ x` gives `χ(1 - x) = 0` for `τ x ∉ l`, hence
   `χ = 0`. Unlike the blueprint's version, this is also needed in characteristic `p`, since
   `l` need not be algebraic over the prime field.
-/

@[expose] public section

namespace MilnorAlgDep

open VOf MilnorKQ Tame

namespace GeneralC

/-! ### The exchange property of points -/

section Points

variable {l L : Type*} [Field l] [Field L] [Algebra l L] [IsRelAlgClosed l L]

/-- If `v ≠ 0` and `v, w` are algebraically dependent, then `w` lies in the subgroup `G_{Q_v}` of
the point of `v`. -/
theorem mem_pointGroup_of_not_vAlgIndep {v w : V l L} (hv : v ≠ 0)
    (h : ¬ VAlgIndep l ![v, w]) : w ∈ pointGroup (pointV l v) := by
  by_cases hw : w = 0
  · rw [hw]
    exact zero_mem _
  · rw [vAlgIndep_pair_iff hv hw, not_not] at h
    exact (mem_pointGroup_pointV_iff hv).2 (Or.inr h.symm)

/-- If `w ≠ 0` and `v, w` are algebraically dependent, then `v ∈ G_{Q_w}`. -/
theorem mem_pointGroup_of_not_vAlgIndep' {v w : V l L} (hw : w ≠ 0)
    (h : ¬ VAlgIndep l ![v, w]) : v ∈ pointGroup (pointV l w) :=
  mem_pointGroup_of_not_vAlgIndep hw fun h' ↦ h h'.pair_swap

theorem pointV_eq_of_mem_pointGroup {v w : V l L} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : w ∈ pointGroup (pointV l v)) : pointV l w = pointV l v :=
  ((mem_pointGroup_pointV_iff hv).1 h).resolve_left hw

/-- The key step of generalized Lemma 7.3 (used in Blueprint Theorem 11.12). Assume `l` is
relatively algebraically closed in `L`. Let `a ≠ 0`, `b ∉ G_{Q_a}`, `e ≠ 0` and `b' ≠ b` with
`b, b'` dependent and `a + b`, `a + b'` both dependent with `e`. Then `b - b'` lies in `G_{Q_e}`
and in `G_{Q_b}`, so `Q_e = Q_b`; hence `a ∈ G_{Q_b}` and `Q_a = Q_b`, contradicting
`b ∉ G_{Q_a}`. -/
theorem false_of_not_vAlgIndep {a b b' e : V l L} (ha : a ≠ 0)
    (hb : b ∉ pointGroup (pointV l a)) (he : e ≠ 0) (hbb' : b ≠ b')
    (h1 : ¬ VAlgIndep l ![b, b']) (h2 : ¬ VAlgIndep l ![a + b, e])
    (h3 : ¬ VAlgIndep l ![a + b', e]) : False := by
  have hb0 : b ≠ 0 := fun h ↦ hb (h ▸ zero_mem _)
  have hb' : b' ∈ pointGroup (pointV l b) := mem_pointGroup_of_not_vAlgIndep hb0 h1
  have h2' := mem_pointGroup_of_not_vAlgIndep' he h2
  have h3' := mem_pointGroup_of_not_vAlgIndep' he h3
  have hd : b - b' ≠ 0 := sub_ne_zero.2 hbb'
  have hde : b - b' ∈ pointGroup (pointV l e) := by
    have := sub_mem h2' h3'
    rwa [add_sub_add_left_eq_sub] at this
  have hdb : b - b' ∈ pointGroup (pointV l b) := sub_mem (mem_pointGroup_pointV b) hb'
  have heb : pointV l e = pointV l b := by
    rw [← pointV_eq_of_mem_pointGroup he hd hde, pointV_eq_of_mem_pointGroup hb0 hd hdb]
  rw [heb] at h2'
  have hab : a ∈ pointGroup (pointV l b) := by
    have := sub_mem h2' (mem_pointGroup_pointV b)
    rwa [add_sub_cancel_right] at this
  have hpt := pointV_eq_of_mem_pointGroup hb0 ha hab
  exact hb (by rw [hpt]; exact mem_pointGroup_pointV b)

end Points

/-! ### The homomorphism `ψ` and the subfield `k'` -/

variable {K L : Type*} [Field K] [Field L] {H : Subgroup Kˣ} {l : Subfield L} {H' : Subgroup Lˣ}

section psi

variable (hH' : H' ≤ constUnits l L) (φ : MilnorKQ H →ₐ[ℚ] MilnorKQ H')

/-- The homomorphism `ψ : Kˣ → V_{L|l}`, the composition of `φ₁ ∘ [·]` with the projection
`VOf H' → V_{L|l}` (generalizing `TheoremC.psi`). -/
noncomputable def psi : Additive Kˣ →+ V l L :=
  (VOf.proj hH' ∘ₗ degOne φ).toAddMonoidHom.comp (cls H)

theorem psi_apply (x : Kˣ) :
    psi hH' φ (.ofMul x) = VOf.proj hH' (degOne φ (cls H (.ofMul x))) :=
  rfl

theorem psi_eq_zero_of_cls_eq_zero {x : Kˣ} (hx : cls H (.ofMul x) = 0) :
    psi hH' φ (.ofMul x) = 0 := by
  rw [psi_apply, hx, map_zero, map_zero]

end psi

variable {hH' : H' ≤ constUnits l L} {φ : MilnorKQ H →ₐ[ℚ] MilnorKQ H'} (hφ : IsGraded φ)
include hφ

/-- Blueprint 7.3 (`eq:dep`), generalized: for `x + y = 1`, `ψ(x)` and `ψ(y)` are algebraically
dependent (or one of them is `0`). -/
theorem not_vAlgIndep_psi {x y : Kˣ} (hxy : (x : K) + y = 1) :
    ¬ VAlgIndep l ![psi hH' φ (.ofMul x), psi hH' φ (.ofMul y)] := by
  apply not_vAlgIndep_of_ι_mul_ι_eq_zero
  rw [psi_apply, psi_apply, ← MilnorKQ.proj_ι, ← MilnorKQ.proj_ι, ← map_mul, ← hφ.apply_ι,
    ← hφ.apply_ι, ← map_mul, ι_mul_ι_eq_zero _ hxy, map_zero, map_zero]

variable (hl : ∀ x : L, IsAlgebraic l x → x ∈ l) (hφ₁ : Function.Injective (degOne φ))
include hl hφ₁

/-- Generalized Blueprint Lemma 7.3, case (i): if `ψ(z) = 0`, `z + y = 1` and `[z] ≠ 0` in
`VOf H`, then `ψ(y) = 0`. Indeed `χ = φ₁[z]` is a non-zero element of the kernel of
`VOf H' → V_{L|l}` and `ι χ * ι φ₁[y] = 0`; if `φ₁[y] = (1/N)[b]` with `b ∉ l`, the tame symbol
of a valuation trivial on `l` and positive on `b` gives `-v(φ₁[y]) ⊗ 𝔲(χ) = 0` with both factors
non-zero. -/
theorem psi_eq_zero_of_add_eq_one_of_cls_ne_zero {z y : Kˣ} (hzy : (z : K) + y = 1)
    (hz : psi hH' φ (.ofMul z) = 0) (hz' : cls H (.ofMul z) ≠ 0) :
    psi hH' φ (.ofMul y) = 0 := by
  by_contra hy
  set χ := degOne φ (cls H (.ofMul z)) with hχdef
  set β := degOne φ (cls H (.ofMul y)) with hβdef
  have hχ0 : χ ≠ 0 := by
    rw [hχdef, Ne, ← map_zero (degOne φ), hφ₁.eq_iff]
    exact hz'
  have hχC : VOf.proj hH' χ = 0 := hz
  have hprod : ι H' χ * ι H' β = 0 := by
    rw [← hφ.apply_ι, ← hφ.apply_ι, ← map_mul, ι_mul_ι_eq_zero _ hzy, map_zero]
  obtain ⟨N, b, hN, hb⟩ := exists_nsmul_eq_cls β
  have hbl : (b : L) ∉ l := by
    intro hbl
    apply hy
    apply nsmul_left_cancel hN.ne'
    rw [smul_zero, psi_apply, ← hβdef, ← map_nsmul, hb, proj_cls]
    exact cls_eq_zero_of_mem (mem_constUnits_subfield.2 hbl)
  have hbt : Transcendental l (b : L) := fun h ↦ hbl (hl _ h)
  obtain ⟨A, hA, -, hv⟩ := exists_valuationSubring_of_transcendental hbt
  have hH'A : H' ≤ A.unitGroup := hH'.trans (constUnits_le_unitGroup A hA)
  have hT := congrArg (tameSymbolSub A hH'A) hprod
  rw [tameSymbolSub_ι_mul_ι, map_zero, valSub_eq_zero_of_proj_eq_zero A hH'A hA hH' hχC,
    TensorProduct.zero_tmul, zero_sub, neg_eq_zero] at hT
  rcases tmul_eq_zero_iff.1 hT with h | h
  · apply valSub_cls_ne_zero_of_valuation_lt_one A hH'A hv
    rw [← hb, map_nsmul, h, smul_zero]
  · exact hχ0 (eq_zero_of_unitPartSub_eq_zero A hH'A hA hH' hχC h)

variable {k : Subfield K} (hk : ∀ x : K, IsAlgebraic k x → x ∈ k) (hHk : H ≤ constUnits k K)
  (hkK : ∃ x : K, x ∉ k)
  (A3 : ∃ x : Fin 2 → Kˣ, VAlgIndep l fun i ↦ psi hH' φ (.ofMul (x i)))
include hk hHk hkK A3

/-- Generalized Blueprint Lemma 7.3, the case `[z] = 0` in `VOf H`. Under the hypotheses of
Blueprint Theorem 11.12 apart from perfection of `L` and (A4), if `z + c = 1` and `z` has a
positive power in `H`, then `ψ(c) = 0`. See the module docstring for the argument. -/
theorem psi_eq_zero_of_add_eq_one_of_cls_eq_zero {z c : Kˣ} (hzc : (z : K) + c = 1)
    (hz : cls H (.ofMul z) = 0) : psi hH' φ (.ofMul c) = 0 := by
  have : IsRelAlgClosed l L := IsRelAlgClosed.of_subfield hl
  set ψ := psi hH' φ with hψdef
  -- the saturation of `H` lies in `k`
  have hsat (w : Kˣ) (hw : cls H (.ofMul w) = 0) : (w : K) ∈ k := by
    obtain ⟨n, hn, hwn⟩ := (VOf.cls_eq_zero_iff w).1 hw
    exact hk _ (V.isAlgebraic_of_pow_mem hn (hHk hwn))
  have hzk : (z : K) ∈ k := hsat z hz
  have hc' : (c : K) = 1 - z := eq_sub_of_add_eq' hzc
  have hck : (c : K) ∈ k := by
    rw [hc']
    exact k.sub_mem k.one_mem hzk
  by_contra ha
  set a := ψ (.ofMul c) with hadef
  have hψz : ψ (.ofMul z) = 0 := psi_eq_zero_of_cls_eq_zero hH' φ hz
  have hψm1 : ψ (.ofMul (-1)) = 0 := map_eq_zero_of_pow_eq_one ψ two_pos (by simp)
  -- an element `x ∉ k` with `ψ(x) ∉ G_{Q_a}`
  obtain ⟨x, hxG, hxk⟩ : ∃ x : Kˣ, ψ (.ofMul x) ∉ pointGroup (pointV l a) ∧ (x : K) ∉ k := by
    obtain ⟨x, hx⟩ := A3
    have hex : ∃ x₁ : Kˣ, ψ (.ofMul x₁) ∉ pointGroup (pointV l a) := by
      by_contra! h
      have h0 := pointV_eq_of_mem_pointGroup ha (hx.ne_zero 0) (h (x 0))
      have h1 := pointV_eq_of_mem_pointGroup ha (hx.ne_zero 1) (h (x 1))
      have hpair : VAlgIndep l ![ψ (.ofMul (x 0)), ψ (.ofMul (x 1))] := by
        convert hx using 1
        ext i
        fin_cases i <;> rfl
      exact (vAlgIndep_pair_iff (hx.ne_zero 0) (hx.ne_zero 1)).1 hpair (h0.trans h1.symm)
    obtain ⟨x₁, hx₁⟩ := hex
    by_cases hx₁k : (x₁ : K) ∈ k
    · obtain ⟨u, hu⟩ := hkK
      have hu0 : u ≠ 0 := fun h ↦ hu (h ▸ k.zero_mem)
      by_cases hu₀ : ψ (.ofMul (Units.mk0 u hu0)) ∈ pointGroup (pointV l a)
      · refine ⟨Units.mk0 u hu0 * x₁, fun h ↦ hx₁ ?_, fun h ↦ hu ?_⟩
        · have := sub_mem h hu₀
          rwa [ofMul_mul, map_add, add_sub_cancel_left] at this
        · have hux : u = ((Units.mk0 u hu0 * x₁ : Kˣ) : K) * (x₁ : K)⁻¹ := by
            rw [Units.val_mul, Units.val_mk0, mul_assoc, mul_inv_cancel₀ x₁.ne_zero, mul_one]
          rw [hux]
          exact k.mul_mem h (k.inv_mem hx₁k)
      · exact ⟨Units.mk0 u hu0, hu₀, hu⟩
    · exact ⟨x₁, hx₁, hx₁k⟩
  -- the units `1 - x`, `1 - c x`, `u = c (1 - x) / (-z)` and `v = (1 - c x) / z`
  have hx1 : (1 : K) - x ≠ 0 := fun h ↦ hxk (by rw [← sub_eq_zero.1 h]; exact k.one_mem)
  have hcx1 : (1 : K) - c * x ≠ 0 := by
    intro h
    apply hxk
    have hx' : (x : K) = (c : K)⁻¹ * (c * x) := by
      rw [← mul_assoc, inv_mul_cancel₀ c.ne_zero, one_mul]
    rw [hx', ← sub_eq_zero.1 h, mul_one]
    exact k.inv_mem hck
  set x' := Units.mk0 _ hx1 with hx'def
  set w := Units.mk0 _ hcx1 with hwdef
  have hxx' : (x : K) + x' = 1 := by simp [x']
  have hcxw : ((c * x : Kˣ) : K) + w = 1 := by simp [w]
  have huv : ((c * x' * (-z)⁻¹ : Kˣ) : K) + ((w * z⁻¹ : Kˣ) : K) = 1 := by
    simp only [x', w, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_neg, Units.val_mk0]
    have hz0 : (z : K) ≠ 0 := z.ne_zero
    rw [hc']
    field_simp
    ring
  have hψnz : ψ (.ofMul (-z)) = 0 := by
    rw [show -z = -1 * z from by simp, ofMul_mul, map_add, hψm1, hψz, add_zero]
  have hψu : ψ (.ofMul (c * x' * (-z)⁻¹)) = a + ψ (.ofMul x') := by
    rw [ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg, hψnz, neg_zero, add_zero]
  have hψv : ψ (.ofMul (w * z⁻¹)) = ψ (.ofMul w) := by
    rw [ofMul_mul, ofMul_inv, map_add, map_neg, hψz, neg_zero, add_zero]
  have hψcx : ψ (.ofMul (c * x)) = a + ψ (.ofMul x) := by rw [ofMul_mul, map_add]
  have h1 := not_vAlgIndep_psi (hH' := hH') hφ hxx'
  have h2 := not_vAlgIndep_psi (hH' := hH') hφ hcxw
  rw [hψcx] at h2
  have h3 := not_vAlgIndep_psi (hH' := hH') hφ huv
  rw [hψu, hψv] at h3
  -- `e = ψ(1 - c x) ≠ 0`
  have he : ψ (.ofMul w) ≠ 0 := by
    intro he
    by_cases hw : cls H (.ofMul w) = 0
    · apply hxk
      have hwk := hsat w hw
      have hx' : (x : K) = (c : K)⁻¹ * (1 - w) := by
        rw [hwdef, Units.val_mk0, sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ c.ne_zero,
          one_mul]
      rw [hx']
      exact k.mul_mem (k.inv_mem hck) (k.sub_mem k.one_mem hwk)
    · have hcx0 := psi_eq_zero_of_add_eq_one_of_cls_ne_zero hφ hl hφ₁
        (by rw [add_comm]; exact hcxw) he hw
      rw [hψcx] at hcx0
      exact hxG (by
        rw [eq_neg_of_add_eq_zero_right hcx0]
        exact neg_mem (mem_pointGroup_pointV a))
  -- `b = ψ(x) ≠ b' = ψ(1 - x)`
  have hbb' : ψ (.ofMul x) ≠ ψ (.ofMul x') := by
    intro hbb
    have ht0 : (1 : K) - (x : K)⁻¹ ≠ 0 := by
      intro h0
      apply hxk
      have hx1' : (x : K) = 1 := by
        rw [← inv_inj, inv_one]
        exact (sub_eq_zero.1 h0).symm
      rw [hx1']
      exact k.one_mem
    set t := Units.mk0 _ ht0 with htdef
    have htx : (t : K) + ((x⁻¹ : Kˣ) : K) = 1 := by simp [t]
    have htdecomp : t = -1 * x' * x⁻¹ := by
      ext
      simp only [t, x', Units.val_mk0, Units.val_mul, Units.val_neg, Units.val_one,
        Units.val_inv_eq_inv_val]
      field_simp
      ring
    have hψt : ψ (.ofMul t) = 0 := by
      rw [htdecomp, ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg, hψm1, ← hbb,
        zero_add, add_neg_cancel]
    by_cases ht : cls H (.ofMul t) = 0
    · apply hxk
      have htk := hsat t ht
      have hx' : (x : K) = (1 - (t : K))⁻¹ := by
        rw [htdef, Units.val_mk0, sub_sub_cancel, inv_inv]
      rw [hx']
      exact k.inv_mem (k.sub_mem k.one_mem htk)
    · have hxinv := psi_eq_zero_of_add_eq_one_of_cls_ne_zero hφ hl hφ₁ htx hψt ht
      rw [ofMul_inv, map_neg, neg_eq_zero] at hxinv
      exact hxG (by rw [hxinv]; exact zero_mem _)
  exact false_of_not_vAlgIndep ha hxG he hbb' h1 h2 h3

/-- **Generalized Blueprint Lemma 7.3**. Under the hypotheses of Blueprint Theorem 11.12
apart from perfection of `L` and (A4), if `ψ(z) = 0` and `z + y = 1`, then `ψ(y) = 0`. So
`k' = {0} ∪ ker ψ` is a subfield of `K` (`subfieldOfKer`). -/
theorem psi_eq_zero_of_add_eq_one {z y : Kˣ} (hzy : (z : K) + y = 1)
    (hz : psi hH' φ (.ofMul z) = 0) : psi hH' φ (.ofMul y) = 0 := by
  by_cases hz' : cls H (.ofMul z) = 0
  · exact psi_eq_zero_of_add_eq_one_of_cls_eq_zero hφ hl hφ₁ hk hHk hkK A3 hzy hz'
  · exact psi_eq_zero_of_add_eq_one_of_cls_ne_zero hφ hl hφ₁ hzy hz hz'

end GeneralC

/-! ### The lift from `V_{L|l}` to `VOf H'` -/

namespace GeneralC

variable {K L : Type*} [Field K] [Field L] {H : Subgroup Kˣ} {l : Subfield L} {H' : Subgroup Lˣ}
  (hH' : H' ≤ constUnits l L) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
include hH' hl

/-- Blueprint 7.3, last step, generalized: let `s + t = 1` in `L` with `s ∉ l`, `r ≠ 0`, and
`χ₁, χ₂` in the kernel of `VOf H' → V_{L|l}`. If `{r[s] + χ₁, r[t] + χ₂} = 0` in `MilnorKQ H'`,
then `χ₂ = 0`. (The tame symbol of a valuation trivial on `l` and positive on `s`.) -/
theorem eq_zero_of_tameSymbol {s t : Lˣ} (hst : (s : L) + t = 1) (hs : (s : L) ∉ l) {r : ℚ}
    (hr : r ≠ 0) {χ₁ χ₂ : VOf H'} (h₁ : VOf.proj hH' χ₁ = 0) (h₂ : VOf.proj hH' χ₂ = 0)
    (h : ι H' (r • cls H' (.ofMul s) + χ₁) * ι H' (r • cls H' (.ofMul t) + χ₂) = 0) :
    χ₂ = 0 := by
  have hs' : Transcendental l (s : L) := fun halg ↦ hs (hl _ halg)
  obtain ⟨A, hA, -, hv⟩ := exists_valuationSubring_of_transcendental hs'
  have hH'A : H' ≤ A.unitGroup := hH'.trans (constUnits_le_unitGroup A hA)
  obtain ⟨hvt, hut⟩ := valSub_unitPartSub_cls_one_sub A hH'A hv (eq_sub_of_add_eq' hst)
  have hvs := valSub_cls_ne_zero_of_valuation_lt_one A hH'A hv
  have hT := congrArg (tameSymbolSub A hH'A) h
  rw [tameSymbolSub_ι_mul_ι, map_zero] at hT
  simp only [map_add, map_smul, valSub_eq_zero_of_proj_eq_zero A hH'A hA hH' h₁,
    valSub_eq_zero_of_proj_eq_zero A hH'A hA hH' h₂, hvt, hut, smul_zero, add_zero, zero_add,
    TensorProduct.zero_tmul, sub_zero] at hT
  have hu : unitPartSub A hH'A χ₂ = 0 :=
    (tmul_eq_zero_iff.1 hT).resolve_left (smul_ne_zero hr hvs)
  exact eq_zero_of_unitPartSub_eq_zero A hH'A hA hH' h₂ hu

variable {φ : MilnorKQ H →ₐ[ℚ] MilnorKQ H'} (hφ : IsGraded φ)
include hφ

/-- Blueprint 7.3, last step, generalized: if `φ₁[x] = r[τ x]` holds in `V_{L|l}` for all `x`
and some `τ x` is not in `l`, it holds in `VOf H'`. -/
theorem degOne_cls_eq_of_proj (τ : K →+* L) {r : ℚ} (hr : r ≠ 0)
    (hψ : ∀ x : Kˣ, VOf.proj hH' (degOne φ (cls H (.ofMul x))) =
      r • cls (constUnits l L) (.ofMul (Units.map (τ : K →* L) x)))
    (hK : ∃ x : K, τ x ∉ l) (x : Kˣ) :
    degOne φ (cls H (.ofMul x)) = r • cls H' (.ofMul (Units.map (τ : K →* L) x)) := by
  -- `χ(x) = φ₁[x] - r[τ x]` lies in the kernel of `VOf H' → V_{L|l}`
  let χ : Additive Kˣ →+ VOf H' := (degOne φ).toAddMonoidHom.comp (cls H) -
    r • (cls H').comp (Units.map (τ : K →* L)).toAdditive
  have hχ (x : Kˣ) : χ (.ofMul x) =
      degOne φ (cls H (.ofMul x)) - r • cls H' (.ofMul (Units.map (τ : K →* L) x)) :=
    rfl
  have hχC (x : Kˣ) : VOf.proj hH' (χ (.ofMul x)) = 0 := by
    rw [hχ, map_sub, map_smul, proj_cls, hψ, sub_self]
  suffices hall : ∀ x : Kˣ, χ (.ofMul x) = 0 by
    rw [← sub_eq_zero, ← hχ]
    exact hall x
  -- Step 1: `χ(y) = 0` if `x + y = 1` with `τ x ∉ l`
  have step1 (x y : Kˣ) (hxy : (x : K) + y = 1) (hx : τ x ∉ l) : χ (.ofMul y) = 0 := by
    have hst : ((Units.map (τ : K →* L) x : Lˣ) : L) + (Units.map (τ : K →* L) y : Lˣ) = 1 := by
      simp only [Units.coe_map, MonoidHom.coe_ofClass, ← map_add, hxy, map_one]
    refine eq_zero_of_tameSymbol hH' hl hst hx hr (hχC x) (hχC y) ?_
    rw [← sub_eq_iff_eq_add'.1 (hχ x).symm, ← sub_eq_iff_eq_add'.1 (hχ y).symm,
      ← hφ.apply_ι, ← hφ.apply_ι, ← map_mul, ι_mul_ι_eq_zero _ hxy, map_zero]
  -- Step 2: `χ(y) = 0` if `τ y ∉ l`
  have step2 (y : Kˣ) (hy : τ y ∉ l) : χ (.ofMul y) = 0 := by
    have hx0 : (1 : K) - y ≠ 0 := fun h ↦ hy (by rw [← sub_eq_zero.1 h, map_one]; exact l.one_mem)
    refine step1 (Units.mk0 _ hx0) y (by simp) fun h ↦ hy ?_
    have hτy : τ y = 1 - τ (1 - y) := by rw [map_sub, map_one, sub_sub_cancel]
    rw [hτy]
    exact l.sub_mem l.one_mem h
  -- Step 3: all `y`
  intro y
  by_cases hy : τ y ∈ l
  · obtain ⟨z₀, hz₀⟩ := hK
    have hz₀0 : z₀ ≠ 0 := fun h ↦ hz₀ (by rw [h, map_zero]; exact l.zero_mem)
    have hyu : τ ((y * Units.mk0 z₀ hz₀0 : Kˣ) : K) ∉ l := fun h ↦ hz₀ (by
      have hτz : τ z₀ = τ ((y * Units.mk0 z₀ hz₀0 : Kˣ) : K) * (τ y)⁻¹ := by
        rw [Units.val_mul, Units.val_mk0, map_mul, mul_comm,
          inv_mul_cancel_left₀ ((map_ne_zero τ).2 y.ne_zero)]
      rw [hτz]
      exact l.mul_mem h (l.inv_mem hy))
    have := step2 _ hyu
    rw [ofMul_mul, map_add, step2 (Units.mk0 z₀ hz₀0) hz₀, add_zero] at this
    exact this
  · exact step2 y hy

end GeneralC

open GeneralC

variable {K L : Type*} [Field K] [Field L]

/-- **Theorem C modulo an arbitrary subgroup of constants** (generalization of Blueprint Theorem C,
and of Blueprint Theorem B for homomorphisms; Blueprint Theorem 11.12).

Let `L` be a perfect field, `l ⊆ L` a relatively algebraically closed subfield and `H' ≤ lˣ` any
subgroup; let `K` be a field, `k ⊆ K` a relatively algebraically closed subfield with `K ≠ k`, and
`H ≤ kˣ` any subgroup. Let `φ : MilnorKQ H → MilnorKQ H'` be a homomorphism of graded
`ℚ`-algebras with `φ₁` injective, such that (A3) two elements of `Kˣ` have images in `V_{L|l}`
(through `VOf H' → V_{L|l}`) which are algebraically independent over `l`, and (A4) if
`char L > 0` then `char K > 0`. Then there are a field embedding `τ : K → L` and `r ∈ ℚ`, `r ≠ 0`,
with `φ₁ [x] = r • [τ x]` in `VOf H'` for all `x ∈ Kˣ`; consequently `τ` maps `H` into the
saturation `sat H'` (the elements with a power in `H'`), and `φ = r^deg ∘ τ_*` after the
isomorphism `MilnorKQ H' ≅ MilnorKQ (sat H')` (`MilnorKQ.satEquiv`, whose underlying homomorphism
is `MilnorKQ.proj (Subgroup.le_sat H')`).

The hypothesis `H ≤ kˣ` (with `k` relatively algebraically closed and `K ≠ k`) cannot be dropped:
see the module docstring for a counterexample. -/
theorem theoremC_general [PerfectField L] (k : Subfield K)
    (hk : ∀ x : K, IsAlgebraic k x → x ∈ k) (hkK : ∃ x : K, x ∉ k)
    (H : Subgroup Kˣ) (hH : H ≤ constUnits k K)
    (l : Subfield L) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (H' : Subgroup Lˣ) (hH' : H' ≤ constUnits l L)
    (φ : MilnorKQ H →ₐ[ℚ] MilnorKQ H') (hφ : IsGraded φ)
    (hφ₁ : Function.Injective (degOne φ))
    (A3 : ∃ x : Fin 2 → Kˣ, VAlgIndep l fun i ↦ VOf.proj hH' (degOne φ 〚x i〛))
    (A4 : ringChar L ≠ 0 → ringChar K ≠ 0) :
    ∃ (τ : K →+* L) (r : ℚ), r ≠ 0 ∧
      (∀ x : Kˣ, degOne φ 〚x〛 = r • 〚Units.map (τ : K →* L) x〛) ∧
      ∃ hτ : H ≤ (Subgroup.sat H').comap (Units.map (τ : K →* L)),
        (MilnorKQ.proj (Subgroup.le_sat H')).comp φ =
          (degScale (Subgroup.sat H') r).comp (map τ hτ) := by
  -- `ψ : Kˣ → V_{L|l}`, `k' = {0} ∪ ker ψ` (a subfield by the generalized Lemma 7.3)
  let ψ := psi hH' φ
  have hkey (z y : Kˣ) (hzy : (z : K) + y = 1) (hz : ψ (.ofMul z) = 0) : ψ (.ofMul y) = 0 :=
    psi_eq_zero_of_add_eq_one hφ hl hφ₁ hk hH hkK A3 hzy hz
  let k' := subfieldOfKer ψ hkey
  -- (A1) and (A2) for `ψ` and `k'`
  have A1 (x : Kˣ) : ψ (.ofMul x) = 0 ↔ (x : K) ∈ k' := (mem_subfieldOfKer ψ hkey).symm
  have A2 (x y : Kˣ) (hxy : (x : K) + y = 1) (_ : (x : K) ∉ k') :
      ¬ VAlgIndep l ![ψ (.ofMul x), ψ (.ofMul y)] :=
    not_vAlgIndep_psi hφ hxy
  obtain ⟨-, -, τ, r, hr, hτk', hψτ⟩ := theoremA_perfect k' l hl ψ A1 A2 A3 A4
  -- some `τ x` is not in `l`, by (A3)
  have hK : ∃ x : K, τ x ∉ l := by
    obtain ⟨x, hx⟩ := A3
    exact ⟨x 0, fun h ↦ hx.ne_zero 0 ((A1 (x 0)).2 ((hτk' _).1 h))⟩
  -- lift `ψ(x) = r [τ x]` from `V_{L|l}` to `VOf H'`
  have hdeg := degOne_cls_eq_of_proj hH' hl hφ τ hr hψτ hK
  have hτ : H ≤ (Subgroup.sat H').comap (Units.map (τ : K →* L)) := by
    intro x hx
    have h0 : r • cls H' (.ofMul (Units.map (τ : K →* L) x)) = 0 := by
      rw [← hdeg, cls_eq_zero_of_mem hx, map_zero]
    exact (cls_eq_zero_iff _).1 ((smul_eq_zero.1 h0).resolve_left hr)
  refine ⟨τ, r, hr, hdeg, hτ, ?_⟩
  refine eq_degScale_comp_map ((isGraded_proj _).comp hφ) τ hτ r fun x ↦ ?_
  rw [degOne_comp _ hφ, degOne_proj, LinearMap.comp_apply, hdeg, map_smul, proj_cls]

/-- **Theorem C modulo a saturated subgroup of constants** (generalization of Blueprint
Theorem C; saturated case of Blueprint Theorem 11.12). Under the hypotheses of
`theoremC_general`, if moreover `H'` is
saturated in `Lˣ` (`y ^ n ∈ H'` with `n > 0` implies `y ∈ H'`; for instance `H' = lˣ`, or `H'` the
group of roots of unity), then `τ` maps `H` into `H'` and `φ = r^deg ∘ τ_*`. -/
theorem theoremC_general_of_saturated [PerfectField L] (k : Subfield K)
    (hk : ∀ x : K, IsAlgebraic k x → x ∈ k) (hkK : ∃ x : K, x ∉ k)
    (H : Subgroup Kˣ) (hH : H ≤ constUnits k K)
    (l : Subfield L) (hl : ∀ x : L, IsAlgebraic l x → x ∈ l)
    (H' : Subgroup Lˣ) (hH' : H' ≤ constUnits l L)
    (hsat : ∀ (y : Lˣ) (n : ℕ), 0 < n → y ^ n ∈ H' → y ∈ H')
    (φ : MilnorKQ H →ₐ[ℚ] MilnorKQ H') (hφ : IsGraded φ)
    (hφ₁ : Function.Injective (degOne φ))
    (A3 : ∃ x : Fin 2 → Kˣ, VAlgIndep l fun i ↦ VOf.proj hH' (degOne φ 〚x i〛))
    (A4 : ringChar L ≠ 0 → ringChar K ≠ 0) :
    ∃ (τ : K →+* L) (r : ℚ) (hτ : H ≤ H'.comap (Units.map (τ : K →* L))), r ≠ 0 ∧
      φ = (degScale H' r).comp (map τ hτ) := by
  obtain ⟨τ, r, hr, hdeg, hτ, -⟩ :=
    theoremC_general k hk hkK H hH l hl H' hH' φ hφ hφ₁ A3 A4
  have hτ' : H ≤ H'.comap (Units.map (τ : K →* L)) := fun x hx ↦ by
    obtain ⟨n, hn, hxn⟩ := hτ hx
    exact hsat _ n hn hxn
  exact ⟨τ, r, hτ', hr, eq_degScale_comp_map hφ τ hτ' r hdeg⟩

/-- **Blueprint Theorem C, derived from `theoremC_general`** (the case `H = ⊥`, `H' = ⊥`,
`k = k₀`, `l = l₀`): the conclusion of `theoremC`, under the same hypotheses. -/
theorem theoremC_of_general [PerfectField L]
    (k₀ : Subfield K) (hk₀ : ∀ x : K, x ∈ k₀ ↔ IsAlgebraic (⊥ : Subfield K) x)
    (l₀ : Subfield L) (hl₀ : ∀ x : L, x ∈ l₀ ↔ IsAlgebraic (⊥ : Subfield L) x)
    (hK : ∃ x : K, Transcendental (⊥ : Subfield K) x)
    (φ : MilnorKQ (⊥ : Subgroup Kˣ) →ₐ[ℚ] MilnorKQ (⊥ : Subgroup Lˣ)) (hφ : IsGraded φ)
    (hφ₁ : Function.Injective (degOne φ))
    (A3 : ∃ x : Fin 2 → Kˣ,
      VAlgIndep l₀ fun i ↦ VOf.proj (bot_le : ⊥ ≤ constUnits l₀ L) (degOne φ 〚x i〛))
    (A4 : ringChar L ≠ 0 → ringChar K ≠ 0) :
    ∃ (τ : K →+* L) (r : ℚ), r ≠ 0 ∧ (∀ x : K, τ x ∈ l₀ ↔ x ∈ k₀) ∧
      φ = (degScale (⊥ : Subgroup Lˣ) r).comp (map τ bot_le) := by
  have hkK : ∃ x : K, x ∉ k₀ := hK.imp fun x hx h ↦ hx ((hk₀ x).1 h)
  obtain ⟨τ, r, hr, hdeg, -⟩ := theoremC_general k₀ (isRelAlgClosed_of_forall_mem_iff hk₀) hkK
    ⊥ bot_le l₀ (isRelAlgClosed_of_forall_mem_iff hl₀) ⊥ bot_le φ hφ hφ₁ A3 A4
  refine ⟨τ, r, hr, fun x ↦ ?_, eq_degScale_comp_map hφ τ bot_le r hdeg⟩
  rw [hl₀, hk₀, isAlgebraic_bot_map_iff]

end MilnorAlgDep
