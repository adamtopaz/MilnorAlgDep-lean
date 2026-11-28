module

public import MilnorAlgDep.Kronecker.Integral.Defs
public import MilnorAlgDep.Milnor.Integral.DegOne
public import TauCeti.RingTheory.Valuation.Discrete.TameSymbol

/-!
# Tame symbols on the integral Milnor ring and tame compatibility

Kronecker programme, integral theorem for function fields of curves (issue #35), following the
written proof `R5` ("Integral Milnor K-rings of function fields of curves over fields algebraic
over ℚ"), §1.1, §1.2 and item E2 of §9. This file connects the integral Milnor ring `MilnorK L`
(`MilnorAlgDep.Milnor.Comparison.Integral`) with the abstract interface
`MilnorAlgDep.Kronecker.IsTameCompatible` (`MilnorAlgDep.Kronecker.Integral.Defs`).

## The tame symbol

For a valuation `v : Valuation L ℤᵐ⁰` (no hypothesis on `v`), Tau Ceti's tame symbol
`Valuation.tameSymbol v a b = res ((-1)^(m n) a^n b^(-m)) ∈ κ(v)ˣ` (`m = ord_v a`, `n = ord_v b`)
is bimultiplicative and kills the Steinberg pairs (`Valuation.tameSymbol_of_add_eq_one`). We extend
it to an additive map `MilnorK.tameSymbol v : K^M_*(L) → κ(v)ˣ` with `∂_v {a, b} = ∂_v(a, b)`
(`MilnorK.tameSymbol_symbol`). Rather than projecting onto degree two, we let `K^M_*(L)` act on
the abelian group `ℤ × Lˣ × κ(v)ˣ` (a module over `K^M_*(L)` truncated in degree two): `a` acts by
`(n, b, c) ↦ (0, a^n, ∂_v(a, b))`, written multiplicatively in the last two factors. The product
of the operators of `a` and `a'` is `(n, b, c) ↦ (0, 1, ∂_v(a, a')^n)`, which is trivial on
Steinberg pairs, so the universal property of `K^M_*(L)` applies (`MilnorK.tameRep`). The tame
symbol is the last coordinate of the image of `(1, 1, 1)`. Consequently `{a, b} = 0` in
`K^M_*(L)` implies
`v ((-1)^(m n) a^n b^(-m) - 1) < 1` (`MilnorK.v_tameUnit_sub_one_lt_one_of_symbol_eq_zero`), which
is all that is used downstream.

## Graded isomorphisms

For a graded ring isomorphism `φ : K^M_*(K) ≃+* K^M_*(L)` (`MilnorK.IsGraded`), its degree-one
part is a group isomorphism `MilnorK.degOneEquiv φ hφ : Kˣ ≃* Lˣ` with
`φ (ι x) = ι (degOneEquiv φ hφ x)`; `φ.symm` is graded (`MilnorK.IsGraded.symm`) and its degree-one
part is the inverse (`MilnorK.degOneEquiv_symm`); every group isomorphism `Kˣ ≃* Lˣ` sends `-1` to
`-1` (`MilnorK.map_neg_one_of_mulEquiv`). The degree-one part of a graded ring homomorphism is
tame-compatible for every curve data (`MilnorK.isTameCompatible_degOne`), so `ψ` and `ψ⁻¹` are
(`MilnorK.isTameCompatible_degOneEquiv`, `MilnorK.isTameCompatible_degOneEquiv_symm`).

Conversely, a field isomorphism `τ : K ≃+* L` induces `MilnorK.mapEquiv τ` with degree-one part
`τ`, and its composite with the automorphism `MilnorK.negDeg L` (multiplication by `(-1)^n` in
degree `n`, `MilnorK.negDeg_of_mem_grade`) has degree-one part `x ↦ (τ x)⁻¹`
(`MilnorK.degOneEquiv_mapEquiv`, `MilnorK.degOneEquiv_negDeg_mapEquiv`).

## Assembly

The abstract theorem (R5 E16: a group isomorphism `ψ : Kˣ ≃* Lˣ` with `ψ`, `ψ⁻¹` tame-compatible
for curve data on both sides is `τ` or `τ⁻¹` for a field isomorphism `τ`) is
`MilnorAlgDep.Kronecker.Integral.Theorem`; this file does not import it.
`MilnorK.exists_ringEquiv_of_isGraded` and `MilnorK.exists_ringEquiv_eq_mapEquiv_of_isGraded`
derive the final statement from its conclusion, taken as the hypothesis `habs`: every graded ring
isomorphism `φ` satisfies `φ ∘ ι = ι ∘ τ` or `φ ∘ ι = ι ∘ (τ ·)⁻¹`, that is, `φ = τ_*` or
`φ = (-1)^deg ∘ τ_*`. The unconditional statements are in
`MilnorAlgDep.Kronecker.Integral.Main`.
-/

@[expose] public section

namespace MilnorAlgDep

open WithZero

namespace MilnorK

/-! ### The tame symbol on `K^M_*(L)` -/

section TameSymbol

variable {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰)

/-- The tame symbol `(a, b) ↦ ∂_v(a, b)` (Tau Ceti's `Valuation.tameSymbol`) as a biadditive map
`Lˣ × Lˣ → κ(v)ˣ` (written additively). -/
noncomputable def tamePairing :
    Additive Lˣ →+ Additive Lˣ →+ Additive (IsLocalRing.ResidueField v.valuationSubring)ˣ :=
  AddMonoidHom.mk'
    (fun a ↦ AddMonoidHom.mk' (fun b ↦ .ofMul (v.tameSymbol a.toMul b.toMul))
      fun b₁ b₂ ↦ v.tameSymbol_mul_right a.toMul b₁.toMul b₂.toMul)
    fun a₁ a₂ ↦ AddMonoidHom.ext fun b ↦ v.tameSymbol_mul_left a₁.toMul a₂.toMul b.toMul

@[simp]
theorem tamePairing_apply (a b : Additive Lˣ) :
    tamePairing v a b = .ofMul (v.tameSymbol a.toMul b.toMul) :=
  rfl

/-- The abelian group `ℤ × Lˣ × κ(v)ˣ` (written additively) on which `K^M_*(L)` acts through its
quotient truncated in degree two, the last factor carrying the tame symbol. -/
abbrev TameModule : Type _ :=
  ℤ × Additive Lˣ × Additive (IsLocalRing.ResidueField v.valuationSubring)ˣ

/-- The operator `(n, b, c) ↦ (0, n • a, ∂_v(a, b))` by which `a : Lˣ` acts on
`ℤ × Lˣ × κ(v)ˣ`. -/
noncomputable def tameOp (a : Additive Lˣ) : AddMonoid.End (TameModule v) where
  toFun x := (0, x.1 • a, tamePairing v a x.2.1)
  map_zero' := by simp
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, Prod.mk_add_mk, add_zero]

theorem tameOp_apply (a : Additive Lˣ) (x : TameModule v) :
    tameOp v a x = (0, x.1 • a, tamePairing v a x.2.1) :=
  rfl

/-- `a ↦ tameOp v a` is additive. -/
noncomputable def tameOpHom : Additive Lˣ →+ AddMonoid.End (TameModule v) :=
  AddMonoidHom.mk' (tameOp v) fun a b ↦ AddMonoidHom.ext fun x ↦ by
    change tameOp v (a + b) x = tameOp v a x + tameOp v b x
    simp only [tameOp_apply, smul_add, map_add, AddMonoidHom.add_apply, Prod.mk_add_mk, add_zero]

/-- The ring homomorphism `K^M_*(L) → End(ℤ × Lˣ × κ(v)ˣ)` extending `a ↦ tameOp v a`: the
product `tameOp v a * tameOp v b` is `(n, x, c) ↦ (0, 0, n • ∂_v(a, b))`, which vanishes on
Steinberg pairs (`Valuation.tameSymbol_of_add_eq_one`). -/
noncomputable def tameRep : MilnorK L →+* AddMonoid.End (TameModule v) :=
  lift (tameOpHom v) fun a b hab ↦ AddMonoidHom.ext fun x ↦ by
    change tameOp v (.ofMul a) (tameOp v (.ofMul b) x) = (0 : TameModule v)
    rw [tameOp_apply, tameOp_apply, zero_smul, map_zsmul, tamePairing_apply, toMul_ofMul,
      toMul_ofMul, v.tameSymbol_of_add_eq_one hab, ofMul_one, smul_zero]
    rfl

theorem tameRep_ι (a : Additive Lˣ) : tameRep v (ι L a) = tameOp v a :=
  lift_ι _ _ a

/-- **The tame symbol on the integral Milnor ring** (R5 §1.2, item E2 of R5 §9): the additive map
`∂_v : K^M_*(L) → κ(v)ˣ` with `∂_v {a, b} = res ((-1)^(m n) a^n b^(-m))`, `m = ord_v a`,
`n = ord_v b` (`MilnorK.tameSymbol_symbol`, `Valuation.tameSymbol_def`); it vanishes on `K^M_1`
(`MilnorK.tameSymbol_ι`). Only its values on symbols are used. No hypothesis on `v` is needed.
(Kronecker programme, integral theorem; issue #35.) -/
noncomputable def tameSymbol : MilnorK L →+ Additive (IsLocalRing.ResidueField v.valuationSubring)ˣ
    where
  toFun x := (tameRep v x (1, 0, 0)).2.2
  map_zero' := by simp
  map_add' x y := by rw [map_add]; rfl

theorem tameSymbol_apply (x : MilnorK L) : tameSymbol v x = (tameRep v x (1, 0, 0)).2.2 :=
  rfl

/-- The tame symbol vanishes in degree one. -/
@[simp]
theorem tameSymbol_ι (a : Additive Lˣ) : tameSymbol v (ι L a) = 0 := by
  simp [tameSymbol_apply, tameRep_ι, tameOp_apply]

/-- **The tame symbol of `{a, b}`** is Tau Ceti's tame symbol
`∂_v(a, b) = res ((-1)^(m n) a^n b^(-m))` (R5 §1.2). -/
@[simp]
theorem tameSymbol_symbol (a b : Lˣ) :
    tameSymbol v (symbol L a b) = .ofMul (v.tameSymbol a b) := by
  simp [tameSymbol_apply, symbol, tameRep_ι, tameOp_apply]

/-- If `{a, b} = 0` in `K^M_*(L)`, the tame symbol `∂_v(a, b)` is trivial. -/
theorem tameSymbol_eq_one_of_symbol_eq_zero {a b : Lˣ} (h : symbol L a b = 0) :
    v.tameSymbol a b = 1 := by
  have := tameSymbol_symbol v a b
  rw [h, map_zero] at this
  exact (Additive.ofMul.injective this.symm).trans rfl

/-- A unit `u` of the valuation ring with trivial residue is `≡ 1`: `v (u - 1) < 1`. -/
theorem v_sub_one_lt_one_of_unitGroupToResidueFieldUnits_eq_one
    {u : v.valuationSubring.unitGroup}
    (h : v.valuationSubring.unitGroupToResidueFieldUnits u = 1) :
    v (((u : Lˣ) : L) - 1) < 1 := by
  have hu : u ∈ v.valuationSubring.unitGroupToResidueFieldUnits.ker := h
  rw [ValuationSubring.ker_unitGroupToResidueFieldUnits, Subgroup.mem_comap,
    Subgroup.coe_subtype, ValuationSubring.mem_principalUnitGroup_iff] at hu
  exact (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one.2 hu

/-- **R5 §1.2, as used downstream.** If `{a, b} = 0` in `K^M_*(L)`, then, with `m = ord_v a`,
`n = ord_v b`, the unit `(-1)^(m n) a^n b^(-m)` is `≡ 1` at `v`. (Kronecker programme, integral
theorem; issue #35.) -/
theorem v_tameUnit_sub_one_lt_one_of_symbol_eq_zero {a b : Lˣ} (h : symbol L a b = 0) :
    v ((v.tameUnit a b : L) - 1) < 1 :=
  v_sub_one_lt_one_of_unitGroupToResidueFieldUnits_eq_one v
    (u := ⟨v.tameUnit a b, v.tameUnit_mem_unitGroup a b⟩)
    ((v.tameSymbol_def a b).symm.trans (tameSymbol_eq_one_of_symbol_eq_zero v h))

end TameSymbol

/-! ### Graded homomorphisms and their degree-one parts -/

section Graded

variable {K L M : Type*} [Field K] [Field L] [Field M]

theorem grade_eq_pow (n : ℕ) : grade L n = grade L 1 ^ n := by
  rw [grade_one]
  rfl

/-- A ring homomorphism `K^M_*(K) → K^M_*(L)` mapping degree one into degree one is graded. -/
theorem isGraded_of_mem_grade_one {φ : MilnorK K →+* MilnorK L}
    (h : ∀ a : Additive Kˣ, φ (ι K a) ∈ grade L 1) : IsGraded φ := by
  intro n x hx
  have hle : (grade K 1).map φ.toIntAlgHom.toLinearMap ≤ grade L 1 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, rfl⟩ := mem_grade_one_iff.1 hy
    exact h a
  rw [grade_eq_pow] at hx ⊢
  have hx' : φ x ∈ (grade K 1 ^ n).map φ.toIntAlgHom.toLinearMap := ⟨x, hx, rfl⟩
  rw [Submodule.map_pow] at hx'
  exact pow_le_pow_left' hle n hx'

theorem IsGraded.comp {φ : MilnorK K →+* MilnorK L} {φ' : MilnorK L →+* MilnorK M}
    (hφ : IsGraded φ) (hφ' : IsGraded φ') : IsGraded (φ'.comp φ) :=
  fun n x hx ↦ hφ' n _ (hφ n x hx)

variable (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L))

/-- **R5 §1.1: the degree-one part of a graded ring isomorphism** `φ : K^M_*(K) ≃+* K^M_*(L)`,
as a group isomorphism `Kˣ ≃* Lˣ`; it satisfies `φ (ι x) = ι (degOneEquiv φ hφ x)`
(`MilnorK.apply_ι_ofMul`). (Kronecker programme, integral theorem; issue #35.) -/
noncomputable def degOneEquiv : Kˣ ≃* Lˣ :=
  MulEquiv.ofBijective (MonoidHom.toAdditive.symm (degOne (φ : MilnorK K →+* MilnorK L)))
    (hφ.degOne_bijective φ.bijective)

theorem apply_ι_ofMul (x : Kˣ) : φ (ι K (.ofMul x)) = ι L (.ofMul (degOneEquiv φ hφ x)) :=
  hφ.apply_ι (.ofMul x)

theorem degOneEquiv_eq_of_apply_ι {x : Kˣ} {y : Lˣ} (h : φ (ι K (.ofMul x)) = ι L (.ofMul y)) :
    degOneEquiv φ hφ x = y := by
  rw [apply_ι_ofMul φ hφ, ι_inj] at h
  exact Additive.ofMul.injective h

/-- The inverse of a graded ring isomorphism is graded: it maps `ι y` to `ι ψ⁻¹(y)`. -/
theorem IsGraded.symm {φ : MilnorK K ≃+* MilnorK L} (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    IsGraded (φ.symm : MilnorK L →+* MilnorK K) :=
  isGraded_of_mem_grade_one fun b ↦ by
    have h : φ (ι K (.ofMul ((degOneEquiv φ hφ).symm b.toMul))) = ι L b := by
      rw [apply_ι_ofMul φ hφ, MulEquiv.apply_symm_apply, ofMul_toMul]
    rw [RingEquiv.coe_toRingHom, ← h, RingEquiv.symm_apply_apply]
    exact ι_mem_grade_one _

/-- The degree-one part of `φ.symm` is the inverse of the degree-one part of `φ`. -/
theorem degOneEquiv_symm : degOneEquiv φ.symm hφ.symm = (degOneEquiv φ hφ).symm := by
  ext y
  refine congrArg Units.val (degOneEquiv_eq_of_apply_ι _ _ ?_)
  rw [RingEquiv.symm_apply_eq, apply_ι_ofMul φ hφ, MulEquiv.apply_symm_apply]

/-- A group homomorphism `Kˣ →* Lˣ` of fields maps `-1` to `1` or `-1`. -/
theorem map_neg_one_eq_one_or {F : Type*} [FunLike F Kˣ Lˣ] [MonoidHomClass F Kˣ Lˣ] (ψ : F) :
    ψ (-1) = 1 ∨ ψ (-1) = -1 := by
  have h2 : ((ψ (-1) : Lˣ) : L) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, neg_one_sq, map_one, Units.val_one]
  rcases sq_eq_one_iff.1 h2 with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [h, Units.val_neg, Units.val_one]))

/-- **R5 §1.1: `ψ(-1) = -1`.** Every group isomorphism `Kˣ ≃* Lˣ` of fields maps `-1` to `-1`
(the unique element of order two, if there is one). -/
theorem map_neg_one_of_mulEquiv (ψ : Kˣ ≃* Lˣ) : ψ (-1) = -1 := by
  rcases map_neg_one_eq_one_or ψ with h | h
  · have hK : (-1 : Kˣ) = 1 := ψ.injective (h.trans (map_one ψ).symm)
    have hL : (-1 : Lˣ) = 1 := by
      rcases map_neg_one_eq_one_or ψ.symm with h' | h'
      · exact ψ.symm.injective (h'.trans (map_one _).symm)
      · exact ψ.symm.injective (by rw [h', hK, map_one])
    exact h.trans hL.symm
  · exact h

/-- The degree-one part of a graded ring isomorphism maps `-1` to `-1` (R5 §1.1). -/
theorem degOneEquiv_neg_one : degOneEquiv φ hφ (-1) = -1 :=
  map_neg_one_of_mulEquiv _

end Graded

/-! ### Tame compatibility -/

section TameCompatible

-- TODO(move): this lemma belongs next to `Kronecker.CurveData.tameUnit`.
/-- The unit `(-1)^(m n) a^n b^(-m)` of `Kronecker.CurveData.tameUnit` is Tau Ceti's
`Valuation.tameUnit` of the valuation at the point. -/
theorem _root_.MilnorAlgDep.Kronecker.CurveData.tameUnit_eq_tameUnit {L : Type*} [Field L]
    {l : Subfield L} {Y : Type*} (D : Kronecker.CurveData L l Y) (P : Y) (a b : Lˣ) :
    D.tameUnit P a b = (D.v P).tameUnit a b := by
  rw [Valuation.tameUnit_def, Valuation.ord_def, Valuation.ord_def]
  rfl

variable {K L : Type*} [Field K] [Field L]

/-- **R5 §1.1–§1.2, item E2 of R5 §9: the degree-one part of a graded ring homomorphism
`K^M_*(K) → K^M_*(L)` is tame-compatible** with respect to every curve data on `L`: the symbol
`{z, 1 - z}` vanishes in `K^M_*(K)`, hence `{ψ z, ψ (1 - z)}` vanishes in `K^M_*(L)`, hence so does
its tame symbol at every point. (Kronecker programme, integral theorem; issue #35.) -/
theorem isTameCompatible_degOne {φ : MilnorK K →+* MilnorK L} (hφ : IsGraded φ)
    {l : Subfield L} {Y : Type*} (D : Kronecker.CurveData L l Y) :
    Kronecker.IsTameCompatible D (MonoidHom.toAdditive.symm (degOne φ)) := by
  intro P z hz
  set ψ : Kˣ →* Lˣ := MonoidHom.toAdditive.symm (degOne φ)
  have hψ (x : Kˣ) : φ (ι K (.ofMul x)) = ι L (.ofMul (ψ x)) := hφ.apply_ι (.ofMul x)
  have hsymb : symbol L (ψ z) (ψ (Units.mk0 _ hz)) = 0 := by
    rw [symbol, ← hψ, ← hψ, ← map_mul]
    exact (congrArg φ (symbol_eq_zero K (by simp))).trans (map_zero φ)
  rw [Kronecker.CurveData.tameUnit_eq_tameUnit]
  exact v_tameUnit_sub_one_lt_one_of_symbol_eq_zero (D.v P) hsymb

variable (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L))

/-- **R5 §1.1–§1.2: the degree-one part `ψ` of a graded ring isomorphism is tame-compatible**
with respect to every curve data on `L`. (Kronecker programme, integral theorem; issue #35.) -/
theorem isTameCompatible_degOneEquiv {l : Subfield L} {Y : Type*}
    (D : Kronecker.CurveData L l Y) :
    Kronecker.IsTameCompatible D (degOneEquiv φ hφ : Kˣ →* Lˣ) :=
  isTameCompatible_degOne hφ D

/-- **R5 §1.1–§1.2: the inverse `ψ⁻¹` of the degree-one part of a graded ring isomorphism is
tame-compatible** with respect to every curve data on `K`. (Kronecker programme, integral theorem;
issue #35.) -/
theorem isTameCompatible_degOneEquiv_symm {k : Subfield K} {X : Type*}
    (D : Kronecker.CurveData K k X) :
    Kronecker.IsTameCompatible D ((degOneEquiv φ hφ).symm : Lˣ →* Kˣ) := by
  rw [← degOneEquiv_symm φ hφ]
  exact isTameCompatible_degOne hφ.symm D

end TameCompatible

/-! ### Field isomorphisms and the automorphism `(-1)^deg` -/

section Converse

variable {K L : Type*} [Field K] [Field L]

variable (L) in
/-- The ring endomorphism of `K^M_*(L)` sending `ι a` to `-ι a = ι a⁻¹`; it is multiplication by
`(-1)^n` in degree `n` (`MilnorK.negDeg_of_mem_grade`). -/
noncomputable def negDegHom : MilnorK L →+* MilnorK L :=
  lift (-ι L) fun a b hab ↦ by
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, neg_mul_neg]
    exact ι_mul_ι_eq_zero L hab

theorem negDegHom_ι (a : Additive Lˣ) : negDegHom L (ι L a) = -ι L a :=
  lift_ι _ _ a

theorem negDegHom_comp_negDegHom : (negDegHom L).comp (negDegHom L) = RingHom.id _ :=
  ringHom_ext fun a ↦ by
    rw [RingHom.comp_apply, negDegHom_ι, map_neg, negDegHom_ι, neg_neg, RingHom.id_apply]

variable (L) in
/-- **R5 §1.1: the automorphism `(-1)^deg`** of `K^M_*(L)`: multiplication by `(-1)^n` in degree
`n` (`MilnorK.negDeg_of_mem_grade`), the ring automorphism with `ι a ↦ ι a⁻¹`. -/
noncomputable def negDeg : MilnorK L ≃+* MilnorK L :=
  RingEquiv.ofRingHom (negDegHom L) (negDegHom L) negDegHom_comp_negDegHom
    negDegHom_comp_negDegHom

theorem negDeg_ι (a : Additive Lˣ) : negDeg L (ι L a) = -ι L a :=
  negDegHom_ι a

/-- `negDeg` is multiplication by `(-1)^n` in degree `n`. -/
theorem negDeg_of_mem_grade {n : ℕ} {x : MilnorK L} (hx : x ∈ grade L n) :
    negDeg L x = (-1 : ℤ) ^ n • x := by
  rw [grade] at hx
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add x y i hx hy ihx ihy => rw [map_add, ihx, ihy, smul_add]
  | mem_mul m hm i x hx ih =>
    obtain ⟨a, rfl⟩ := hm
    rw [map_mul, ih, AddMonoidHom.coe_toIntLinearMap, negDeg_ι, mul_smul_comm, pow_succ',
      mul_smul, neg_one_smul, neg_mul, smul_neg]

theorem isGraded_negDeg : IsGraded (negDeg L : MilnorK L →+* MilnorK L) := fun n x hx ↦ by
  rw [RingEquiv.coe_toRingHom, negDeg_of_mem_grade hx]
  exact Submodule.smul_mem _ _ hx

/-- The homomorphism `τ_*` induced by a ring homomorphism is graded. -/
theorem isGraded_map (τ : K →+* L) : IsGraded (map τ) :=
  isGraded_of_mem_grade_one fun a ↦ by
    rw [← ofMul_toMul a, map_ι]
    exact ι_mem_grade_one _

/-- The isomorphism `τ_* : K^M_*(K) ≃+* K^M_*(L)` induced by a field isomorphism `τ`. -/
noncomputable def mapEquiv (τ : K ≃+* L) : MilnorK K ≃+* MilnorK L :=
  RingEquiv.ofRingHom (map τ) (map τ.symm)
    (by rw [map_comp, RingEquiv.comp_symm, map_id])
    (by rw [map_comp, RingEquiv.symm_comp, map_id])

theorem mapEquiv_ι (τ : K ≃+* L) (a : Kˣ) :
    mapEquiv τ (ι K (.ofMul a)) = ι L (.ofMul (Units.map (τ : K →* L) a)) :=
  map_ι _ a

theorem isGraded_mapEquiv (τ : K ≃+* L) :
    IsGraded (mapEquiv τ : MilnorK K →+* MilnorK L) :=
  isGraded_map (τ : K →+* L)

/-- **R5 §1.1, converse:** the degree-one part of `τ_*` is `τ`. -/
theorem degOneEquiv_mapEquiv (τ : K ≃+* L) (x : Kˣ) :
    (degOneEquiv (mapEquiv τ) (isGraded_mapEquiv τ) x : L) = τ x :=
  congrArg Units.val (degOneEquiv_eq_of_apply_ι _ _ (mapEquiv_ι τ x))

theorem isGraded_negDeg_mapEquiv (τ : K ≃+* L) :
    IsGraded ((mapEquiv τ).trans (negDeg L) : MilnorK K →+* MilnorK L) := by
  rw [RingEquiv.toRingHom_trans]
  exact (isGraded_mapEquiv τ).comp isGraded_negDeg

/-- **R5 §1.1, converse:** the degree-one part of `(-1)^deg ∘ τ_*` is `x ↦ (τ x)⁻¹`. -/
theorem degOneEquiv_negDeg_mapEquiv (τ : K ≃+* L) (x : Kˣ) :
    (degOneEquiv ((mapEquiv τ).trans (negDeg L)) (isGraded_negDeg_mapEquiv τ) x : L) =
      (τ x)⁻¹ := by
  have h : ((mapEquiv τ).trans (negDeg L)) (ι K (.ofMul x)) =
      ι L (.ofMul (Units.map (τ : K →* L) x)⁻¹) := by
    rw [RingEquiv.trans_apply, mapEquiv_ι, negDeg_ι, ofMul_inv, map_neg]
  rw [degOneEquiv_eq_of_apply_ι _ _ h, Units.val_inv_eq_inv_val]
  rfl

/-- A graded ring isomorphism whose degree-one part is `τ` is `τ_*`. -/
theorem eq_mapEquiv_of_degOneEquiv {φ : MilnorK K ≃+* MilnorK L}
    (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) {τ : K ≃+* L}
    (h : ∀ x : Kˣ, (degOneEquiv φ hφ x : L) = τ x) : φ = mapEquiv τ := by
  have h' : (φ : MilnorK K →+* MilnorK L) = (mapEquiv τ : MilnorK K →+* MilnorK L) :=
    ringHom_ext fun x ↦ by
      rw [RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom, apply_ι_ofMul φ hφ, mapEquiv_ι]
      exact congrArg _ (congrArg _ (Units.ext (h x)))
  exact RingEquiv.ext (RingHom.congr_fun h')

/-- A graded ring isomorphism whose degree-one part is `x ↦ (τ x)⁻¹` is `(-1)^deg ∘ τ_*`. -/
theorem eq_negDeg_mapEquiv_of_degOneEquiv {φ : MilnorK K ≃+* MilnorK L}
    (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) {τ : K ≃+* L}
    (h : ∀ x : Kˣ, (degOneEquiv φ hφ x : L) = (τ x)⁻¹) :
    φ = (mapEquiv τ).trans (negDeg L) := by
  have h' : (φ : MilnorK K →+* MilnorK L) =
      ((mapEquiv τ).trans (negDeg L) : MilnorK K →+* MilnorK L) :=
    ringHom_ext fun x ↦ by
      rw [RingEquiv.coe_toRingHom, RingEquiv.coe_toRingHom, apply_ι_ofMul φ hφ,
        apply_ι_ofMul _ (isGraded_negDeg_mapEquiv τ)]
      exact congrArg _ (congrArg _ (Units.ext ((h x).trans (degOneEquiv_negDeg_mapEquiv τ x).symm)))
  exact RingEquiv.ext (RingHom.congr_fun h')

end Converse

/-! ### Assembly (conditional on the abstract theorem) -/

section Assembly

variable {K L : Type*} [Field K] [Field L] {k : Subfield K} {X : Type*} {l : Subfield L}
  {Y : Type*}

/-- **The integral theorem for curves, reduced to the abstract theorem** (R5 Theorem 2 = item E16
of R5 §9 combined with item E2). Let `DK`, `DL` be curve data on `K` and `L`, and suppose the
conclusion `habs` of the abstract theorem holds for them: every group isomorphism `ψ : Kˣ ≃* Lˣ`
such that `ψ` and `ψ⁻¹` are tame-compatible is, for some field isomorphism `τ : K ≃+* L`, either
`τ` or `x ↦ (τ x)⁻¹` on `Kˣ`. (The abstract theorem, R5 E16,
`Kronecker.exists_ringEquiv_of_isAlgebraic`, proves `habs` when `K`, `L` have characteristic `0`,
`DK` satisfies (C5) and `k` is algebraic over `ℚ`; it is not imported here, and the unconditional
statement is `MilnorK.exists_eq_mapEquiv_of_isAlgebraic`.) Then every graded ring isomorphism
`φ : K^M_*(K) ≃+* K^M_*(L)` satisfies `φ ∘ ι = ι ∘ τ` or `φ ∘ ι = ι ∘ (τ ·)⁻¹` for a field
isomorphism `τ`. (Kronecker programme, integral theorem; issue #35.) -/
theorem exists_ringEquiv_of_isGraded (DK : Kronecker.CurveData K k X)
    (DL : Kronecker.CurveData L l Y)
    (habs : ∀ ψ : Kˣ ≃* Lˣ, Kronecker.IsTameCompatible DL (ψ : Kˣ →* Lˣ) →
      Kronecker.IsTameCompatible DK (ψ.symm : Lˣ →* Kˣ) →
      ∃ τ : K ≃+* L, (∀ x : Kˣ, (ψ x : L) = τ x) ∨ ∀ x : Kˣ, (ψ x : L) = (τ x)⁻¹)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃ τ : K ≃+* L,
      (∀ x : Kˣ, φ (ι K (.ofMul x)) = ι L (.ofMul (Units.map (τ : K →* L) x))) ∨
        ∀ x : Kˣ, φ (ι K (.ofMul x)) = ι L (.ofMul (Units.map (τ : K →* L) x)⁻¹) := by
  obtain ⟨τ, hτ⟩ := habs (degOneEquiv φ hφ) (isTameCompatible_degOneEquiv φ hφ DL)
    (isTameCompatible_degOneEquiv_symm φ hφ DK)
  refine ⟨τ, hτ.imp (fun h x ↦ ?_) fun h x ↦ ?_⟩
  · rw [apply_ι_ofMul φ hφ]
    exact congrArg _ (congrArg _ (Units.ext (h x)))
  · rw [apply_ι_ofMul φ hφ]
    exact congrArg _ (congrArg _ (Units.ext (by rw [h x, Units.val_inv_eq_inv_val]; rfl)))

/-- **Every graded ring isomorphism is `(±1)^deg ∘ τ_*`**, under the conclusion `habs` of the
abstract theorem (see `MilnorK.exists_ringEquiv_of_isGraded`): `φ = τ_*` or
`φ = (-1)^deg ∘ τ_*` for a field isomorphism `τ : K ≃+* L`. (Kronecker programme, integral
theorem; issue #35.) -/
theorem exists_ringEquiv_eq_mapEquiv_of_isGraded (DK : Kronecker.CurveData K k X)
    (DL : Kronecker.CurveData L l Y)
    (habs : ∀ ψ : Kˣ ≃* Lˣ, Kronecker.IsTameCompatible DL (ψ : Kˣ →* Lˣ) →
      Kronecker.IsTameCompatible DK (ψ.symm : Lˣ →* Kˣ) →
      ∃ τ : K ≃+* L, (∀ x : Kˣ, (ψ x : L) = τ x) ∨ ∀ x : Kˣ, (ψ x : L) = (τ x)⁻¹)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : IsGraded (φ : MilnorK K →+* MilnorK L)) :
    ∃ τ : K ≃+* L, φ = mapEquiv τ ∨ φ = (mapEquiv τ).trans (negDeg L) := by
  obtain ⟨τ, hτ⟩ := habs (degOneEquiv φ hφ) (isTameCompatible_degOneEquiv φ hφ DL)
    (isTameCompatible_degOneEquiv_symm φ hφ DK)
  exact ⟨τ, hτ.imp (eq_mapEquiv_of_degOneEquiv hφ) (eq_negDeg_mapEquiv_of_degOneEquiv hφ)⟩

end Assembly

end MilnorK

end MilnorAlgDep
