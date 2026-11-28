module

public import MilnorAlgDep.StepB.Abstract
public import MilnorAlgDep.Standard.Differentials.Independence
public import Mathlib.FieldTheory.PrimeField
public import Mathlib.Algebra.Algebra.ZMod

/-!
# Step B forces a derivation

This file belongs to the working notes `notes/kronecker.tex` (branch `kronecker`;
"Steinberg-compatible homomorphisms: notes towards Kronecker dimension two"), **not** to the
blueprint. It formalizes Proposition 3.1 of the notes (`prop:nogo`, "Step B forces a
derivation"), which is the no-go statement in the motivation of Blueprint Section 9 (Section 9.1);
it is not used in the proofs of Section 9.

Let `D : StepBData K F Ω` be the data of abstract Step B (`MilnorAlgDep.StepB.Basic`), and let
`τ = D.τ : K →+* F` be the ring homomorphism of blueprint Proposition 6.9
(`MilnorAlgDep.StepB.Abstract`). Put `δ x = τ x • Δ x`. Then `δ` is a derivation of `K` with values
in `Ω`, where `K` acts on `Ω` through `τ`; so `Δ = τ⁻¹ δ` is a logarithmic derivative. Consequently
`Δ` vanishes on every element which is algebraic over the prime field, and `K` contains two
elements which are algebraically independent over its prime field.

## Main results

* `MilnorAlgDep.StepBData.δ`: the function `δ x = τ x • Δ x`.
* `MilnorAlgDep.StepBData.δ_mul`, `MilnorAlgDep.StepBData.δ_add`: `δ` is a derivation.
* `MilnorAlgDep.StepBData.derivation`: `δ` as a `Derivation (⊥ : Subfield K) K D.Tw`, where
  `D.Tw` is `Ω` with the `K`-module structure through `τ`.
* `MilnorAlgDep.StepBData.Δ_eq_zero_of_isAlgebraic`: `Δ x = 0` for every `x` algebraic over the
  prime field (in every characteristic); `MilnorAlgDep.StepBData.Δ_eq_zero_of_isAlgebraic_rat`
  is the characteristic `0` version with `ℚ`.
* `MilnorAlgDep.StepBData.exists_algebraicIndependent`: **Proposition 3.1 of the notes**, the
  no-go statement: `K` contains two elements algebraically independent over its prime field.

## Implementation notes

The notes deduce `Δ x = 0` for `x` algebraic over `𝔽_p` from a torsion argument. Here the
characteristic `p` case is treated like the characteristic `0` case: the prime field is perfect,
so `x` is separable over it, and a derivation vanishes on separable algebraic elements over a
subfield on which it vanishes. The last step of the notes ("algebraically dependent elements have
linearly dependent differentials") is
`MilnorAlgDep.algebraicIndependent_of_linearIndependent_kaehler_D` applied to the Kähler
differentials of `K` over its prime field, through their universal property. The (general) fact
that the prime field is perfect is `MilnorAlgDep.perfectField_bot`.
-/

@[expose] public section

namespace MilnorAlgDep

open Polynomial

-- TODO(move): a general fact about prime fields.
/-- The prime field of a field is perfect (it is `ℚ` or `𝔽_p`). -/
theorem perfectField_bot (K : Type*) [Field K] : PerfectField (⊥ : Subfield K) := by
  rcases CharP.exists' K with hK | ⟨p, hp, hK⟩
  · have : CharZero (⊥ : Subfield K) :=
      charZero_of_injective_ringHom (f := (Subfield.botEquivRat K).symm.toRingHom)
        (Subfield.botEquivRat K).symm.injective
    infer_instance
  · let := ZMod.algebra K p
    have : Finite (⊥ : Subfield K) :=
      Finite.of_equiv _ (Subfield.botEquivZMod K p).symm.toEquiv
    infer_instance

namespace StepBData

variable {K F Ω : Type*} [Field K] [Field F] [AddCommGroup Ω] [Module F Ω]
variable (D : StepBData K F Ω) {x y : K}

/-! ### The derivation `δ` -/

/-- The function `δ x = τ x • Δ x` of notes Proposition 3.1 (`prop:nogo`); `δ 0 = 0` because
`Δ 0 = 0`. -/
noncomputable def δ (x : K) : Ω := D.τ x • D.Δ x

@[simp]
lemma δ_zero : D.δ 0 = 0 := by
  simp [δ]

@[simp]
lemma δ_one : D.δ 1 = 0 := by
  simp [δ]

/-- `δ x = 0` if and only if `Δ x = 0` (`τ` is injective, and both vanish at `0`). -/
lemma δ_eq_zero_iff : D.δ x = 0 ↔ D.Δ x = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Δ_zero]
  rw [δ, smul_eq_zero, or_iff_right ((map_ne_zero D.τ).2 hx)]

/-- Notes Proposition 3.1 (`prop:nogo`), first identity: the Leibniz rule
`δ (x y) = τ x • δ y + τ y • δ x`. This is the additivity of `Δ`. -/
theorem δ_mul (x y : K) : D.δ (x * y) = D.τ x • D.δ y + D.τ y • D.δ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  simp only [δ, map_mul, D.Δ_mul x y hx hy]
  module

/-- `δ (1 - x) = -δ x`: this is the defining identity `(τ x - 1) • Δ (1 - x) = τ x • Δ x` of `τ`
(blueprint Proposition 6.9). -/
theorem δ_one_sub (x : K) : D.δ (1 - x) = -D.δ x := by
  have h := D.τ_sub_one_smul_Δ_one_sub' x
  simp only [δ, map_sub, map_one]
  rw [← h]
  module

/-- `δ (-x) = -δ x`, from (H0) `Δ (-1) = 0`. -/
theorem δ_neg (x : K) : D.δ (-x) = -D.δ x := by
  simp [δ]

/-- Notes Proposition 3.1 (`prop:nogo`), second identity: `δ` is additive. The proof writes
`x + y = y (1 - (-x / y))`. -/
theorem δ_add (x y : K) : D.δ (x + y) = D.δ x + D.δ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have h1 : D.δ x = D.τ (x / y) • D.δ y + D.τ y • D.δ (x / y) := by
    conv_lhs => rw [← div_mul_cancel₀ x hy]
    exact D.δ_mul _ _
  have h2 : x + y = y * (1 - -(x / y)) := by
    field_simp
    ring
  rw [h2, D.δ_mul, D.δ_one_sub, D.δ_neg, h1]
  simp only [map_sub, map_one, map_neg]
  module

theorem δ_sub (x y : K) : D.δ (x - y) = D.δ x - D.δ y := by
  rw [sub_eq_add_neg, δ_add, δ_neg, ← sub_eq_add_neg]

/-- `δ` as an additive homomorphism. -/
noncomputable def δHom : K →+ Ω where
  toFun := D.δ
  map_zero' := D.δ_zero
  map_add' := D.δ_add

/-! ### The subfield on which `δ` vanishes -/

/-- The elements `x` with `δ x = 0` (equivalently `Δ x = 0`, or `x = 0`) form a subfield. -/
noncomputable def kerδ : Subfield K where
  carrier := {x | D.δ x = 0}
  mul_mem' {a b} ha hb := by
    change D.δ a = 0 at ha
    change D.δ b = 0 at hb
    change D.δ (a * b) = 0
    rw [δ_mul, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := D.δ_one
  add_mem' {a b} ha hb := by
    change D.δ a = 0 at ha
    change D.δ b = 0 at hb
    change D.δ (a + b) = 0
    rw [δ_add, ha, hb, add_zero]
  zero_mem' := D.δ_zero
  neg_mem' {a} ha := by
    change D.δ a = 0 at ha
    change D.δ (-a) = 0
    rw [δ_neg, ha, neg_zero]
  inv_mem' a ha := by
    change D.δ a = 0 at ha
    change D.δ a⁻¹ = 0
    rcases eq_or_ne a 0 with rfl | ha0
    · simp
    have h := D.δ_mul a a⁻¹
    rw [mul_inv_cancel₀ ha0, δ_one, ha, smul_zero, add_zero, eq_comm, smul_eq_zero] at h
    exact h.resolve_left ((map_ne_zero D.τ).2 ha0)

lemma mem_kerδ : x ∈ D.kerδ ↔ D.δ x = 0 := Iff.rfl

lemma mem_kerδ_iff_Δ : x ∈ D.kerδ ↔ D.Δ x = 0 := D.δ_eq_zero_iff

/-- `δ` vanishes on the prime field. -/
lemma δ_eq_zero_of_mem_bot (hx : x ∈ (⊥ : Subfield K)) : D.δ x = 0 :=
  bot_le (a := D.kerδ) hx

/-- Notes Proposition 3.1 (`prop:nogo`): `δ` vanishes on the image of `ℤ`. -/
lemma δ_intCast (n : ℤ) : D.δ n = 0 :=
  intCast_mem D.kerδ n

/-- `Δ n = 0` for every integer `n`. -/
lemma Δ_intCast (n : ℤ) : D.Δ n = 0 :=
  D.δ_eq_zero_iff.1 (D.δ_intCast n)

/-! ### `δ` as a derivation -/

/-- `Ω` regarded as a `K`-module through `τ` (so that `δ` is a derivation with values in it). -/
@[nolint unusedArguments]
def Tw (_D : StepBData K F Ω) : Type _ := Ω

instance : AddCommGroup D.Tw := inferInstanceAs (AddCommGroup Ω)

noncomputable instance : Module K D.Tw := Module.compHom Ω D.τ

/-- The identity map from `Ω` to `D.Tw`. -/
def toTw : Ω ≃+ D.Tw := AddEquiv.refl Ω

lemma smul_toTw (c : K) (v : Ω) : c • D.toTw v = D.toTw (D.τ c • v) := rfl

/-- `δ` as a derivation of `K` over any subfield `l` on which it vanishes, with values in `Ω`
regarded as a `K`-module through `τ`. -/
noncomputable def derivationOf (l : Subfield K) (hl : l ≤ D.kerδ) : Derivation l K D.Tw :=
  Derivation.mk'
    { toFun := fun x ↦ D.toTw (D.δ x)
      map_add' := fun x y ↦ by simp [δ_add]
      map_smul' := fun c x ↦ by
        change D.toTw (D.δ ((c : K) * x)) = (c : K) • D.toTw (D.δ x)
        rw [δ_mul, (D.mem_kerδ).1 (hl c.property), smul_zero, add_zero, smul_toTw] }
    (fun x y ↦ by
      change D.toTw (D.δ (x * y)) = x • D.toTw (D.δ y) + y • D.toTw (D.δ x)
      rw [smul_toTw, smul_toTw, δ_mul, map_add])

lemma derivationOf_apply (l : Subfield K) (hl : l ≤ D.kerδ) (x : K) :
    D.derivationOf l hl x = D.toTw (D.δ x) := rfl

/-- Notes Proposition 3.1 (`prop:nogo`): `δ` is a derivation of `K` (over its prime field) with
values in `Ω`, regarded as a `K`-module through `τ`. Thus `Δ = τ⁻¹ δ` is the logarithmic
derivative of a derivation. -/
noncomputable def derivation : Derivation (⊥ : Subfield K) K D.Tw :=
  D.derivationOf ⊥ bot_le

lemma derivation_apply (x : K) : D.derivation x = D.toTw (D.δ x) := rfl

/-! ### Vanishing on algebraic elements -/

/-- A derivation vanishes on separable algebraic elements: if `δ` vanishes on a subfield `l`, it
vanishes on every element which is separable over `l`. -/
theorem δ_eq_zero_of_isSeparable (l : Subfield K) (hl : l ≤ D.kerδ) (hx : IsSeparable l x) :
    D.δ x = 0 := by
  have h := (D.derivationOf l hl).map_aeval (minpoly l x) x
  rw [minpoly.aeval, map_zero, eq_comm, smul_eq_zero] at h
  have := h.resolve_left (hx.aeval_derivative_ne_zero (minpoly.aeval l x))
  rwa [derivationOf_apply, AddEquiv.map_eq_zero_iff] at this

/-- Notes Proposition 3.1 (`prop:nogo`): `Δ x = 0` for every `x` which is algebraic over the prime
field, in every characteristic. -/
theorem Δ_eq_zero_of_isAlgebraic (hx : IsAlgebraic (⊥ : Subfield K) x) : D.Δ x = 0 := by
  have := perfectField_bot K
  exact D.δ_eq_zero_iff.1 <|
    D.δ_eq_zero_of_isSeparable ⊥ bot_le
      (PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral))

/-- Notes Proposition 3.1 (`prop:nogo`) in characteristic `0`: `Δ x = 0` for every `x` which is
algebraic over `ℚ`. -/
theorem Δ_eq_zero_of_isAlgebraic_rat [CharZero K] (hx : IsAlgebraic ℚ x) : D.Δ x = 0 :=
  D.Δ_eq_zero_of_isAlgebraic (hx.tower_top _)

/-! ### The no-go statement -/

variable {D}

/-- If `Δ x, Δ y` are linearly independent over `F`, then `δ x, δ y` are linearly independent
over `K` in `D.Tw`. -/
lemma Transverse.linearIndependent_toTw_δ (h : D.Transverse x y) :
    LinearIndependent K ![D.toTw (D.δ x), D.toTw (D.δ y)] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [smul_toTw, smul_toTw, ← map_add, AddEquiv.map_eq_zero_iff, δ, δ, smul_smul,
    smul_smul] at hab
  obtain ⟨ha, hb⟩ := h.smul_add_smul_eq_zero hab
  have hx := (map_ne_zero D.τ).2 (D.ne_zero_of_Δ_ne_zero h.Δ_ne_zero_left)
  have hy := (map_ne_zero D.τ).2 (D.ne_zero_of_Δ_ne_zero h.Δ_ne_zero_right)
  exact ⟨(map_eq_zero D.τ).1 ((mul_eq_zero.1 ha).resolve_right hx),
    (map_eq_zero D.τ).1 ((mul_eq_zero.1 hb).resolve_right hy)⟩

/-- Transverse elements (`Δ x, Δ y` linearly independent over `F`) are algebraically independent
over the prime field: algebraically dependent elements have linearly dependent differentials. -/
theorem Transverse.algebraicIndependent (h : D.Transverse x y) :
    AlgebraicIndependent (⊥ : Subfield K) ![x, y] := by
  have := perfectField_bot K
  apply algebraicIndependent_of_linearIndependent_kaehler_D
  set φ := D.derivation.liftKaehlerDifferential
  apply LinearIndependent.of_comp φ
  convert h.linearIndependent_toTw_δ using 1
  ext i
  fin_cases i <;> simp [φ, derivation_apply]

variable (D) in
include D in
/-- **Notes Proposition 3.1** (`prop:nogo`, Step B forces a derivation; no-go statement): if
`Δ : Kˣ → Ω` satisfies the hypotheses (H0)–(H3) of abstract Step B, then `K` contains two elements
which are algebraically independent over its prime field. So any proof which passes through
Step B needs absolute transcendence degree at least `2`, in every characteristic. -/
theorem exists_algebraicIndependent :
    ∃ x y : K, AlgebraicIndependent (⊥ : Subfield K) ![x, y] := by
  obtain ⟨x, y, h⟩ := D.exists_transverse
  exact ⟨x, y, h.algebraicIndependent⟩

end StepBData

end MilnorAlgDep
