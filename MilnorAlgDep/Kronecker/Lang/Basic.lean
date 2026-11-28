module

public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Lang's theorem: basic notions

Part of the formal proof of Lang's theorem on torsion points of curves in `𝔾_m²`
(`Lang/Main.lean`); see `MilnorAlgDep/Kronecker/Lang/README.md` for the plan.

Bivariate polynomials are `MvPolynomial (Fin 2) Ω`; points of the torus `(Ω^×)²` are maps
`t : Fin 2 → Ωˣ`, which form a commutative group, so that torsion points, orders and powers are
those of this group.

* `ev t P`: the value of `P` at the torus point `t`.
* `torsionZeros P`: the torsion points of the torus at which `P` vanishes.
* `weight g m = g₀^{m₀} g₁^{m₁}`: the character of the torus given by the exponent `m`.
* `scale g`: the substitution `X_i ↦ g_i X_i`, an algebra automorphism of `Ω[X, Y]`, with
  `ev t (scale g P) = ev (g * t) P` and `(scale g P).coeff m = weight g m * P.coeff m`.
* `torsFinset N`: the finite set of torus points `g` with `g ^ N = 1`.
* `det3`, `SupportCollinear`: collinearity of the exponents of a polynomial.
* `binomial a b ε`: a polynomial whose zeros in the torus are the points with `x^a y^b = ε`.
-/

@[expose] public section

namespace MilnorAlgDep.Lang

open MvPolynomial

variable {Ω : Type*} [Field Ω]

/-- The value of a bivariate polynomial at a point of the torus `(Ω^×)²`. -/
noncomputable def ev (t : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) : Ω :=
  eval (fun i ↦ (t i : Ω)) P

/-- The torsion points of the torus `(Ω^×)²` at which `P` vanishes. -/
def torsionZeros (P : MvPolynomial (Fin 2) Ω) : Set (Fin 2 → Ωˣ) :=
  {t | IsOfFinOrder t ∧ ev t P = 0}

/-- The character `t ↦ t^m = t₀^{m₀} t₁^{m₁}` of the torus. -/
def weight (g : Fin 2 → Ωˣ) (m : Fin 2 →₀ ℕ) : Ωˣ :=
  g 0 ^ m 0 * g 1 ^ m 1

/-- The substitution `X_i ↦ g_i X_i` by a point `g` of the torus. -/
noncomputable def scale (g : Fin 2 → Ωˣ) :
    MvPolynomial (Fin 2) Ω ≃ₐ[Ω] MvPolynomial (Fin 2) Ω :=
  AlgEquiv.ofAlgHom (aeval fun i ↦ C (g i : Ω) * X i)
    (aeval fun i ↦ C (((g i)⁻¹ : Ωˣ) : Ω) * X i)
    (by
      ext i : 1
      simp [← mul_assoc, ← C_mul])
    (by
      ext i : 1
      simp [← mul_assoc, ← C_mul])

theorem scale_apply (g : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) :
    scale g P = aeval (fun i ↦ C (g i : Ω) * X i) P :=
  rfl

@[simp]
theorem scale_X (g : Fin 2 → Ωˣ) (i : Fin 2) : scale g (X i) = C (g i : Ω) * X i := by
  simp [scale_apply]

@[simp]
theorem scale_C (g : Fin 2 → Ωˣ) (c : Ω) : scale g (C c) = C c := by
  simp [scale_apply]

theorem eval_scale (g : Fin 2 → Ωˣ) (x : Fin 2 → Ω) (P : MvPolynomial (Fin 2) Ω) :
    eval x (scale g P) = eval (fun i ↦ (g i : Ω) * x i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem ev_scale (g t : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) :
    ev t (scale g P) = ev (g * t) P := by
  simp [ev, eval_scale]

theorem scale_monomial (g : Fin 2 → Ωˣ) (m : Fin 2 →₀ ℕ) (c : Ω) :
    scale g (monomial m c) = monomial m ((weight g m : Ω) * c) := by
  have hm : monomial m (1 : Ω) = X 0 ^ m 0 * X 1 ^ m 1 := by
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  rw [← mul_one c, ← smul_eq_mul, ← smul_monomial, map_smul, hm, map_mul, map_pow, map_pow,
    scale_X, scale_X, mul_pow, mul_pow, mul_mul_mul_comm, ← map_pow, ← map_pow, ← map_mul, ← hm,
    smul_eq_mul, C_mul_monomial, weight, smul_monomial, smul_eq_mul, mul_one, mul_comm c]
  simp

theorem coeff_scale (g : Fin 2 → Ωˣ) (m : Fin 2 →₀ ℕ) (P : MvPolynomial (Fin 2) Ω) :
    (scale g P).coeff m = (weight g m : Ω) * P.coeff m := by
  induction P using MvPolynomial.induction_on' with
  | monomial m' c =>
    rw [scale_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero]
  | add p q hp hq => simp [hp, hq, mul_add]

theorem scale_mul (g h : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) :
    scale (g * h) P = scale g (scale h P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, mul_comm, mul_left_comm]

@[simp]
theorem scale_one (P : MvPolynomial (Fin 2) Ω) : scale 1 P = P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem scale_inv_scale (g : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) :
    scale g⁻¹ (scale g P) = P := by
  rw [← scale_mul, inv_mul_cancel, scale_one]

theorem support_scale (g : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) :
    (scale g P).support = P.support := by
  ext m
  simp [mem_support_iff, coeff_scale]

theorem totalDegree_scale (g : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) :
    (scale g P).totalDegree = P.totalDegree := by
  simp [totalDegree, support_scale]

theorem irreducible_scale_iff (g : Fin 2 → Ωˣ) {P : MvPolynomial (Fin 2) Ω} :
    Irreducible (scale g P) ↔ Irreducible P :=
  MulEquiv.irreducible_iff (scale g).toMulEquiv

theorem ev_expand (N : ℕ) (t : Fin 2 → Ωˣ) (P : MvPolynomial (Fin 2) Ω) :
    ev t (expand N P) = ev (t ^ N) P := by
  simp only [ev]
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem finite_rootsOfUnity (N : ℕ) [NeZero N] : (rootsOfUnity N Ω : Set Ωˣ).Finite := by
  have : Finite (rootsOfUnity N Ω) := inferInstance
  exact this

theorem scale_expand {N : ℕ} {g : Fin 2 → Ωˣ} (hg : g ^ N = 1) (P : MvPolynomial (Fin 2) Ω) :
    scale g (expand N P) = expand N P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    have hgi : (g i : Ω) ^ N = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← Pi.pow_apply, hg, Pi.one_apply, Units.val_one]
    simp [hp, mul_pow, ← C_pow, hgi]

theorem ev_mul_eq_zero_of_dvd {P Q : MvPolynomial (Fin 2) Ω} (h : P ∣ Q) {t : Fin 2 → Ωˣ}
    (ht : ev t P = 0) : ev t Q = 0 := by
  obtain ⟨c, rfl⟩ := h
  simp only [ev] at ht ⊢
  rw [map_mul, ht, zero_mul]

theorem totalDegree_pos_of_irreducible {P : MvPolynomial (Fin 2) Ω} (hP : Irreducible P) :
    0 < P.totalDegree := by
  rw [Nat.pos_iff_ne_zero]
  intro h
  rw [totalDegree_eq_zero_iff_eq_C] at h
  apply hP.not_isUnit
  rw [h]
  apply IsUnit.map C
  rw [isUnit_iff_ne_zero]
  intro h0
  rw [h0, C_0] at h
  exact hP.ne_zero h

/-- The `N`-th roots of unity in `Ωˣ`, as a finite set. -/
noncomputable def rootsFinset (N : ℕ) [NeZero N] : Finset Ωˣ :=
  (finite_rootsOfUnity N).toFinset

theorem card_rootsFinset (N : ℕ) [NeZero N] :
    (rootsFinset (Ω := Ω) N).card = Nat.card (rootsOfUnity N Ω) :=
  (Nat.card_eq_card_finite_toFinset (finite_rootsOfUnity N)).symm

/-- The torus points `g` with `g ^ N = 1`, as a finite set. -/
noncomputable def torsFinset (N : ℕ) [NeZero N] : Finset (Fin 2 → Ωˣ) :=
  Fintype.piFinset fun _ ↦ rootsFinset N

theorem mem_torsFinset {N : ℕ} [NeZero N] {g : Fin 2 → Ωˣ} :
    g ∈ torsFinset N ↔ g ^ N = 1 := by
  simp [torsFinset, rootsFinset, funext_iff]

theorem card_torsFinset_le (N : ℕ) [NeZero N] : (torsFinset (Ω := Ω) N).card ≤ N ^ 2 := by
  rw [torsFinset, Fintype.card_piFinset, Fin.prod_univ_two, card_rootsFinset, sq]
  exact Nat.mul_le_mul (card_rootsOfUnity Ω N) (card_rootsOfUnity Ω N)

theorem card_torsFinset [IsAlgClosed Ω] [CharZero Ω] (N : ℕ) [NeZero N] :
    (torsFinset (Ω := Ω) N).card = N ^ 2 := by
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω N
  rw [torsFinset, Fintype.card_piFinset, Fin.prod_univ_two, card_rootsFinset,
    hζ.card_rootsOfUnity, sq]

/-- Twice the signed area of the triangle with vertices `m₀, m₁, m₂ ∈ ℕ²`. -/
def det3 (m₀ m₁ m₂ : Fin 2 →₀ ℕ) : ℤ :=
  ((m₁ 0 : ℤ) - m₀ 0) * ((m₂ 1 : ℤ) - m₀ 1) - ((m₁ 1 : ℤ) - m₀ 1) * ((m₂ 0 : ℤ) - m₀ 0)

/-- The exponents of the monomials of `P` lie on a line. -/
def SupportCollinear (P : MvPolynomial (Fin 2) Ω) : Prop :=
  ∀ m₀ ∈ P.support, ∀ m₁ ∈ P.support, ∀ m₂ ∈ P.support, det3 m₀ m₁ m₂ = 0

/-- The polynomial `X^{a⁺} Y^{b⁺} - ε X^{a⁻} Y^{b⁻}`, whose zeros in the torus are the points
with `x^a y^b = ε`. -/
noncomputable def binomial (a b : ℤ) (ε : Ω) : MvPolynomial (Fin 2) Ω :=
  X 0 ^ a.toNat * X 1 ^ b.toNat - C ε * (X 0 ^ (-a).toNat * X 1 ^ (-b).toNat)

theorem ev_binomial_eq_zero_iff (a b : ℤ) (ε : Ω) (t : Fin 2 → Ωˣ) :
    ev t (binomial a b ε) = 0 ↔ (t 0 : Ω) ^ a * (t 1 : Ω) ^ b = ε := by
  have key : ∀ (u : Ωˣ) (a : ℤ), (u : Ω) ^ a = (u : Ω) ^ a.toNat / (u : Ω) ^ (-a).toNat := by
    intro u a
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ u.ne_zero, Int.toNat_sub_toNat_neg]
  have h0 : ((t 0 : Ω) ^ (-a).toNat * (t 1 : Ω) ^ (-b).toNat) ≠ 0 := by simp
  simp only [ev, binomial, map_sub, map_mul, map_pow, eval_X, eval_C, sub_eq_zero, key (t 0) a,
    key (t 1) b, div_mul_div_comm, div_eq_iff h0]

end MilnorAlgDep.Lang
