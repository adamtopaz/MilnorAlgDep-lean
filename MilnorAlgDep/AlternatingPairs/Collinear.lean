module

public import MilnorAlgDep.AlternatingPairs.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Collinearity and additive coordinates

This file belongs to the port of the alternating pair theorem (A. Topaz, *Algebraic dependence
and Milnor K-theory*, arXiv:2211.14665, Theorem 3.1), **not** to the blueprint. It formalizes
layer (B) of the proof, valid for every coefficient field `Λ`: the normalization of the proof of
the Key Claim in A. Topaz, *Commuting-liftable subgroups of Galois groups II*, arXiv:1208.0583,
§11 (proof of Claim 11.2 for `n = 1`, steps (1)–(5)), in the form of the Lean 3 files
`src/bridge.lean` and `src/main_induction_step.lean` of `adamtopaz/lean-acl-pairs`.

Let `ψ : K → Λ²` be multiplicative on `Kˣ`, with `ψ 0 = 0`, `ψ (-1) = 0`, and `ψ z`, `ψ (1 - z)`
linearly dependent for `z ≠ 0, 1` (`CollinearData`). With `Φ t = (1, ψ t) ∈ Λ³`, the points
`Φ x`, `Φ y`, `Φ (x + y)` are collinear (`CollinearData.det3_Φ_add`). Suppose `u, v` are
normalized: `ψ u = (1,0)`, `ψ v = (0,1)`, `ψ (1+u) = (A,0)`, `ψ (1+v) = (0,B)`, `A, B ∉ {0,1}`
(`Normalized`). For `(a, b, c) ∈ ℤ³` put `t(a,b,c) = a + b u + c v` and

  `N(a,b,c) = (a(1-A)(1-B) + bA(1-B) + cB(1-A), bA(1-B), cB(1-A))`;

`Q(a,b,c)` says that `Φ (t(a,b,c))` is a multiple of `N(a,b,c)`. (In the coordinates of
1208.0583, `Ψ′(a + b x + c y) = (b - a + c : b : c)`.) The main result is
`Normalized.Q_of_ne_zero`: `Q(a, b, 0)` holds whenever `b ≠ 0` and `a ≠ 0` in `Λ`.

The projective geometry of the Lean 3 proof (nine "configurations", each an instance of "two
distinct lines meet in one point") is replaced by explicit `3 × 3` determinants and one step
lemma, `Normalized.Q_step`: if `Q(X), Q(Y), Q(Z), Q(X + Y - Z)` and `det(X, Y, Z) ≠ 0` in `Λ`,
then `Q(X + Y)`.

## Main results

* `MilnorAlgDep.AlternatingPairs.CollinearData.det3_Φ_add`: collinearity.
* `MilnorAlgDep.AlternatingPairs.CollinearData.rep_add`: the intersection step.
* `MilnorAlgDep.AlternatingPairs.Normalized.Q_of_ne_zero`: additive coordinates along
  `ℤ + ℤ u` (1208.0583, §11, steps (3)–(5); Lean 3 `setup.map_to_frac_horizontal`,
  `setup.main_theorem`).
-/

@[expose] public section

namespace MilnorAlgDep.AlternatingPairs

variable {K Λ : Type*} [Field K] [Field Λ]

/-- The determinant of three vectors of `Λ³` (rows). -/
def det3 (p q r : Fin 3 → Λ) : Λ :=
  p 0 * (q 1 * r 2 - q 2 * r 1) - p 1 * (q 0 * r 2 - q 2 * r 0) + p 2 * (q 0 * r 1 - q 1 * r 0)

/-- The data of the collinearity argument: `ψ : K → Λ²`, multiplicative on `Kˣ`, with
`ψ 0 = 0`, `ψ (-1) = 0`, and `ψ z`, `ψ (1 - z)` linearly dependent for `z ≠ 0, 1`. -/
structure CollinearData (K Λ : Type*) [Field K] [Field Λ] where
  /-- The map `K → Λ²`. -/
  ψ : K → Λ × Λ
  map_zero : ψ 0 = 0
  map_mul : ∀ x y : K, x ≠ 0 → y ≠ 0 → ψ (x * y) = ψ x + ψ y
  map_neg_one : ψ (-1) = 0
  det_eq_zero : ∀ z : K, z ≠ 0 → z ≠ 1 → (ψ z).1 * (ψ (1 - z)).2 = (ψ z).2 * (ψ (1 - z)).1

namespace CollinearData

variable (d : CollinearData K Λ) {x y z w : K} {X Y Z W : Fin 3 → Λ}

lemma map_one : d.ψ 1 = 0 := by
  have := d.map_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  simpa using this

lemma map_neg (x : K) : d.ψ (-x) = d.ψ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [neg_zero]
  rw [← neg_one_mul, d.map_mul _ _ (neg_ne_zero.2 one_ne_zero) hx, d.map_neg_one, zero_add]

lemma map_div (hx : x ≠ 0) (hy : y ≠ 0) : d.ψ (y / x) = d.ψ y - d.ψ x := by
  have := d.map_mul (y / x) x (div_ne_zero hy hx) hx
  rw [div_mul_cancel₀ y hx] at this
  rw [this]
  abel

/-- Homogeneous coordinates `(1 : ψ t)` of the point attached to `t ∈ K`. -/
def Φ (t : K) : Fin 3 → Λ := ![1, (d.ψ t).1, (d.ψ t).2]

@[simp] lemma Φ_zero_apply (t : K) : d.Φ t 0 = 1 := rfl

lemma det3_self_left (p q : Fin 3 → Λ) : det3 p p q = 0 := by
  simp only [det3]; ring

lemma det3_self_right (p q : Fin 3 → Λ) : det3 p q q = 0 := by
  simp only [det3]; ring

lemma det3_self_mid (p q : Fin 3 → Λ) : det3 p q p = 0 := by
  simp only [det3]; ring

/-- Collinearity: `Φ x`, `Φ y`, `Φ (x + y)` are linearly dependent for all `x, y ∈ K`
(Lean 3 `bridge.setup.φ_dependent_pos`). -/
theorem det3_Φ_add (x y : K) : det3 (d.Φ x) (d.Φ y) (d.Φ (x + y)) = 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_add]; exact det3_self_right _ _
  rcases eq_or_ne y 0 with rfl | hy
  · rw [add_zero]; exact det3_self_mid _ _
  rcases eq_or_ne (x + y) 0 with hxy | hxy
  · have : y = -x := by linear_combination hxy
    rw [hxy, this, Φ, Φ, d.map_neg]
    exact det3_self_left _ _
  have hz0 : -(y / x) ≠ 0 := neg_ne_zero.2 (div_ne_zero hy hx)
  have hz1 : -(y / x) ≠ 1 := by
    intro h
    apply hxy
    field_simp at h
    linear_combination -h
  have h := d.det_eq_zero _ hz0 hz1
  have e1 : d.ψ (-(y / x)) = d.ψ y - d.ψ x := by rw [d.map_neg, d.map_div hx hy]
  have e2 : d.ψ (1 - -(y / x)) = d.ψ (x + y) - d.ψ x := by
    rw [show 1 - -(y / x) = (x + y) / x by field_simp; ring, d.map_div hx hxy]
  rw [e1, e2] at h
  simp only [Prod.fst_sub, Prod.snd_sub] at h
  simp only [det3, Φ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  linear_combination h

/-- `Rep t X`: the point `Φ t` is the class of `X` (as `Φ t ≠ 0`, the scalar is non-zero). -/
def Rep (t : K) (X : Fin 3 → Λ) : Prop := ∃ α : Λ, d.Φ t = α • X

lemma Rep.smul_ne_zero {t : K} {α : Λ} (h : d.Φ t = α • X) : α ≠ 0 := by
  rintro rfl
  have := congrFun h 0
  simp at this

lemma det3_smul (α β : Λ) (p q r : Fin 3 → Λ) : det3 (α • p) (β • q) r = α * β * det3 p q r := by
  simp only [det3, Pi.smul_apply, smul_eq_mul]; ring

/-- The intersection step: if `Φ (x + y)` lies on the line through `Φ x = [X]`, `Φ y = [Y]` and
on the line through `Φ z = [Z]`, `Φ w = [W]`, with `z + w = x + y`, `Z + W = X + Y` and
`det(X, Y, Z) ≠ 0`, then `Φ (x + y) = [X + Y]`. -/
theorem rep_add (hx : d.Rep x X) (hy : d.Rep y Y) (hz : d.Rep z Z) (hw : d.Rep w W)
    (hs : x + y = z + w) (hXY : X + Y = Z + W) (hD : det3 X Y Z ≠ 0) :
    d.Rep (x + y) (X + Y) := by
  obtain ⟨α, hα⟩ := hx
  obtain ⟨β, hβ⟩ := hy
  obtain ⟨γ, hγ⟩ := hz
  obtain ⟨δ, hδ⟩ := hw
  set P := d.Φ (x + y) with hP
  have h1 : det3 X Y P = 0 := by
    have := d.det3_Φ_add x y
    rw [hα, hβ, det3_smul] at this
    exact (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero (Rep.smul_ne_zero d hα) (Rep.smul_ne_zero d hβ))
  have h2 : det3 Z W P = 0 := by
    have := d.det3_Φ_add z w
    rw [hγ, hδ, det3_smul, ← hs] at this
    exact (mul_eq_zero.1 this).resolve_left
      (mul_ne_zero (Rep.smul_ne_zero d hγ) (Rep.smul_ne_zero d hδ))
  have hW : W = X + Y - Z := by rw [hXY]; abel
  rw [hW] at h2
  have key : det3 X Y Z • P = det3 P Y Z • (X + Y) := by
    ext i
    fin_cases i
    · simp only [det3, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.zero_eta,
        Fin.isValue] at h1 h2 ⊢
      linear_combination (Y 0) * h2 + (Z 0) * h1
    · simp only [det3, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Fin.mk_one,
        Fin.isValue] at h1 h2 ⊢
      linear_combination (Y 1) * h2 + (Z 1) * h1
    · simp only [det3, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul,
        Fin.reduceFinMk, Fin.isValue] at h1 h2 ⊢
      linear_combination (Y 2) * h2 + (Z 2) * h1
  refine ⟨det3 P Y Z / det3 X Y Z, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← key, smul_smul, inv_mul_cancel₀ hD, one_smul]

end CollinearData

/-- Normalized data for the proof of the Key Claim (1208.0583, §11): two elements `u, v` with
`ψ u = (1,0)`, `ψ v = (0,1)`, `ψ (1+u) = (A,0)`, `ψ (1+v) = (0,B)` and `A, B ∉ {0, 1}`. -/
structure Normalized (d : CollinearData K Λ) where
  /-- The first non-rigid element. -/
  u : K
  /-- The second non-rigid element. -/
  v : K
  /-- `ψ (1 + u) = A ψ u`. -/
  A : Λ
  /-- `ψ (1 + v) = B ψ v`. -/
  B : Λ
  map_u : d.ψ u = (1, 0)
  map_v : d.ψ v = (0, 1)
  map_one_add_u : d.ψ (1 + u) = (A, 0)
  map_one_add_v : d.ψ (1 + v) = (0, B)
  A_ne_zero : A ≠ 0
  A_ne_one : A ≠ 1
  B_ne_zero : B ≠ 0
  B_ne_one : B ≠ 1

namespace Normalized

variable {d : CollinearData K Λ} (n : Normalized d)

/-- The element `a + b u + c v` of `K`. -/
def t (a b c : ℤ) : K := a + b * n.u + c * n.v

/-- The homogeneous coordinates `N(a,b,c)` predicted for `Φ (a + b u + c v)`. -/
def N (a b c : ℤ) : Fin 3 → Λ :=
  ![a * (1 - n.A) * (1 - n.B) + b * n.A * (1 - n.B) + c * n.B * (1 - n.A), b * n.A * (1 - n.B),
    c * n.B * (1 - n.A)]

/-- `Q(a,b,c)`: `Φ (a + b u + c v)` is the point `[N(a,b,c)]`. -/
def Q (a b c : ℤ) : Prop := d.Rep (n.t a b c) (n.N a b c)

lemma one_sub_A_ne_zero : 1 - n.A ≠ 0 := sub_ne_zero.2 n.A_ne_one.symm

lemma one_sub_B_ne_zero : 1 - n.B ≠ 0 := sub_ne_zero.2 n.B_ne_one.symm

lemma Q_100 : n.Q 1 0 0 := by
  have hA := n.one_sub_A_ne_zero
  have hB := n.one_sub_B_ne_zero
  refine ⟨((1 - n.A) * (1 - n.B))⁻¹, ?_⟩
  have ht : n.t 1 0 0 = 1 := by simp [t]
  rw [ht]
  ext i
  fin_cases i <;> simp [CollinearData.Φ, N, d.map_one]
  field_simp

lemma Q_010 : n.Q 0 1 0 := by
  have hB := n.one_sub_B_ne_zero
  have hA := n.A_ne_zero
  refine ⟨(n.A * (1 - n.B))⁻¹, ?_⟩
  have ht : n.t 0 1 0 = n.u := by simp [t]
  rw [ht]
  ext i
  fin_cases i <;> simp [CollinearData.Φ, N, n.map_u]
  all_goals field_simp

lemma Q_001 : n.Q 0 0 1 := by
  have hA := n.one_sub_A_ne_zero
  have hB := n.B_ne_zero
  refine ⟨(n.B * (1 - n.A))⁻¹, ?_⟩
  have ht : n.t 0 0 1 = n.v := by simp [t]
  rw [ht]
  ext i
  fin_cases i <;> simp [CollinearData.Φ, N, n.map_v]
  all_goals field_simp

lemma Q_110 : n.Q 1 1 0 := by
  have hB := n.one_sub_B_ne_zero
  refine ⟨(1 - n.B)⁻¹, ?_⟩
  have ht : n.t 1 1 0 = 1 + n.u := by simp [t]
  rw [ht]
  ext i
  fin_cases i <;> simp [CollinearData.Φ, N, n.map_one_add_u]
  all_goals field_simp
  ring

lemma Q_101 : n.Q 1 0 1 := by
  have hA := n.one_sub_A_ne_zero
  refine ⟨(1 - n.A)⁻¹, ?_⟩
  have ht : n.t 1 0 1 = 1 + n.v := by simp [t]
  rw [ht]
  ext i
  fin_cases i <;> simp [CollinearData.Φ, N, n.map_one_add_v]
  all_goals field_simp
  ring

lemma Q_neg {a b c : ℤ} (h : n.Q a b c) : n.Q (-a) (-b) (-c) := by
  obtain ⟨α, hα⟩ := h
  refine ⟨-α, ?_⟩
  have ht : n.t (-a) (-b) (-c) = -n.t a b c := by simp only [t]; push_cast; ring
  rw [ht, CollinearData.Φ, d.map_neg, ← CollinearData.Φ, hα]
  ext i
  fin_cases i <;> simp [N]
  ring

lemma Q_neg_iff {a b c : ℤ} : n.Q (-a) (-b) (-c) ↔ n.Q a b c :=
  ⟨fun h ↦ by simpa using n.Q_neg h, n.Q_neg⟩

/-- **The step lemma.** If `Q` holds at `X = (a₁,b₁,c₁)`, `Y = (a₂,b₂,c₂)`, `Z = (a₃,b₃,c₃)` and
`W = (a₄,b₄,c₄)` with `Z + W = X + Y`, and `det(X, Y, Z) ≠ 0` in `Λ`, then `Q` holds at
`X + Y`. -/
theorem Q_step {a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ a₄ b₄ c₄ a b c D : ℤ}
    (h₁ : n.Q a₁ b₁ c₁) (h₂ : n.Q a₂ b₂ c₂) (h₃ : n.Q a₃ b₃ c₃) (h₄ : n.Q a₄ b₄ c₄)
    (ha : a = a₁ + a₂) (hb : b = b₁ + b₂) (hc : c = c₁ + c₂)
    (ha' : a₃ + a₄ = a₁ + a₂) (hb' : b₃ + b₄ = b₁ + b₂) (hc' : c₃ + c₄ = c₁ + c₂)
    (hD : a₁ * (b₂ * c₃ - c₂ * b₃) - b₁ * (a₂ * c₃ - c₂ * a₃) + c₁ * (a₂ * b₃ - b₂ * a₃) = D)
    (hD0 : (D : Λ) ≠ 0) : n.Q a b c := by
  subst ha hb hc
  have haK : ((a₃ : ℤ) : K) + a₄ = a₁ + a₂ := by
    have := congrArg (Int.cast : ℤ → K) ha'
    push_cast at this
    exact this
  have hbK : ((b₃ : ℤ) : K) + b₄ = b₁ + b₂ := by
    have := congrArg (Int.cast : ℤ → K) hb'
    push_cast at this
    exact this
  have hcK : ((c₃ : ℤ) : K) + c₄ = c₁ + c₂ := by
    have := congrArg (Int.cast : ℤ → K) hc'
    push_cast at this
    exact this
  have haΛ : ((a₃ : ℤ) : Λ) + a₄ = a₁ + a₂ := by
    have := congrArg (Int.cast : ℤ → Λ) ha'
    push_cast at this
    exact this
  have hbΛ : ((b₃ : ℤ) : Λ) + b₄ = b₁ + b₂ := by
    have := congrArg (Int.cast : ℤ → Λ) hb'
    push_cast at this
    exact this
  have hcΛ : ((c₃ : ℤ) : Λ) + c₄ = c₁ + c₂ := by
    have := congrArg (Int.cast : ℤ → Λ) hc'
    push_cast at this
    exact this
  have hDΛ : ((a₁ : ℤ) : Λ) * (b₂ * c₃ - c₂ * b₃) - b₁ * (a₂ * c₃ - c₂ * a₃) +
      c₁ * (a₂ * b₃ - b₂ * a₃) = D := by
    have := congrArg (Int.cast : ℤ → Λ) hD
    push_cast at this
    exact this
  have hs : n.t a₁ b₁ c₁ + n.t a₂ b₂ c₂ = n.t a₃ b₃ c₃ + n.t a₄ b₄ c₄ := by
    simp only [t]
    linear_combination -haK - n.u * hbK - n.v * hcK
  have hXY : n.N a₁ b₁ c₁ + n.N a₂ b₂ c₂ = n.N a₃ b₃ c₃ + n.N a₄ b₄ c₄ := by
    ext i
    fin_cases i
    · simp [N]
      linear_combination -(1 - n.A) * (1 - n.B) * haΛ - n.A * (1 - n.B) * hbΛ -
        n.B * (1 - n.A) * hcΛ
    · simp [N]
      linear_combination -n.A * (1 - n.B) * hbΛ
    · simp [N]
      linear_combination -n.B * (1 - n.A) * hcΛ
  have hdet : det3 (n.N a₁ b₁ c₁) (n.N a₂ b₂ c₂) (n.N a₃ b₃ c₃) ≠ 0 := by
    have e : det3 (n.N a₁ b₁ c₁) (n.N a₂ b₂ c₂) (n.N a₃ b₃ c₃) =
        (1 - n.A) * (1 - n.B) * (n.A * (1 - n.B)) * (n.B * (1 - n.A)) * D := by
      simp only [det3, N, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      rw [← hDΛ]
      ring
    rw [e]
    have hA := n.one_sub_A_ne_zero
    have hB := n.one_sub_B_ne_zero
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA hB)
      (mul_ne_zero n.A_ne_zero hB)) (mul_ne_zero n.B_ne_zero hA)) hD0
  have := d.rep_add h₁ h₂ h₃ h₄ hs hXY hdet
  have ht : n.t (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) = n.t a₁ b₁ c₁ + n.t a₂ b₂ c₂ := by
    simp only [t]; push_cast; ring
  have hN : n.N (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) = n.N a₁ b₁ c₁ + n.N a₂ b₂ c₂ := by
    ext i
    fin_cases i <;> simp [N] <;> ring
  rw [Q, ht, hN]
  exact this

lemma Q_111 : n.Q 1 1 1 :=
  n.Q_step n.Q_010 n.Q_101 n.Q_110 n.Q_001 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (D := 1) (by norm_num) (by simp)

lemma Q_011 : n.Q 0 1 1 :=
  n.Q_step n.Q_111 (n.Q_neg n.Q_100) n.Q_010 n.Q_001 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (D := -1) (by norm_num) (by simp)

/-- Step (3)–(5) of 1208.0583, §11, upwards: `Q(a,1,0) ∧ Q(a,1,1) → Q(a+1,1,0) ∧ Q(a+1,1,1)`. -/
lemma Q_succ {a : ℤ} (h : n.Q a 1 0 ∧ n.Q a 1 1) : n.Q (a + 1) 1 0 ∧ n.Q (a + 1) 1 1 := by
  have h1 : n.Q (a + 1) 1 1 :=
    n.Q_step h.2 n.Q_100 h.1 n.Q_101 rfl (by norm_num) (by norm_num) (by ring) (by norm_num)
      (by norm_num) (D := 1) (by ring) (by simp)
  refine ⟨n.Q_step h.1 n.Q_100 h1 (by simpa using n.Q_neg n.Q_001) rfl (by norm_num)
    (by norm_num) (by ring) (by norm_num) (by norm_num) (D := -1) (by ring) (by simp), h1⟩

/-- Downwards: `Q(a,1,0) ∧ Q(a,1,1) → Q(a-1,1,0) ∧ Q(a-1,1,1)`. -/
lemma Q_pred {a : ℤ} (h : n.Q a 1 0 ∧ n.Q a 1 1) : n.Q (a - 1) 1 0 ∧ n.Q (a - 1) 1 1 := by
  have h1 : n.Q (a - 1) 1 0 :=
    n.Q_step h.1 (n.Q_neg n.Q_100) h.2 (n.Q_neg n.Q_101) (by ring) (by norm_num)
      (by norm_num) (by ring) (by norm_num) (by norm_num) (D := 1) (by ring) (by simp)
  refine ⟨h1, n.Q_step h.2 (n.Q_neg n.Q_100) h1 n.Q_001 (by ring) (by norm_num)
    (by norm_num) (by ring) (by norm_num) (by norm_num) (D := -1) (by ring) (by simp)⟩

/-- `Q(a,1,0)` and `Q(a,1,1)` for all `a ∈ ℤ`. -/
theorem Q_b_one (a : ℤ) : n.Q a 1 0 ∧ n.Q a 1 1 := by
  induction a using Int.induction_on with
  | zero => exact ⟨n.Q_010, n.Q_011⟩
  | succ i ih => exact n.Q_succ ih
  | pred i ih => exact n.Q_pred ih

/-- Induction on `b ≥ 1`: `Q(a,b,1)` for all `a`, and `Q(a,b,0)` when `a ≠ 0` in `Λ`. -/
theorem Q_b_pos (b : ℕ) :
    (∀ a : ℤ, n.Q a (b + 1) 1) ∧ ∀ a : ℤ, (a : Λ) ≠ 0 → n.Q a (b + 1) 0 := by
  induction b with
  | zero =>
    simp only [Nat.cast_zero, zero_add]
    exact ⟨fun a ↦ (n.Q_b_one a).2, fun a _ ↦ (n.Q_b_one a).1⟩
  | succ b ih =>
    obtain ⟨ih1, ih0⟩ := ih
    have h1 : ∀ a : ℤ, n.Q a ((b + 1 : ℕ) + 1) 1 := by
      intro a
      by_cases ha : (a : Λ) = 0
      · have ha1 : ((a - 1 : ℤ) : Λ) ≠ 0 := by push_cast; rw [ha]; norm_num
        exact n.Q_step (ih1 a) n.Q_010 (ih0 (a - 1) ha1) n.Q_111 (by ring) (by push_cast; ring)
          (by ring) (by ring) (by ring) (by ring) (D := -(a - 1)) (by ring)
          (by push_cast at ha1 ⊢; exact neg_ne_zero.2 ha1)
      · exact n.Q_step (ih1 a) n.Q_010 (ih0 a ha) n.Q_011 (by ring) (by push_cast; ring)
          (by ring) (by ring) (by ring) (by ring) (D := -a) (by ring)
          (by push_cast; exact neg_ne_zero.2 ha)
    refine ⟨h1, fun a ha ↦ ?_⟩
    exact n.Q_step (ih0 a ha) n.Q_010 (h1 a) (by simpa using n.Q_neg n.Q_001) (by ring)
      (by push_cast; ring) (by ring) (by ring) (by push_cast; ring) (by ring) (D := a) (by ring) ha

/-- **Additive coordinates along `ℤ + ℤ u`** (1208.0583, §11, steps (3)–(5); Lean 3
`setup.main_theorem`): `Q(a, b, 0)` for all integers `a, b` with `b ≠ 0` and `a ≠ 0` in `Λ`. -/
theorem Q_of_ne_zero {a b : ℤ} (hb : b ≠ 0) (ha : (a : Λ) ≠ 0) : n.Q a b 0 := by
  rcases lt_or_gt_of_ne hb with hb' | hb'
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, -b = k + 1 := ⟨(-b - 1).toNat, by omega⟩
    have := (n.Q_b_pos k).2 (-a) (by push_cast; exact neg_ne_zero.2 ha)
    rw [← hk] at this
    simpa using n.Q_neg this
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, b = k + 1 := ⟨(b - 1).toNat, by omega⟩
    rw [hk]
    exact (n.Q_b_pos k).2 a ha

end Normalized

end MilnorAlgDep.AlternatingPairs
