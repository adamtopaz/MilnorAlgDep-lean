module

public import MilnorAlgDep.Kronecker.Rational.PhaseDefs
public import TauCeti.FieldTheory.FunctionField.Place.Basic

/-!
# Place evaluations and lifts of pairs

Shared interfaces for Lemmas 1, 6, 8 and 9 of `notes/rational-curves.md`.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalCurve

open TauCeti

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The residue of a function regular at `P`, with value zero at a pole.
Lemma 1 of `notes/rational-curves.md` uses it at units and Lemma 6 uses it in a germ
where finitely many poles have no effect. -/
def value (P : Place l L) (z : L) : P.ResidueField := by
  classical
  exact if h : z ∈ P.integers then IsLocalRing.residue _ ⟨z, h⟩ else 0

/-- Evaluation of a regular function is its residue (Lemma 6 of `notes/rational-curves.md`). -/
theorem value_of_mem (P : Place l L) {z : L} (hz : z ∈ P.integers) :
    value P z = IsLocalRing.residue P.integers ⟨z, hz⟩ := by
  rw [value, dite_eq_left hz]

/-- Evaluation of a regular function is zero exactly when its valuation is less than one
(Lemma 1 of `notes/rational-curves.md`). -/
theorem value_eq_zero_iff (P : Place l L) {z : L} (hz : z ∈ P.integers) :
    value P z = 0 ↔ P.valuation z < 1 := by
  rw [value_of_mem P hz, P.residue_eq_zero_iff_valuation_lt_one]

/-- Evaluation preserves sums of regular functions (Lemma 6 of `notes/rational-curves.md`). -/
theorem value_add (P : Place l L) {x y : L} (hx : x ∈ P.integers) (hy : y ∈ P.integers) :
    value P (x + y) = value P x + value P y := by
  rw [value_of_mem P (add_mem hx hy), value_of_mem P hx, value_of_mem P hy]
  exact map_add (IsLocalRing.residue P.integers) ⟨x, hx⟩ ⟨y, hy⟩

/-- Evaluation preserves products of regular functions (Lemma 6 of `notes/rational-curves.md`). -/
theorem value_mul (P : Place l L) {x y : L} (hx : x ∈ P.integers) (hy : y ∈ P.integers) :
    value P (x * y) = value P x * value P y := by
  rw [value_of_mem P (mul_mem hx hy), value_of_mem P hx, value_of_mem P hy]
  exact map_mul (IsLocalRing.residue P.integers) ⟨x, hx⟩ ⟨y, hy⟩

/-- Every constant is regular and evaluates by the residue field's constant embedding
(Lemmas 1 and 6 of `notes/rational-curves.md`). -/
@[simp]
theorem value_algebraMap (P : Place l L) (c : l) :
    value P (algebraMap l L c) = algebraMap l P.ResidueField c := by
  rw [value_of_mem P (P.algebraMap_mem_integers c)]
  exact (P.algebraMap_residueField c).symm

/-- The zero function evaluates to zero at every place (Lemma 6 of `notes/rational-curves.md`). -/
@[simp]
theorem value_zero (P : Place l L) : value P 0 = 0 := by
  simpa only [map_zero] using value_algebraMap P 0

/-- The unit constant evaluates to one at every place (Lemma 6 of `notes/rational-curves.md`). -/
@[simp]
theorem value_one (P : Place l L) : value P 1 = 1 := by
  simpa only [map_one] using value_algebraMap P 1

/-- The place bijection and restriction to rational constant classes in Lemma 1 of
`notes/rational-curves.md`, with the residue identity on fibres over nonzero constants. -/
structure Horizontal (ψ : VQ K ≃ₗ[ℚ] VQ L) where
  /-- The bijection from target places to source places. -/
  π : Place l L ≃ Place k K
  /-- The induced equivalence on the rational multiplicative groups of the constants. -/
  α : VQ k ≃ₗ[ℚ] VQ l
  /-- The degree-one map agrees with `α` on embedded constant classes. -/
  commutes (v : VQ k) : ψ (push (algebraMap k K) v) = push (algebraMap l L) (α v)
  /-- Over a nonzero constant value of `f`, a representative of `N • ψ (ratCls f)`
  has valuation one and reduces to the transported constant class. -/
  residue (P : Place l L) (f : K) (e : kˣ) (g : Lˣ) (N : ℕ)
      (hg : ratCls (g : L) = N • ψ (ratCls f))
      (he : (π P).valuation (f - algebraMap k K (e : k)) < 1) :
    P.valuation g = 1 ∧
    ratCls (value P g) = push (algebraMap l P.ResidueField) (N • α (ratCls (e : k)))

/-- The lifting condition of Lemmas 8 and 9 of `notes/rational-curves.md`: a target
value `t` with both `t` and `1 - t` nonzero, representing the two source classes
after accounting for the common scale `s`. -/
def PairLift (ψ : VQ K ≃ₗ[ℚ] VQ L) (s : ℚ) (f : K) (t : L) : Prop :=
  t ≠ 0 ∧ t ≠ 1 ∧ ψ (ratCls f) = s • ratCls t ∧
    ψ (ratCls (1 - f)) = s • ratCls (1 - t)

end MilnorAlgDep.Kronecker.RationalCurve
