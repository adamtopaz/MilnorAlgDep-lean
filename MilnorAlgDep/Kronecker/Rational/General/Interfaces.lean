module

public import MilnorAlgDep.Kronecker.Rational.PhaseDefs
public import MilnorAlgDep.Milnor.Tame

/-!
# Horizontal points and sampling

Shared interfaces for Blueprint Lemmas 12.2 and 12.4 and Propositions 12.3 and 12.5.
-/

@[expose] public section

noncomputable section

namespace MilnorAlgDep.Kronecker.RationalGeneral

open Filter RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- A proper valuation subring of `K` whose valuation is trivial on `k`. Used in Blueprint Lemma
12.2 and Proposition 12.3. -/
abbrev Point (k K : Type*) [Field k] [Field K] [Algebra k K] :=
  {R : ValuationSubring K // R ≠ ⊤ ∧ R.valuation.IsTrivialOn k}

/-- A point's valuation is trivial on the base field. Used in Blueprint Lemma 12.2 and Proposition
12.3. -/
instance (P : Point k K) : P.val.valuation.IsTrivialOn k := P.property.2

/-- The residue field of the valuation ring at a point. Used in Blueprint Lemma 12.2 and
Proposition 12.3. -/
abbrev κ (P : Point k K) := IsLocalRing.ResidueField P.val

/-- The rational value group, obtained by quotienting by valuation units. Used in Blueprint Lemma
12.2 and Proposition 12.3. -/
abbrev G (P : Point k K) := VOf P.val.unitGroup

/-- The rational multiplicative group modulo principal units at a point. Used in Blueprint Lemma
12.2 and Proposition 12.3. -/
abbrev W (P : Point k K) := VOf P.val.principalUnitGroup

/-- The projection to the rational value group. Used in Blueprint Lemma 12.2 and Proposition 12.3.
-/
abbrev vq (P : Point k K) : VQ K →ₗ[ℚ] G P := MilnorAlgDep.Tame.val P.val

/-- The projection to rational classes modulo principal units. Used in Blueprint Lemma 12.2 and
Proposition 12.3. -/
abbrev uq (P : Point k K) : VQ K →ₗ[ℚ] W P := VOf.proj bot_le

/-- The further quotient from classes modulo principal units to values. Used in Blueprint Lemma
12.2 and Proposition 12.3. -/
abbrev wv (P : Point k K) : W P →ₗ[ℚ] G P := VOf.proj P.val.principal_units_le_units

/-- Reduction of a regular element at a point, extended by zero at a pole. Used in Blueprint Lemmas
12.2 and 12.4 and Proposition 12.3. -/
def value (P : Point k K) (x : K) : κ P := by
  classical
  exact if hx : x ∈ P.val then IsLocalRing.residue P.val ⟨x, hx⟩ else 0

/-- The condition that `f - algebraMap k K e` is in the maximal ideal, so `f` is regular at the
point with residue `e`. Used in Blueprint Lemmas 12.2 and 12.4 and Propositions 12.3 and 12.5. -/
abbrev Over (P : Point k K) (f : K) (e : k) : Prop :=
  P.val.valuation (f - algebraMap k K e) < 1

/-- An identification of the rational value line with `ℚ` whose coordinate is positive at nonzero
elements of the maximal ideal. Used in Blueprint Proposition 12.3 and Theorem 12.1. -/
structure Coordinate (P : Point k K) where
  line : G P ≃ₗ[ℚ] ℚ
  positive (x : Kˣ) : 0 < line (vq P (ratCls (x : K))) ↔ P.val.valuation x < 1

/-- The isomorphisms on rational values and classes modulo principal units induced by `ψ` at a
pair of points. Used in Blueprint Proposition 12.3 and Theorem 12.1. -/
structure AtPair (ψ : VQ K ≃ₗ[ℚ] VQ L) (Q : Point k K) (P : Point l L) where
  onValue : G Q ≃ₗ[ℚ] G P
  onModPrincipal : W Q ≃ₗ[ℚ] W P
  val_comm (w) : onValue (vq Q w) = vq P (ψ w)
  unit_comm (w) : onModPrincipal (uq Q w) = uq P (ψ w)

/-- The bijection of horizontal points, equivalence on rational constant classes, and commuting
local quotient maps for `ψ`. Used in Blueprint Lemma 12.4, Propositions 12.3 and 12.5, and Theorem
12.1. -/
structure Horizontal (k l : Type*) {K L : Type*} [Field k] [Field l] [Field K] [Field L]
    [Algebra k K] [Algebra l L] (ψ : VQ K ≃ₗ[ℚ] VQ L) where
  π : Point l L ≃ Point k K
  α : VQ k ≃ₗ[ℚ] VQ l
  commutes (w) : ψ (push (algebraMap k K) w) = push (algebraMap l L) (α w)
  atPair (P) : AtPair ψ (π P) P

/-- When `f` reduces to a nonzero constant `e` at the source, any unit representing
`N • ψ (ratCls f)` is a target valuation unit and reduces to the transported rational class
of `e`. Used in Blueprint Propositions 12.3 and 12.5. -/
def FibreRule (ψ : VQ K ≃ₗ[ℚ] VQ L) (α : VQ k ≃ₗ[ℚ] VQ l)
    (Q : Point k K) (P : Point l L) : Prop :=
  ∀ (f : K) (e : kˣ) (g : Lˣ) (N : ℕ), ratCls (g : L) = N • ψ (ratCls f) →
    Over Q f e → P.val.valuation g = 1 ∧
      ratCls (value P g) = push (algebraMap l (κ P)) (N • α (ratCls (e : k)))

/-- Chosen pairs of points over prescribed parameter values, with fibre rules and residue
embeddings over `i`. The field map `J` agrees with evaluation as a germ and with `i` on
constants. For each nonzero input, nonvanishing of its germ forces eventual regularity. Used
in Blueprint Lemma 12.4 and Proposition 12.5. -/
structure Sample (ψ : VQ K ≃ₗ[ℚ] VQ L) (α : VQ k ≃ₗ[ℚ] VQ l)
    (f : K) (e : ℕ → k) (i : l →+* D) (U : Ultrafilter ℕ) where
  Q : ℕ → Point k K
  P : ℕ → Point l L
  over (n) : Over (Q n) f (e n)
  rule (n) : FibreRule ψ α (Q n) (P n)
  j (n) : κ (P n) →+* D
  extends_i (n) : (j n).comp (algebraMap l (κ (P n))) = i
  J : L →+* Ω U
  eval_J (z : L) : J z = ((fun n ↦ j n (value (P n) z)) : Ω U)
  const_J : J.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i

/-- Blueprint Lemma 12.2 and Proposition 12.3. An ordinary unit class has value zero exactly when
its representative is a valuation unit. -/
theorem vq_eq_zero (P : Point k K) (x : Kˣ) :
    vq P (ratCls (x : K)) = 0 ↔ P.val.valuation x = 1 := by
  rw [ratCls_units, MilnorAlgDep.Tame.val_cls_eq_zero_iff, ValuationSubring.mem_unitGroup_iff]

/-- Every proper valuation ring has a nonzero element in its maximal ideal. -/
theorem Point.exists_small_unit (P : Point k K) : ∃ t : Kˣ, P.val.valuation t < 1 := by
  have h := P.property.1
  rw [Ne, ValuationSubring.eq_top_iff, not_not, Valuation.isNontrivial_iff_exists_lt_one] at h
  obtain ⟨t, ht₀, ht⟩ := h
  exact ⟨Units.mk0 t ht₀, ht⟩

/-- Blueprint Lemmas 12.2 and 12.4 and Proposition 12.3. Regular elements reduce by the residue map,
which restricts to the base embedding on constants. -/
theorem value_spec (P : Point k K) :
    (∀ (x : K) (h : x ∈ P.val), value P x = IsLocalRing.residue P.val ⟨x, h⟩) ∧
      ∀ c : k, value P (algebraMap k K c) = algebraMap k (κ P) c := by
  have regular (x : K) (hx : x ∈ P.val) :
      value P x = IsLocalRing.residue P.val ⟨x, hx⟩ := by
    rw [value, dite_eq_left hx]
  refine ⟨regular, fun c ↦ ?_⟩
  rw [regular _ (P.val.algebraMap_mem_of_isTrivialOn c)]
  rfl

end MilnorAlgDep.Kronecker.RationalGeneral
