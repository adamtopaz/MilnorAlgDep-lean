module

public import MilnorAlgDep.Foundations.V
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula

/-!
# Heights and orders of function fields

Stage I, Lemmas 1 and 4 and Stage II, Lemma 11 of `notes/heights-function-fields.md`. All places are
Tau Ceti's normalized discrete places of the given function field, trivial on its base
field. In the reconstruction theorems the hypothesis `IsIntegrallyClosedIn k K` says
that the base field is relatively algebraically closed in `K`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti AlgebraicGeometry

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]
variable {H : Subgroup Kˣ} {J : Subgroup Lˣ}

/-- Field units modulo the image of the base-field units.
Stage I, Lemma 1 of `notes/heights-function-fields.md`. -/
abbrev PG (k K : Type*) [Field k] [Field K] [Algebra k K] := Kˣ ⧸ constUnits k K

/-- The pole degree of a class in the quotient by a subgroup of base-field units.
Tau Ceti's `Divisor.poles` takes the positive part of the negative principal divisor,
and `Divisor.degree` sums its coefficients weighted by the residue degrees over the base.
In F1 and F2 this base is the exact constant field, whose image contains every element
algebraic over it. If a representative is outside those exact constants, the height
equals the degree over the simple subfield it generates, including the inseparable factor.
Dividing by a degree over a chosen rational subfield depends on the choice of parameter.
Multiplying by the logarithm of
the constant-field size changes the scale even on a pure constant extension.
Stage I, Lemma 1 of `notes/heights-function-fields.md`. -/
def poleHeight (hK : IsFunctionField k K) (_hH : H ≤ constUnits k K) (z : Kˣ ⧸ H) : ℝ :=
  (Divisor.degree (Divisor.poles hK z.out) : ℝ)

/-- Equal classes modulo a subgroup of base-field units have equal orders at each place. -/
private theorem ord_eq_of_quotient_eq (P : Place k K) (hH : H ≤ constUnits k K)
    {x y : Kˣ} (hxy : (x : Kˣ ⧸ H) = (y : Kˣ ⧸ H)) : P.ord (x : K) = P.ord (y : K) := by
  obtain ⟨a, ha⟩ := mem_constUnits.mp (hH (QuotientGroup.eq_iff_div_mem.mp hxy))
  have hdiv : P.ord ((x / y : Kˣ) : K) = 0 := ha ▸ P.ord_algebraMap a
  rw [Units.val_div_eq_div_val, P.ord_div x.ne_zero y.ne_zero] at hdiv
  exact sub_eq_zero.mp hdiv

/-- For a quotient by a subgroup of base-field units, pole degree can be computed on any
representative.
Stage I, Lemma 1 of `notes/heights-function-fields.md`. -/
theorem poleHeight_mk (hK : IsFunctionField k K) (hH : H ≤ constUnits k K) (x : Kˣ) :
    poleHeight hK hH (x : Kˣ ⧸ H) = (Divisor.degree (Divisor.poles hK x) : ℝ) := by
  unfold poleHeight
  congr 2
  apply WeilDivisor.ext
  intro P
  rw [Divisor.coeff_poles, Divisor.coeff_poles,
    ord_eq_of_quotient_eq P hH (Quotient.out_eq (x : Kˣ ⧸ H))]

/-- For a one-variable function field over its exact constant field, the pole height of a unit
outside the constant units equals the finite extension degree over the simple field it generates.
Stage I, Lemma 1 of `notes/heights-function-fields.md`. -/
theorem poleHeight_eq_finrank (hK : IsFunctionField k K) (exK : IsIntegrallyClosedIn k K)
    (hH : H ≤ constUnits k K) (x : Kˣ) (hx : x ∉ constUnits k K) :
    poleHeight hK hH (x : Kˣ ⧸ H) =
      (Module.finrank (IntermediateField.adjoin k ({(x : K)} : Set K)) K : ℝ) := by
  have ht : ¬ IsAlgebraic k (x : K) := fun h ↦
    hx (mem_constUnits.mpr (isIntegrallyClosedIn_iff_forall_isAlgebraic.mp exK _ h))
  rw [poleHeight_mk, Divisor.degree_poles hK x ht, Int.cast_natCast]

/-- For compatible finite extensions of one-variable function fields and their base fields, pole
degrees scale by the function-field extension degree divided by the base-field extension degree.
Stage I, Lemma 1 of `notes/heights-function-fields.md`. -/
theorem poleHeight_tower [Algebra k l] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [IsScalarTower k l L] [FiniteDimensional k l] [FiniteDimensional K L]
    (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (x : Kˣ) :
    (Module.finrank k l : ℝ) *
      poleHeight hL le_rfl (Units.map (algebraMap K L : K →* L) x : PG l L) =
      (Module.finrank K L : ℝ) * poleHeight hK le_rfl (x : PG k K) := by
  rw [poleHeight_mk, poleHeight_mk, ← Divisor.conorm_poles l L hK hL x]
  exact_mod_cast Divisor.finrank_mul_degree_conorm l L hK (Divisor.poles hK x)

/-- The normalized order of a unit class modulo the image of the base-field units at a
Tau Ceti place, positive at a zero.
Stage I, Lemmas 1 and 4 of `notes/heights-function-fields.md`. -/
def ordClass (P : Place k K) (x : PG k K) : ℤ := P.ord (x.out : K)

/-- The order of a class is the order of any representative.
Stage I, Lemma 1 of `notes/heights-function-fields.md`. -/
theorem ordClass_mk (P : Place k K) (x : Kˣ) :
    ordClass P (x : PG k K) = P.ord (x : K) :=
  ord_eq_of_quotient_eq P le_rfl (Quotient.out_eq (x : PG k K))

/-- A bijection of Tau Ceti places with one common sign, an integer unit.
Stage I, Lemma 4 of `notes/heights-function-fields.md`. -/
abbrev Action (k K l L : Type*) [Field k] [Field K] [Field l] [Field L]
    [Algebra k K] [Algebra l L] := (Place k K ≃ Place l L) × ℤˣ

/-- The quotient equivalence matches normalized orders with the specified bijection and sign.
Stage I, Lemma 4 of `notes/heights-function-fields.md`. -/
def Orders (u : PG k K ≃* PG l L) (a : Action k K l L) : Prop :=
  ∀ P x, ordClass (a.1 P) (u x) = (a.2 : ℤ) * ordClass P x

/-- The quotient equivalence multiplies the pole height by the given real factor.
Stage I, Lemma 4 and Stage II, Lemma 6 of `notes/heights-function-fields.md`. -/
def Scales (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L)
    (u : Kˣ ⧸ H ≃* Lˣ ⧸ J) (c : ℝ) : Prop :=
  ∀ x, poleHeight hL hJ (u x) = c * poleHeight hK hH x

/-- The point lies in the span of the two given projective points, which may coincide.
Stage II, Lemma 11 of `notes/heights-function-fields.md`. -/
def OnLine (a b z : PG k K) : Prop :=
  (z.out : K) ∈ Submodule.span k ({(a.out : K), (b.out : K)} : Set K)

/-- The quotient equivalence preserves projective line incidence in both directions.
Stage II, Lemmas 11–12 of `notes/heights-function-fields.md`. -/
def Lines (u : PG k K ≃* PG l L) : Prop :=
  ∀ a b z, OnLine a b z ↔ OnLine (u a) (u b) (u z)

end MilnorAlgDep.Heights.FunctionField
