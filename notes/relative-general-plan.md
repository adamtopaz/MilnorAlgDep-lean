# Lean plan for relative reconstruction in one variable

The three targets implement Parts C, A and B of [the written proofs](relative-general.md),
in that order of priority. **Start with T1.** It can ship independently of the counterexample,
the unit-equation hypothesis and the generalization of the rational curve proof.

**Interface check.** Against `3d18b856313b`, the Lean blocks below elaborate in order as
one file, `Interfaces.lean` in the assigned `plan-relative` scratch directory. Extract just
the `lean` fences to reproduce it. Every proposed theorem has an explicit `sorry`. The
definitions are implemented, and no proof or Lean source is being added to the library.
The scratch namespace is `MilnorAlgDep.RelativePlan`. For implementation use the project
namespaces indicated below and narrow imports. The estimates are new or substantially
rewritten lines of Lean, excluding the existing library and any proof of the subspace theorem.

| Priority | Deliverable | Estimated lines | Main risk |
|---|---|---:|---|
| T1 | Conditional integral lifting and absolute/torsion applications | 350–650 | Identifying a constant error from an order-one tame residue modulo an unsaturated subgroup |
| T2 | An integral automorphism and its nongeometric rationalization | 650–1,200 | The relative integral degree-two decomposition, about 250–500 lines of this estimate |
| T3 | Rational reconstruction under $P$ and its torsion specialization | 2,500–4,500 | Changing the subgroup, residue overfield and ultrapower constants simultaneously during descent |

### Common interface

The denominator in the ring is a subgroup of the **ambient** units. `inField` maps a
subgroup of the base units into that group. `Formula` makes sense for arbitrary field
isomorphisms, before proving any transport. `Realizes` adds exact transport of the
saturations. `saturatedSquare` converts this economical uniqueness predicate back to the
equality of graded algebra homomorphisms. Use `MilnorKQ.algHom_ext`, `MilnorKQ.map_ι`,
`MilnorKQ.degScale_ι` and `VOf.exists_nsmul_eq_cls` there.

```lean
import MilnorAlgDep

noncomputable section
open scoped BigOperators Classical
open Filter WithZero
namespace MilnorAlgDep.RelativePlan

variable {K L : Type*} [Field K] [Field L]
variable {H : Subgroup Kˣ} {H' : Subgroup Lˣ}

abbrev onUnits (τ : K ≃+* L) := Units.map ((τ : K →+* L) : K →* L)

abbrev inField {k : Type*} [Field k] (F : Type*) [Field F] [Algebra k F]
    (J : Subgroup kˣ) := J.map (Units.map (algebraMap k F : k →* F))

def Formula (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (τ : K ≃+* L) (r : ℚ) : Prop :=
  ∀ x : Kˣ, MilnorKQ.degOne φ.toAlgHom (VOf.cls H (.ofMul x)) =
    r • VOf.cls H' (.ofMul (onUnits τ x))

def Realizes (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (τ : K ≃+* L) (r : ℚˣ) : Prop :=
  (Subgroup.sat H').comap (onUnits τ) = Subgroup.sat H ∧ Formula φ τ (r : ℚ)

theorem saturatedSquare (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : MilnorKQ.IsGraded φ.toAlgHom)
    (τ : K ≃+* L) (r : ℚˣ) (h : Realizes φ τ r) :
    (MilnorKQ.satEquiv H').toAlgHom.comp φ.toAlgHom =
      (MilnorKQ.degScale (Subgroup.sat H') (r : ℚ)).comp
        ((MilnorKQ.map (τ : K →+* L) h.1.ge).comp (MilnorKQ.satEquiv H).toAlgHom) := by sorry
```

## T1. Integral lifting first

The core theorem is valid in any characteristic conditional on the stated rational formula.
All that its local argument needs of a target constant field is that it contains the
**saturation** and embeds by reduction at both places. This follows from relative algebraic
closedness and the usual inclusion of the denominator in its units. Two places are required
on the same side, with surjectivity onto `ℤᵐ⁰` and different valuation subrings.
`v.IsTrivialOn l` refers to the value on the field, so reduction on $l$ is injective even
when the residue contains additional constants. No finite-dimensionality or source-side
place data enter this interface.

```lean
-- T1
def TwoPlaces (l : Type*) [Field l] (L : Type*) [Field L] [Algebra l L] : Prop :=
  ∃ v w : Valuation L ℤᵐ⁰, Function.Surjective v ∧ Function.Surjective w ∧
    v.IsTrivialOn l ∧ w.IsTrivialOn l ∧ v.valuationSubring ≠ w.valuationSubring

theorem onePlaceSign (v : Valuation L ℤᵐ⁰) (hv : Function.Surjective v)
    (hH : H' ≤ v.valuationSubring.unitGroup) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) (τ : K ≃+* L) (r : ℚˣ)
    (h : ∀ x : Kˣ, VOf.ofQuot H' (.ofMul (MilnorKRel.degOneEquiv φ hφ x)) =
      (r : ℚ) • VOf.cls H' (.ofMul (onUnits τ x))) :
    r = 1 ∨ r = -1 := by sorry

theorem killTwist (l : Subfield L) (hH : Subgroup.sat H' ≤ constUnits l L)
    (places : TwoPlaces l L) (f : Lˣ →* Lˣ ⧸ H') (hf : MilnorKRel.IsSteinberg f)
    (herr : ∀ x y : Lˣ, (y : Lˣ ⧸ H') = f x → y / x ∈ Subgroup.sat H') :
    f = QuotientGroup.mk' H' := by sorry

theorem twoPlaceUpgrade (l : Subfield L) (hH : Subgroup.sat H' ≤ constUnits l L)
    (places : TwoPlaces l L) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) (τ : K ≃+* L) (r : ℚˣ)
    (h : ∀ x : Kˣ, VOf.ofQuot H' (.ofMul (MilnorKRel.degOneEquiv φ hφ x)) =
      (r : ℚ) • VOf.cls H' (.ofMul (onUnits τ x))) :
    ∃ hτ : H'.comap (onUnits τ) = H,
      (r = 1 ∧ φ = MilnorKRel.mapEquiv τ hτ) ∨
      (r = -1 ∧ φ = (MilnorKRel.mapEquiv τ hτ).trans (MilnorKRel.negDeg H')) := by sorry

theorem torsionIntegral [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (hH : H ≤ CommGroup.torsion Kˣ)
    (hH' : H' ≤ CommGroup.torsion Lˣ) (φ : MilnorKRel H ≃+* MilnorKRel H')
    (hφ : MilnorKRel.IsGraded φ.toRingHom) :
    ∃! p : {τ : K ≃+* L // H'.comap (onUnits τ) = H} × Bool,
      φ = if p.2 then (MilnorKRel.mapEquiv p.1.val p.1.property).trans (MilnorKRel.negDeg H')
          else MilnorKRel.mapEquiv p.1.val p.1.property := by sorry

theorem absoluteIntegral [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (places : TwoPlaces ℚ L) (φ : MilnorK K ≃+* MilnorK L) (hφ : MilnorK.IsGraded φ.toRingHom) :
    ∃! p : (K ≃+* L) × Bool, φ = if p.2 then (MilnorK.mapEquiv p.1).trans (MilnorK.negDeg L)
        else MilnorK.mapEquiv p.1 := by sorry
```

**Inputs and implementation.** Place `TwoPlaces` and `killTwist` in
`Kronecker/Integral/Relative/TwoPlaces.lean` in `MilnorKRel`. Expand the local proof of
`MilnorKRel.eq_mk_of_isSteinberg_functionField` from
`Kronecker/Integral/Relative/NoTwist.lean`. Its hypothesis on *every representative*
requires finite order of the error. For arbitrary $H'$ the available hypothesis is
membership in `Subgroup.sat H'`. Use `MilnorKRel.tameSymbol_mem_of_symbol_eq_zero`,
`Valuation.tameSymbol_coe_left_of_ord_eq_one` and the description
`MilnorKRel.residueSubgroup` to get equality of reductions with an element of $H'$.
Divide by that element inside the constant field and use injectivity of its reduction.
The depth-greater-than-one calculation can follow the existing private principal-unit lemma.
Use `MilnorK.exists_valuation_lt_one_lt` for a separator of the supplied normalized places,
then `MilnorK.exists_mem_principalUnits_div_mem` to remove the error on all units.
[Relative tame symbol][itame] · [Two-place approximation][approx]

For the scalar, turn the order on units into an additive homomorphism using
`Valuation.ord_units_mul` and `Valuation.ord_surjective` (exclude zero when lifting an
order, or take a uniformizer and its integer powers). Apply
`MilnorKRel.exists_forall_cls_ne_nsmul_of_surjective` and
`MilnorKRel.eq_one_or_eq_neg_one_of_ofQuot_eq_smul`. Normalize by `MilnorKRel.negDeg`,
transport the Steinberg condition by $\tau^{-1}$ on actual units, and use `killTwist`.
The argument giving the comap equality and `MilnorKRel.eq_mapEquiv_of_apply_ι` already
occurs in `Kronecker/Integral/Relative/Main.lean`. Preserve the original $r$ through both
branches. [Lattice lemmas][lattice] · [Integral curve assembly][intmain]

**New formal consequence.** Put the two corollaries in
`Kronecker/Integral/Relative/CharZero.lean` (absolute wrapper in `MilnorK`).
Use `MilnorKRel.ratAlgEquiv`, `MilnorKRel.isGraded_ratAlgEquiv` and
`MilnorKRel.degOne_ratAlgEquiv_cls`. For torsion use `MilnorKQ.projEquiv bot_le` and
`MilnorKQ.exists_pow_mem_bot_of_mem_torsion` in both fields, so the absolute theorem applies
with literally bottom subgroups. Take the target base to be `(algebraicClosure ℚ L).toSubfield`.
Extend triviality from $\mathbb Q$ by `ValuationExt.valuation_eq_one_of_isAlgebraic`.
Rational uniqueness gives uniqueness of the signed field pair after reversing the projections.
For the absolute wrapper conjugate by `MilnorKRel.botEquiv`, using its two generator
simp lemmas and the degree-one grading criteria. [Rationalization and projection][comparison]

In particular, every graded **integral map which is an isomorphism** between absolute
Milnor rings of fields of transcendence degree one over $\mathbb Q$, with two discrete
places on one field trivial on $\mathbb Q$, equals a unique signed field map. The displayed
corollaries allow arbitrary positive absolute transcendence degree. For two independent
elements on each side `MilnorK.existsUnique_eq_mapEquiv_of_valuationSubring_ne` already
handles the absolute case under its local torsion hypotheses. In transcendence degree one
the existing
`MilnorK.nonempty_ringEquiv_iff_charZero` only recovers the existence of a field isomorphism,
and the function-field theorems require finite type over their bases. Part C proves the
place hypotheses for $\bigcup_n\mathbb Q(t^{1/n!})$ at 1 and 2. That example illustrates
the theorem's scope. Building the tower and constructing its valuations in Lean would be
a separate example package.

## T2. The line modulo valuation units

Use a proper valuation subring of an algebraically closed field of characteristic zero.
The ball $2\mathfrak m$ handles every residue characteristic, with no prescribed embedding
of a valued prime field. `lineDegreeOne` and `lineDegreeTwo` specify the coordinates on
generators, including torsion in the coefficient group. `valuedLine` excludes rational
realizations on actual units even before asking about subgroup transport. The witness is
the rationalization of the very same integral equivalence.

```lean
-- T2
section Line
variable {k : Type*} [Field k]
abbrev lineGroup (J : Subgroup kˣ) := inField (RatFunc k) J

def factor (a : k) : (RatFunc k)ˣ :=
  Units.mk0 (RatFunc.X - RatFunc.C a) (TauCeti.RatFunc.X_sub_C_ne_zero a)

theorem lineDegreeOne [IsAlgClosed k] (J : Subgroup kˣ) :
    ∃ d : Additive ((RatFunc k)ˣ ⧸ lineGroup J) ≃+ Additive (kˣ ⧸ J) × (k →₀ ℤ),
      (∀ a, d (.ofMul (factor a : (RatFunc k)ˣ ⧸ lineGroup J)) = (0, Finsupp.single a 1)) ∧
      ∀ c : kˣ, let x := Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c
                d (.ofMul (x : (RatFunc k)ˣ ⧸ lineGroup J)) = (.ofMul (c : kˣ ⧸ J), 0) := by sorry

abbrev M₂ {F : Type*} [Field F] (J : Subgroup Fˣ) : Type _ := ↥(MilnorKRel.grade J 2)

abbrev copies (ι A : Type*) [AddCommGroup A] := ι →₀ A

def singleCopy {ι A : Type*} [AddCommGroup A] (i : ι) (a : A) : copies ι A :=
  Finsupp.single i a

theorem lineDegreeTwo [IsAlgClosed k] (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) :
    ∃ d : M₂ (lineGroup J) ≃+ M₂ J × (copies k (Additive (kˣ ⧸ J))),
      (∀ z : M₂ J, (d.symm (z, 0) : MilnorKRel (lineGroup J)) =
        MilnorKRel.map (algebraMap k (RatFunc k)) (H₀ := J) (H := lineGroup J)
          (Subgroup.le_comap_map _ _) z) ∧
      ∀ (a : k) (c : kˣ), (d.symm (0, singleCopy a (.ofMul (c : kˣ ⧸ J))) :
        MilnorKRel (lineGroup J)) = MilnorKRel.symbol (lineGroup J) (factor a)
          (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c) := by sorry

theorem permuteFactors [IsAlgClosed k] (J : Subgroup kˣ) (hsign : (-1 : kˣ) ∈ J) (j : k ≃ k)
    (hj : ∀ a b : k, a ≠ b → ∃ u ∈ J, j a - j b = (u : k) * (a - b)) :
    ∃ φ : MilnorKRel (lineGroup J) ≃+* MilnorKRel (lineGroup J),
      MilnorKRel.IsGraded φ.toRingHom ∧
      (∀ a, φ (MilnorKRel.ι (lineGroup J) (.ofMul (factor a : (RatFunc k)ˣ ⧸ _))) =
        MilnorKRel.ι (lineGroup J) (.ofMul (factor (j a) : (RatFunc k)ˣ ⧸ _))) ∧
      ∀ c : kˣ, let x := Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) c
                let z := MilnorKRel.ι (lineGroup J) (.ofMul (x : (RatFunc k)ˣ ⧸ _))
                φ z = z := by sorry

theorem valuedLine [IsAlgClosed k] [CharZero k] (O : ValuationSubring k) (hO : O ≠ ⊤) :
    let J := lineGroup O.unitGroup
    ∃ φ : MilnorKRel J ≃+* MilnorKRel J, MilnorKRel.IsGraded φ.toRingHom ∧
      (∀ (τ : RatFunc k ≃+* RatFunc k) (h : J.comap (onUnits τ) = J),
        φ ≠ MilnorKRel.mapEquiv τ h ∧ φ ≠ (MilnorKRel.mapEquiv τ h).trans (MilnorKRel.negDeg J)) ∧
      MilnorKQ.IsGraded (MilnorKRel.ratAlgEquiv φ).toAlgHom ∧
      ∀ (τ : RatFunc k ≃+* RatFunc k) (r : ℚˣ), ¬ Formula (MilnorKRel.ratAlgEquiv φ) τ r := by sorry
theorem visibleLine [CharZero k] [IsAlgClosed k] (O : ValuationSubring k) (hO : O ≠ ⊤)
    (p : Kronecker.RationalGeneral.Point k (RatFunc k)) :
    Nontrivial (VOf (inField (Kronecker.RationalGeneral.κ p) O.unitGroup)) := by sorry

end Line
```

**Inputs and implementation.** Put these results in
`Kronecker/RelativeLine/{Factors,DegreeTwo,Permutation,Valued}.lean`. On the line use
`RatFunc.num`, `RatFunc.denom`, `Polynomial.Splits.eq_prod_roots` and
`RatFunc.leadingCoeffHom` to split a unit into its leading coefficient and its finite
family of signed root multiplicities. Check both inverse formulas on constants and $X-Ca$.
For evaluation use `TauCeti.Place.ord_adicOfIrreducible` and
`TauCeti.Place.residue_X_adicOfIrreducible_X_sub_C`. For visibility it even suffices that
the constant quotient injects into each horizontal residue space.

Tau Ceti supplies `TauCeti.MilnorK.leadingCoeffSpecialization`,
`leadingCoeffSpecialization_ofUnit` and `leadingCoeffSpecialization_map_C` in that namespace.
Transport the retraction by `MilnorK.tauCetiEquiv`, and descend using
`MilnorKRel.ker_toRel` or the relative presentation `MilnorKRel.lift`.
Tau Ceti's `MilnorK/PolynomialFiltration.lean` treats the absolute filtration. The needed
relative degree-two calculation can be built directly on the split line. Use
`MilnorKRel.grade_eq_pow` and `MilnorKRel.gradeOneEquiv` to span by products, the linear
Steinberg identity in Part A to eliminate two nonconstant factors, and
`MilnorKRel.tameSymbol_symbol` at each affine point for injectivity. Check the sign on
$\{X-Ca,c\}$ once and invert the corresponding residue coordinate if necessary. The
inverse-coordinate characterization of `lineDegreeTwo` pins down that choice.
[Comparison with Tau Ceti][tauceti] · [Relative presentation][defs]

On generators implement `permuteFactors` using the equivalence on finitely supported
functions and the identity on constants. Its inverse is the inverse permutation. To use
`MilnorKRel.lift`, prove product compatibility against the degree-two equivalence for
**two arbitrary degree-one vectors** by additivity. Instantiate this lemma on each actual
sum-one pair. Show gradedness with `MilnorKRel.isGraded_of_apply_ι`. For `valuedLine`
derive the three divisor equations by applying order functionals to the unit formula.
Use the common pole, then the degree of $(X-1)^d-(X-2)^d$ (its next coefficient is $d$)
to force $d=1$. This avoids classifying semilinear automorphisms of the rational line.
Test the construction also in residue characteristic two by checking the symbolic
computation of the ball at $2$, without selecting a specific valuation on a number field.

## T3. Rational reconstruction under the two finiteness tests

Use $D=\bar l$ for the target and its analogue for the source. `Stable` is a sufficient
arithmetic input for finite-rank denominators. `P` is the weaker assumption actually used.
It counts solutions on a line in two fixed cosets and exceptional indices in a family of
unit equations, with cancellation between like exponent pairs removed. The integer $p$
can differ on the two sides. `P_of_stable` uses the minimal vanishing subsum partition.
The theorem under `P` has no dependency on a formalization of Evertse–Schlickewei–Schmidt.

```lean
-- T3
variable {k l : Type*} [Field k] [Field l]
abbrev Rad (k : Type*) [Field k] (J : Subgroup kˣ) := Subgroup.sat (inField (AlgebraicClosure k) J)

def Binary {D : Type*} [Field D] (B : Subgroup Dˣ) : Prop :=
  ∀ a b : Dˣ, {z : B × B | (a : D) * (z.1.val : D) + (b : D) * (z.2.val : D) = 1}.Finite

def Sparse {D : Type*} [Field D] (B : Subgroup Dˣ) (p : ℕ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → D) (e : Fin m → ℕ × ℕ),
    {n : ℕ | ∃ u : Fin m → B,
      (∑ j, c j * ((u j).val : D) * ((p : D) ^ (e j).1 * (1 - (p : D)) ^ (e j).2) ^ n) = 0 ∧
      ∃ h : Fin m, (∑ j ∈ Finset.univ.filter (fun j ↦ e j = e h), c j * ((u j).val : D)) ≠ 0}.Finite

def P (J : Subgroup kˣ) : Prop :=
  Binary (Rad k J) ∧
  ∃ p : ℕ, 1 < p ∧ Sparse (Rad k J) p

def Stable {D : Type*} [Field D] (B : Subgroup Dˣ) : Prop :=
  ∀ (S : Finset Dˣ) (m : ℕ), let G := Subgroup.sat (B ⊔ Subgroup.closure (S : Set Dˣ))
    {x : Fin m → G | (∑ j, ((x j).val : D)) = 1 ∧
      ∀ s : Finset (Fin m), s.Nonempty → (∑ j ∈ s, ((x j).val : D)) ≠ 0}.Finite

theorem P_of_stable [CharZero k] (J : Subgroup kˣ) (h : Stable (Rad k J)) : P J := by sorry

theorem P_torsion [CharZero k] (J : Subgroup kˣ) (h : J ≤ CommGroup.torsion kˣ) : P J := by sorry

theorem rationalRelative [CharZero K] [CharZero L] (k : Subfield K) (l : Subfield L)
    (hk : IsIntegrallyClosedIn k K) (hl : IsIntegrallyClosedIn l L)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1)
    (I : Subgroup kˣ) (J : Subgroup lˣ) (hI : P I) (hJ : P J)
    (φ : MilnorKQ (inField K I) ≃ₐ[ℚ] MilnorKQ (inField L J))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    ∃! pair : (K ≃+* L) × ℚˣ, Realizes φ pair.1 pair.2 := by sorry

theorem rationalTorsion [CharZero K] [CharZero L]
    (hK : ¬ Algebra.IsAlgebraic ℚ K) (hL : ¬ Algebra.IsAlgebraic ℚ L)
    (hI : H ≤ CommGroup.torsion Kˣ) (hJ : H' ≤ CommGroup.torsion Lˣ)
    (φ : MilnorKQ H ≃ₐ[ℚ] MilnorKQ H') (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    ∃! pair : (K ≃+* L) × ℚˣ, Realizes φ pair.1 pair.2 := by sorry
```

**Torsion and novelty.** `P_torsion` needs the scaled-line instance of
`Lang.lang_torsion_points` and the elementary estimate for weights $3^i2^h$ in Part B.
The repository's `Kronecker.RationalCurve.independent_scales` uses $2^{bn},2^{bn^2}$
over germs of $\overline{\mathbb Q}$ and cannot directly discharge `Sparse`. Extract the
bounded-conjugates and large-conjugate facts from `Rational/PhaseScales.lean`, and project
the finitely many coefficients onto a basis over the algebraic numbers for arbitrary $D$.
The general stable finite-enlargement assertion for torsion would itself allow division
points of nontorsion generators. It is covered by ESS on paper. The plane Lang statement
alone has no such conclusion. [Lang input][lang] · [Two scales in the absolute proof][scales]

`rationalTorsion` is an explicit corollary of the existing absolute characteristic-zero
isomorphism theorem and the graded projection equivalences. Prove it directly, independently
of the longer $P$ route, for any nonalgebraic characteristic-zero fields. The saturations
on both sides are intrinsically the torsion subgroups. The rational result adds no
arithmetic reconstruction beyond that absolute theorem. The existing
`MilnorKRel.existsUnique_eq_mapEquiv_functionField_of_torsion` is **integral**, assumes
both bases algebraic over $\mathbb Q$ and `IsFunctionField` on both sides, and recovers the
actual torsion subgroups. The enlarged integral statement comes from T1 with the two
discrete places. Rational information by itself only transports saturations.
[Existing integral torsion theorem][intmain] · [Absolute rational theorem][abs]

### Interfaces for the local correspondence and global reconstruction

```lean
-- Local and global seams for T3
open MilnorAlgDep.Kronecker MilnorAlgDep.Kronecker.RationalGeneral

abbrev localW {k K : Type*} [Field k] [Field K] [Algebra k K]
    (H : Subgroup Kˣ) (Q : Point k K) := VOf (H ⊔ Q.val.principalUnitGroup)

abbrev angular {k K : Type*} [Field k] [Field K] [Algebra k K]
    (H : Subgroup Kˣ) (Q : Point k K) : VOf H →ₗ[ℚ] localW H Q :=
  VOf.proj le_sup_left

def cl {F : Type*} [Field F] (J : Subgroup Fˣ) (x : F) : VOf J := by
  classical
  exact if h : x = 0 then 0 else VOf.cls J (.ofMul (Units.mk0 x h))

abbrev basePush (J : Subgroup kˣ) (F : Type*) [Field F] [Algebra k F] :
    VOf J →ₗ[ℚ] VOf (inField F J) :=
  VOf.mapRingHom (algebraMap k F) (Subgroup.le_comap_map _ _)

section Geometry
variable [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
variable (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J))

theorem residueExact (p : Point l L) (h : inField L J ≤ p.val.unitGroup) :
    ∃ i : VOf (inField (κ p) J) →ₗ[ℚ] localW (inField L J) p,
      Function.Injective i ∧ LinearMap.range i =
        LinearMap.ker (VOf.proj (sup_le h p.val.principal_units_le_units)) ∧
      ∀ x : Lˣ, p.val.valuation (x : L) = 1 →
        i (cl (inField (κ p) J) (value p (x : L))) =
          angular (inField L J) p (cl (inField L J) (x : L)) := by sorry

structure Matches where
  π : Point l L ≃ Point k K
  α : VOf I ≃ₗ[ℚ] VOf J
  constants (a) : ψ (basePush I K a) = basePush J L (α a)
  quot (p : Point l L) : localW (inField K I) (π p) ≃ₗ[ℚ] localW (inField L J) p
  quot_comm (p w) : quot p (angular (inField K I) (π p) w) = angular (inField L J) p (ψ w)
  values (p : Point l L) : G (π p) ≃ₗ[ℚ] G p
  value_comm (p) (x : Kˣ) (y : Lˣ) (N : ℕ) :
    cl (inField L J) (y : L) = N • ψ (cl (inField K I) (x : K)) →
    cl p.val.unitGroup (y : L) = N • values p (cl (π p).val.unitGroup (x : K))

theorem fibre (C : Matches I J ψ) (p : Point l L) (f : Kˣ) (e : kˣ) (g : Lˣ) (N : ℕ)
    (hg : cl (inField L J) (g : L) = N • ψ (cl (inField K I) (f : K)))
    (he : Over (C.π p) (f : K) (e : k)) :
    p.val.valuation (g : L) = 1 ∧ cl (inField (κ p) J) (value p (g : L)) =
      N • basePush J (κ p) (C.α (cl I (e : k))) := by sorry

structure Sample (f : K) (e : ℕ → k) (C : Matches I J ψ) (U : Ultrafilter ℕ) where
  p : ℕ → Point l L
  over (n) : Over (C.π (p n)) f (e n)
  j (n) : κ (p n) →ₐ[l] AlgebraicClosure l
  E : L →+* (U : Filter ℕ).Germ (AlgebraicClosure l)
  evalAt (z : L) : E z = ((fun n ↦ j n (value (p n) z)) : (U : Filter ℕ).Germ (AlgebraicClosure l))
  const_E : E.comp (algebraMap l L) =
    (PolynomialPair.constHom U (AlgebraicClosure l)).comp (algebraMap l (AlgebraicClosure l))

theorem sampleExists (C : Matches I J ψ) (dK : Algebra.trdeg k K = 1)
    (dL : Algebra.trdeg l L = 1) (f : K) (hf : Transcendental k f)
    (e : ℕ → k) (he : Function.Injective e) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite) :
    Nonempty (Sample I J ψ f e C U) := by sorry

end Geometry

def generated (J : Subgroup kˣ) : Subfield k := Subfield.closure {a | ∃ u ∈ J, (u : k) = a}

theorem smallerBase [CharZero K] [CharZero L] (k : Subfield K) (l : Subfield L)
    (hk : IsIntegrallyClosedIn k K) (hl : IsIntegrallyClosedIn l L)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1)
    (I : Subgroup kˣ) (J : Subgroup lˣ) (high : ¬ Algebra.IsAlgebraic (generated J) l)
    (φ : MilnorKQ (inField K I) ≃ₐ[ℚ] MilnorKQ (inField L J))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    ∃ (τ : K ≃+* L) (r : ℚˣ), Realizes φ τ r := by sorry

theorem correspondence [CharZero K] [CharZero L] (k : Subfield K) (l : Subfield L)
    (hk : IsIntegrallyClosedIn k K) (hl : IsIntegrallyClosedIn l L)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1)
    (I : Subgroup kˣ) (J : Subgroup lˣ) (hI : P I) (hJ : P J)
    (ak : Algebra.IsAlgebraic (generated I) k) (al : Algebra.IsAlgebraic (generated J) l)
    (φ : MilnorKQ (inField K I) ≃ₐ[ℚ] MilnorKQ (inField L J))
    (hφ : MilnorKQ.IsGraded φ.toAlgHom) :
    Nonempty (Matches I J (MilnorKQ.degOneEquiv φ hφ)) := by sorry

abbrev Omega (D : Type*) (U : Ultrafilter ℕ) := (U : Filter ℕ).Germ D

def phaseField {D : Type*} [Field D] (B : Subgroup Dˣ) (U : Ultrafilter ℕ) :
    Subfield (Omega D U) :=
  let F := Subfield.closure ((PolynomialPair.constants U D : Set (Omega D U)) ∪
    Set.range (fun a : ℕ → B ↦ ((fun n ↦ ((a n).val : D)) : Omega D U)))
  (algebraicClosure F (Omega D U)).toSubfield

theorem scales {D : Type*} [Field D] [CharZero D] (B : Subgroup Dˣ)
    (p : ℕ) (hp : Sparse B p) (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ cofinite)
    (b : ℕ) (hb : 0 < b) :
    AlgebraicIndependent (phaseField B U)
      (![((fun n : ℕ ↦ (p : D) ^ (b*n)) : Omega D U),
         ((fun n : ℕ ↦ (1 - (p : D)) ^ (b*n)) : Omega D U)] : Fin 2 → Omega D U) := by sorry

def Relation (I : Subgroup kˣ) (J : Subgroup lˣ) (α : VOf I ≃ₗ[ℚ] VOf J) : Prop :=
  let D := AlgebraicClosure l
  let i := algebraMap l D
  ∃ F : MvPolynomial (Fin 2) l, F ≠ 0 ∧
    (∀ z : D, ∃ w : D, MvPolynomial.eval₂ i ![z,w] F ≠ 0) ∧
    ∀ x y : kˣ, (x : k) + y = 1 → ∃ a b : Dˣ,
      cl (inField D J) (a : D) = basePush J D (α (cl I (x : k))) ∧
      cl (inField D J) (b : D) = basePush J D (α (cl I (y : k))) ∧
      MvPolynomial.eval₂ i ![(a : D),(b : D)] F = 0

theorem relationOfMatches [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (dK : Algebra.trdeg k K = 1) (dL : Algebra.trdeg l L = 1) (hl : IsIntegrallyClosedIn l L)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (C : Matches I J ψ) :
    Relation I J C.α := by sorry

theorem descend [CharZero k] [CharZero l] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (α : VOf I ≃ₗ[ℚ] VOf J) (h : Relation I J α) (hJ : P J) :
    ∃ (σ : k →+* l) (r : ℚˣ), ∀ x : kˣ, α (cl I (x : k)) = (r : ℚ) • cl J (σ x) := by sorry

theorem evaluate [Algebra l L] {D : Type*} [Field D] (U : Ultrafilter ℕ) (p : ℕ → Point l L)
    (reg : ∀ z : L, ∀ᶠ n in (U : Filter ℕ), z ∈ (p n).val)
    (i : l →+* D) (j : ∀ n, κ (p n) →+* D)
    (hj : ∀ n, (j n).comp (algebraMap l (κ (p n))) = i) :
    ∃ E : L →+* Omega D U, (∀ z : L, E z = ((fun n ↦ j n (value (p n) z)) : Omega D U)) ∧
      E.comp (algebraMap l L) = (PolynomialPair.constHom U D).comp i := by sorry

theorem powerPair [Algebra l L] [CharZero l] {u v t : L} (hu : IsAlgebraic l u)
    (hv : IsAlgebraic l v) (hu0 : u ≠ 0) (hv0 : v ≠ 0) (ht : Transcendental l t)
    {m : ℕ} (hm : 0 < m) :
    let E := IntermediateField.adjoin l ({u*t^m, v*(1-t)^m} : Set L)
    u ∈ E ∧ v ∈ E ∧ t ∈ E := by sorry

theorem liftPencils [Algebra k K] [Algebra l L] [CharZero k] [CharZero l]
    (hL : Algebra.trdeg l L = 1) (hK : Algebra.trdeg k K = 1)
    (ek : IsIntegrallyClosedIn k K) (el : IsIntegrallyClosedIn l L)
    (I : Subgroup kˣ) (J : Subgroup lˣ) (hJ : P J)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (C : Matches I J ψ)
    (σ : k →+* l) (s : ℚ) (hs : 0 < s) (hc : ∀ x : kˣ, C.α (cl I (x : k)) = s • cl J (σ x)) :
    ∃ T : K → L, (∀ c : k, T (algebraMap k K c) = algebraMap l L (σ c)) ∧
      (∀ x : Kˣ, T (x : K) ≠ 0 ∧ ψ (cl (inField K I) (x : K)) = s • cl (inField L J) (T x)) ∧
      (∀ x : K, Transcendental k x → Transcendental l (T x)) ∧
      ∀ (x : K) (c : k), T (x + algebraMap k K c) = T x + algebraMap l L (σ c) := by sorry

theorem glueEmbedding [Algebra k K] [Algebra l L] (I : Subgroup kˣ) (J : Subgroup lˣ)
    (el : IsIntegrallyClosedIn l L) (w : K) (hw : Transcendental k w)
    (ψ : VOf (inField K I) ≃ₗ[ℚ] VOf (inField L J)) (s : ℚˣ) (σ : k →+* l) (T : K → L)
    (hc : ∀ c : k, T (algebraMap k K c) = algebraMap l L (σ c))
    (hu : ∀ x : Kˣ, T (x : K) ≠ 0 ∧ ψ (cl (inField K I) (x : K)) =
      (s : ℚ) • cl (inField L J) (T x))
    (htr : ∀ x : K, Transcendental k x → Transcendental l (T x))
    (hk : IsIntegrallyClosedIn k K)
    (ht : ∀ (x : K) (c : k), T (x + algebraMap k K c) = T x + algebraMap l L (σ c)) :
    ∃ τ : K →+* L, ∀ x, τ x = T x := by sorry

end MilnorAlgDep.RelativePlan
```

### Changes to existing proof boundaries

Use parallel modules under `Kronecker/Rational/Relative/`. The names below describing
existing modules are relative to `MilnorAlgDep/`. The checked blocks give the proposed
signatures of the replacements. Preserve all old public declarations and their types.
Where code is shared, implement an old declaration as a specialization or keep its current
proof. In particular the absolute constant correspondence makes weaker demands on one
side in some of the function-field adapters. Do not impose `P` on any old caller.

| Existing proof boundary | Relative implementation and acceptance condition |
|---|---|
| `Rational/General/Interfaces,Geometry` | Reuse `RationalGeneral.Point`, `κ`, `G`, `Over`, `value`, `exists_over`, `coordinate_nonempty`, `residue_algebraic` and `finite_bad_fibres`. Keep the absolute `W, AtPair, Horizontal, FibreRule, Sample`. The new `localW, Matches, fibre, Sample` explicitly include both the denominator and principal units. |
| `Rational/General/Residue`, `Milnor/General/Tame` | Prove `residueExact` by descending reduction on units, with the base image in the residue field. Identify it with `Tame.resSub` on horizontal rings. Use `Tame.valSub`, `Tame.unitPartSub_cls_of_mem` and `tameSymbolSub_ι_mul_ι` for the contracted determinant. `RationalGeneral.residue_exact` has an absolute residue term. |
| `Rational/General/Correspondence,Dimension` | Implement `smallerBase` using `GeneralD.exists_vAlgIndep_of_surjective`, `theoremC_general` and `theoremD_general` with the two fields as their own perfect closures. For `correspondence` use the dual of the whole local quotient and `AlternatingPairs.proposition_3_7_rat`. Prove transport of nonalternation via the inverse graded map. First recover the constant subspaces, then use `Binary` to exclude a vertical restriction. |
| `Rational/PhaseRelation,General/Phase` | `relationOfMatches` implements the simultaneous fibre tests. Use the primitive-content proof in `RationalGeneral.phase_of_tests`, retaining the Bézout test for every vertical specialization. Quotient error factors for the two variables may be different. |
| `Rational/PhaseDefs,PhaseScales,PhaseConstants` | Introduce `Omega, phaseField, scales, descend`. Reuse `Kronecker.PolynomialPair.constHom`, `exists_relation_pow` in that namespace, and `theoremA_perfect`. Work modulo all generated ultrapower constants for Theorem A, then modulo coordinatewise radical germs to force a diagonal embedding. `RationalCurve.phaseConstants` assumes an algebraic source base and returns an equivalence. The new first pass returns an embedding. |
| `Rational/General/Evaluation,Specialization` | Generalize `RationalGeneral.specialize_of_eventually_mem` to the checked `evaluate` for an arbitrary codomain field. Its present `D` is definitionally `AlgebraicClosure ℚ`. Retain the old evaluator as the specialization at that field. Use `sampleExists` on distinct **base values** with arbitrary branches. |
| `Rational/PowerPair,PencilLift` | Factor the body of `RationalCurve.mem_adjoin_power_pair` through `powerPair`, with two nonzero algebraic factors. The original finite-order hypotheses imply both new conditions. Reuse `RationalCurve.eq_of_scaled_complements`. Generalize `RationalGeneral.recover_in_adjoin`, `pairLift_of_sample` and `translate_of_sample` inside `liftPencils`. Use one evaluation for a parameter and its translate. |
| `Rational/CurveGlue,General/Theorem` | Extract `glueEmbedding` with the error in the target constant field, and prove surjectivity by constructing the inverse embedding. This avoids the absolute gluing theorem's constant equivalence hypothesis and its radical-extension surjectivity argument. Apply `saturatedSquare` only after comparing kernels. |

For `Matches.value_comm`, testing ordinary representatives and clearing denominators recovers
the commutative square on the entire value space. `Matches.quot_comm` gives identification
modulo the images of principal units, including the denominator. `residueExact` and `fibre`
use $J$ mapped directly from the base to $\kappa_P$. This choice avoids an equality of
dependent residue-field types in downstream sampling proofs. For arbitrary subgroups of
ambient units known to be constant, use their comaps to the base, then `Subgroup.map_comap_eq_self`
on the unit embedding with the supplied subgroup inclusion.

The finite-rank corollary on paper uses ESS, Theorem 1.1, applied to finite Cartesian
powers of saturated finite enlargements. This is a separate arithmetic library dependency
for an unconditional finite-rank Lean corollary. Keep `Stable → P` and `P_torsion`
available independently. `Kronecker/PolynomialPair.lean` would require an actual group
homomorphism on units with finite kernel and one polynomial vanishing on the actual
images. The constant equivalence here only gives a quotient map with independent corrections.

### Work packages, dependencies and verification

Paths in the table are under `MilnorAlgDep/`. `Rel/` in this table denotes the proposed
`Kronecker/Rational/Relative/` directory and `Line/` denotes `Kronecker/RelativeLine/`.

| WP | Depends on | File ownership | Acceptance test |
|---|---|---|---|
| I — interfaces | — | Interface modules in the three target directories | Check the printed signatures together. Give the T1/T2 files no imports from the new T3 proofs. Confirm algebraic closedness in the T2 signatures and the scope of the two valuations in T1. |
| U — integral lift | I | `Kronecker/Integral/Relative/TwoPlaces.lean` | Prove the one-place sign and `killTwist, twoPlaceUpgrade` for arbitrary unsaturated target denominator under the stated saturation inclusion. |
| A — integral applications | U | `Kronecker/Integral/Relative/CharZero.lean` | Prove `torsionIntegral, absoluteIntegral` including uniqueness of the sign. Instantiate the absolute statement at transcendence degree one, without `IsFunctionField`. |
| F — line coordinates | I | `Line/{Factors,DegreeTwo}.lean` | Prove both coordinate isomorphisms with the checked generator formulas. Check residues off the diagonal and the constant retraction on the entire constant summand. |
| J — line automorphism | F | `Line/{Permutation,Valued}.lean` | Prove `permuteFactors, valuedLine, visibleLine`. Test all Steinberg tensors through multiplication, then disprove the rational formula on the three actual units. |
| L — places and reduction | I | `Rel/{Residue,Correspondence,SmallerBase}.lean` | Prove `residueExact, smallerBase, correspondence, fibre`. For the matched branch require algebraicity only over the field generated by the denominator. |
| E — unit equations and scales | I | `Rel/{UnitEquations,Scales}.lean` | Prove `P_of_stable, P_torsion, scales`, with arbitrary algebraic-closure coefficients and no bound on division exponents. |
| C — constant action | I, E | `Rel/{PhaseRelation,Constants}.lean` | From the interface for `fibre` prove `relationOfMatches`. From `Relation` and target `P` prove `descend` including descent into the actual target base. |
| S — sampling and pencils | I, E | `Rel/{Evaluation,Specialization,PencilLift}.lean`, shared power-pair helper | Prove `evaluate, sampleExists, powerPair, liftPencils` from `Matches` and a given constant embedding. Check translated evaluation under the same field map. |
| G — gluing and assembly | I, L, E, C, S | `Rel/{Glue,Theorem}.lean` | Prove `glueEmbedding`, compose the two embeddings, then prove `rationalRelative, saturatedSquare`. Check `rationalTorsion` independently via the absolute theorem. |

After I the chains U → A and F → J can run independently of L and E. The algebraic proofs
of the evaluator, power pair and `glueEmbedding` can also start against I. C and S can
consume stated L/E interfaces before their proofs merge. G is the first package that
needs all T3 proof bodies. Build each assigned module and its existing dependants with
the repository pins. For each completed target replay its declarations with
`#print axioms`, eliminate interface placeholders in its dependency closure, and check that
the old absolute, torsion function-field and geometric reconstruction statements still build
at their original types.

**Risk and fallbacks.** T3's largest risk is the passage from a relation in two independent
radical cosets to a diagonal constant embedding. A direct application of the absolute
`phaseConstants` loses those cosets. Develop the finite-boundary and coset-intersection
lemmas against `Relation` first. If this package stalls, the `Matches`-plus-constant-embedding
pencil theorem, the smaller-base theorem and the torsion corollary remain independently
usable with their stated hypotheses. For T2 one can prove degree-two span and joint
injectivity before packaging the direct sum. For T1 one can finish the sign lemma and
the local principal-unit lemma separately, then combine them by existing approximation.
T1 delivers a new integral classification even if neither of the other targets has started.

[itame]: ../MilnorAlgDep/Kronecker/Integral/Relative/Tame.lean
[approx]: ../MilnorAlgDep/Milnor/Integral/NoTwist.lean
[lattice]: ../MilnorAlgDep/Milnor/Integral/Relative/Lattice.lean
[intmain]: ../MilnorAlgDep/Kronecker/Integral/Relative/Main.lean
[comparison]: ../MilnorAlgDep/Milnor/Integral/Relative/Comparison.lean
[defs]: ../MilnorAlgDep/Milnor/Integral/Relative/Defs.lean
[tauceti]: ../MilnorAlgDep/Milnor/Comparison/TauCeti.lean
[lang]: ../MilnorAlgDep/Kronecker/Lang/Main.lean
[scales]: ../MilnorAlgDep/Kronecker/Rational/PhaseScales.lean
[abs]: ../MilnorAlgDep/Kronecker/Rational/General/CharZero.lean
