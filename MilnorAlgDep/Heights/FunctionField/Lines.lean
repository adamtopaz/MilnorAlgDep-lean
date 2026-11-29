module

public import MilnorAlgDep.Heights.FunctionField.Evaluation
public import MilnorAlgDep.Heights.FunctionField.IntegralDefs
public import MilnorAlgDep.Heights.TameUnits

/-!
# Principal units, translates and projective lines

Stage II, Lemmas 7–11 of `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti AlgebraicGeometry MilnorKRel Kronecker.RationalCurve

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]

/-- The constant units lie in the local unit group at every place trivial on the base field. -/
private theorem Lines.constUnits_le_unitGroup (P : Place k K) :
    constUnits k K ≤ P.valuation.valuationSubring.unitGroup := by
  intro x hx
  rw [← P.integers_def, P.mem_unitGroup_iff_ord_eq_zero]
  obtain ⟨a, ha⟩ := mem_constUnits.mp hx
  rw [← ha, P.ord_algebraMap]

/-- A graded isomorphism of integral Milnor rings modulo the respective base-field units
whose degree-one map matches primitive orders with a common sign carries the quotient
images of principal units onto one another.
Stage II, Lemma 7 of `notes/heights-function-fields.md`. -/
theorem firstUnits_of_orders
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) (a : Action k K l L) (ha : Orders (degOneEquiv φ hφ) a) :
    FirstUnits (degOneEquiv φ hφ) a.1 := by
  intro P
  refine tame_first_units P.valuation (a.1 P).valuation P.valuation_surjective
    (a.1 P).valuation_surjective (Lines.constUnits_le_unitGroup P)
    (Lines.constUnits_le_unitGroup (a.1 P)) φ hφ a.2 ?_
  intro x y hxy
  simpa only [hxy, ordClass_mk, Place.ord_valuation] using ha P (x : PG k K)

/-- A positive order match gives equal orders on matched representatives. -/
private theorem Lines.ord_eq {u : PG k K ≃* PG l L} {π : Place k K ≃ Place l L}
    (ho : Orders u (π, 1)) (P : Place k K) {x : Kˣ} {y : Lˣ}
    (hxy : u (x : PG k K) = (y : PG l L)) :
    (π P).ord (y : L) = P.ord (x : K) := by
  simpa only [hxy, ordClass_mk, Units.val_one, one_mul] using ho P (x : PG k K)

/-- If the equivalence matches principal-unit images, any representative of the image class
of a principal unit is a target base-field unit times a target principal unit. -/
private theorem Lines.firstUnit_factor {u : PG k K ≃* PG l L} {π : Place k K ≃ Place l L}
    (hu : FirstUnits u π) (P : Place k K) {x : Kˣ} {y : Lˣ}
    (hx : x ∈ MilnorK.principalUnits P.valuation)
    (hxy : u (x : PG k K) = (y : PG l L)) :
    ∃ (a : lˣ) (r : Lˣ), r ∈ MilnorK.principalUnits (π P).valuation ∧
      (y : L) = algebraMap l L (a : l) * (r : L) := by
  have hy : (y : PG l L) ∈ U1image (π P).valuation (constUnits l L) := by
    rw [← hu P, ← hxy]
    exact ⟨(x : PG k K), ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨r, hr, hry⟩ := hy
  have hyr := QuotientGroup.eq_iff_div_mem.mp hry.symm
  obtain ⟨a, ha⟩ := (show _ ∈ constUnits l L from hyr)
  refine ⟨a, r, hr, ?_⟩
  have hmul := congrArg (fun z : Lˣ ↦ z * r) ha
  have h := congrArg (fun z : Lˣ ↦ (z : L)) hmul.symm
  simp only [div_mul_cancel, Units.val_mul, Units.coe_map] at h
  exact h

/-- Taking residues commutes with subtraction of regular elements. -/
private theorem Lines.value_sub (P : Place k K) {x z : K}
    (hx : x ∈ P.integers) (hz : z ∈ P.integers) :
    value P (x - z) = value P x - value P z := by
  apply eq_sub_of_add_eq
  rw [← value_add P (sub_mem hx hz) hz, sub_add_cancel]

/-- A principal unit is regular and has residue one. -/
private theorem Lines.principalUnit_value (P : Place k K) {r : Kˣ}
    (hr : r ∈ MilnorK.principalUnits P.valuation) :
    (r : K) ∈ P.integers ∧ value P (r : K) = 1 := by
  have hlt := MilnorK.mem_principalUnits.mp hr
  have hmem := P.mem_integers_iff.mpr hlt.le
  have hreg : (r : K) ∈ P.integers := by
    simpa only [sub_add_cancel] using add_mem hmem (one_mem P.integers)
  refine ⟨hreg, ?_⟩
  rw [← value_one P, ← sub_eq_zero, ← Lines.value_sub P hreg (one_mem P.integers)]
  exact (value_eq_zero_iff P hmem).mpr hlt

/-- In a one-variable function field over its exact constants, a function regular at every
place belongs to the image of the base field. -/
private theorem Lines.constant_of_regular (hK : IsFunctionField k K)
    (exK : IsIntegrallyClosedIn k K) {d : K} (hd : ∀ W : Place k K, d ∈ W.integers) :
    ∃ c : k, algebraMap k K c = d := by
  have hRR : d ∈ riemannRochSpace (0 : Divisor k K) := by
    exact mem_riemannRochSpace_iff.mpr fun W ↦ by simpa using W.mem_integers_iff.mp (hd W)
  rw [riemannRochSpace_zero_of_isIntegrallyClosedIn hK exK] at hRR
  exact hRR

/-- Representatives differing by a constant factor define the same projective point. -/
private theorem Lines.class_eq_of_const_mul (a : k) {x z : Kˣ}
    (h : (x : K) = algebraMap k K a * (z : K)) : (x : PG k K) = (z : PG k K) := by
  rw [QuotientGroup.eq_iff_div_mem, mem_constUnits, Units.val_div_eq_div_val]
  exact ⟨a, (eq_div_iff z.ne_zero).mpr h.symm⟩

/-- The chosen representative recovers the original class in the quotient. -/
private theorem Lines.mk_out (z : PG k K) : (z.out : PG k K) = z :=
  Quotient.out_eq z

/-- Under a positive order match that identifies principal-unit images, equal residues of
source local units give residues of their matched representatives proportional by a nonzero
target base-field scalar.
Stage II, Lemma 7 of `notes/heights-function-fields.md`. -/
theorem matching_residues (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L)
    (ho : Orders u (π, 1)) (hu : FirstUnits u π) (W : Place k K)
    (x z : Kˣ) (y b : Lˣ) (hx : W.ord (x : K) = 0) (hz : W.ord (z : K) = 0)
    (hv : Kronecker.RationalCurve.value W (x : K) = Kronecker.RationalCurve.value W (z : K))
    (hy : u (x : PG k K) = (y : PG l L)) (hb : u (z : PG k K) = (b : PG l L)) :
    ∃ a : lˣ, Kronecker.RationalCurve.value (π W) (y : L) =
      algebraMap l (π W).ResidueField (a : l) * Kronecker.RationalCurve.value (π W) (b : L) := by
  have hxreg := W.mem_integers_iff_ord_nonneg.mpr hx.ge
  have hzreg := W.mem_integers_iff_ord_nonneg.mpr hz.ge
  have hlt : W.valuation ((x : K) - (z : K)) < 1 :=
    (value_eq_zero_iff W (sub_mem hxreg hzreg)).mp (by
      rw [Lines.value_sub W hxreg hzreg, hv, sub_self])
  have hval : W.valuation (z : K) = 1 := by
    rw [W.valuation_eq_exp_neg_ord z.ne_zero, hz, neg_zero, WithZero.exp_zero]
  have hunit : x / z ∈ MilnorK.principalUnits W.valuation := by
    rw [MilnorK.mem_principalUnits, Units.val_div_eq_div_val,
      div_sub_one z.ne_zero, map_div₀, hval, div_one]
    exact hlt
  have huv : u (↑(x / z) : PG k K) = (↑(y / b) : PG l L) := by
    rw [QuotientGroup.mk_div, map_div, hy, hb, QuotientGroup.mk_div]
  obtain ⟨a, r, hr, hfac⟩ := Lines.firstUnit_factor hu W hunit huv
  have hbreg := (π W).mem_integers_iff_ord_nonneg.mpr ((Lines.ord_eq ho W hb).trans hz).ge
  obtain ⟨hrreg, hrval⟩ := Lines.principalUnit_value (π W) hr
  have hreg := (π W).algebraMap_mem_integers (a : l)
  have hyfac : (y : L) = (algebraMap l L (a : l) * (r : L)) * (b : L) :=
    (div_eq_iff b.ne_zero).mp (by simpa only [Units.val_div_eq_div_val] using hfac)
  refine ⟨a, ?_⟩
  rw [hyfac, value_mul _ (mul_mem hreg hrreg) hbreg, value_mul _ hreg hrreg,
    value_algebraMap, hrval, mul_one]

/-- The second function is an affine translate of the first with both coefficients
nonzero constants.
Stage II, Lemmas 8 and 10 of `notes/heights-function-fields.md`. -/
def AffinePair (y b : Lˣ) (l : Type*) [Field l] [Algebra l L] : Prop :=
  ∃ A B : lˣ, (b : L) = algebraMap l L (A : l) * (y : L) + algebraMap l L (B : l)

/-- For every unit outside the image of the source base-field units and its translate by one,
every pair of representatives of their image classes forms an affine pair over the target base.
Stage II, Lemma 10 of `notes/heights-function-fields.md`. -/
def Translates (u : PG k K ≃* PG l L) : Prop :=
  ∀ (x z : Kˣ) (y b : Lˣ), x ∉ constUnits k K → (z : K) = 1 + (x : K) →
    u (x : PG k K) = (y : PG l L) → u (z : PG k K) = (b : PG l L) → AffinePair y b l

/-- Assume a positive order match identifying principal-unit images and a target one-variable
function field over its exact constants. A source unit with a unique pole of order one and
its translate by one give an affine pair on any representatives of their target classes.
Stage II, Lemma 8 of `notes/heights-function-fields.md`. -/
theorem simple_pole (hL : IsFunctionField l L) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) (P : Place k K) (x z : Kˣ) (y b : Lˣ)
    (hx : P.ord (x : K) = -1) (hr : (x : K) ∈ riemannRochSpace (WeilDivisor.ofPoint P))
    (hz : (z : K) = 1 + (x : K)) (hy : u (x : PG k K) = (y : PG l L))
    (hb : u (z : PG k K) = (b : PG l L)) : AffinePair y b l := by
  classical
  have hratio : ((z / x : Kˣ) : K) - 1 = (x : K)⁻¹ := by
    rw [Units.val_div_eq_div_val, div_sub_one x.ne_zero, hz, add_sub_cancel_right, one_div]
  have hInv : P.ord (x : K)⁻¹ = 1 := by rw [P.ord_inv, hx, neg_neg]
  have hunit : z / x ∈ MilnorK.principalUnits P.valuation := by
    rw [MilnorK.mem_principalUnits, hratio, P.valuation_lt_one_iff_ord_pos
      (inv_ne_zero x.ne_zero), hInv]
    exact zero_lt_one
  have huv : u (↑(z / x) : PG k K) = (↑(b / y) : PG l L) := by
    rw [QuotientGroup.mk_div, map_div, hb, hy, QuotientGroup.mk_div]
  obtain ⟨A, r, hr', hfac⟩ := Lines.firstUnit_factor hu P hunit huv
  have hbA : (b : L) = (algebraMap l L (A : l) * (r : L)) * (y : L) :=
    (div_eq_iff y.ne_zero).mp (by simpa only [Units.val_div_eq_div_val] using hfac)
  let d : L := (b : L) - algebraMap l L (A : l) * (y : L)
  have hdmem : ∀ Q : Place l L, d ∈ Q.integers := by
    intro Q
    obtain ⟨W, rfl⟩ := π.surjective Q
    rcases eq_or_ne W P with hWP | hWP
    · subst W
      have hd : d = (algebraMap l L (A : l) * (y : L)) * ((r : L) - 1) := by
        dsimp [d]
        rw [hbA]
        ring
      rcases eq_or_ne ((r : L) - 1) 0 with hzero | hne
      · rw [hd, hzero, mul_zero]
        exact zero_mem _
      have hpos := ((π P).valuation_lt_one_iff_ord_pos hne).mp
        (MilnorK.mem_principalUnits.mp hr')
      have hA := (map_ne_zero (algebraMap l L)).mpr A.ne_zero
      rw [(π P).mem_integers_iff_ord_nonneg, hd, (π P).ord_mul (mul_ne_zero hA y.ne_zero) hne,
        (π P).ord_mul hA y.ne_zero, (π P).ord_algebraMap, Lines.ord_eq ho P hy, hx]
      omega
    · have hxreg := section_mem_integers hWP.symm ⟨(x : K), hr⟩
      have hzreg : (z : K) ∈ W.integers := hz ▸ add_mem (one_mem _) hxreg
      have hyreg : (y : L) ∈ (π W).integers := by
        rwa [(π W).mem_integers_iff_ord_nonneg, Lines.ord_eq ho W hy,
          ← W.mem_integers_iff_ord_nonneg]
      have hbreg : (b : L) ∈ (π W).integers := by
        rwa [(π W).mem_integers_iff_ord_nonneg, Lines.ord_eq ho W hb,
          ← W.mem_integers_iff_ord_nonneg]
      exact sub_mem hbreg (mul_mem ((π W).algebraMap_mem_integers _) hyreg)
  obtain ⟨B, hB⟩ := Lines.constant_of_regular hL exL hdmem
  have hB0 : B ≠ 0 := by
    intro hzero
    have heq : (b : L) = algebraMap l L (A : l) * (y : L) :=
      sub_eq_zero.mp (by simpa only [hzero, map_zero] using hB.symm)
    have hby := Lines.class_eq_of_const_mul (A : l) heq
    have hzx := u.injective (hb.trans (hby.trans hy.symm))
    obtain ⟨c, hc⟩ := mem_constUnits.mp (QuotientGroup.eq_iff_div_mem.mp hzx)
    have hc' : algebraMap k K (c - 1) = (x : K)⁻¹ := by rw [map_sub, map_one, hc, hratio]
    have h := P.ord_algebraMap (c - 1)
    rw [hc', hInv] at h
    exact one_ne_zero h
  refine ⟨A, Units.mk0 B hB0, ?_⟩
  rw [Units.val_mk0, hB]
  dsimp [d]
  ring

/-- A regular function with nonzero residue has order zero. -/
private theorem Lines.ord_eq_zero_of_value_ne_zero (W : Place k K) {f : K}
    (hf : f ∈ W.integers) (hv : value W f ≠ 0) : W.ord f = 0 := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact hv (value_zero W)
  apply le_antisymm _ (W.mem_integers_iff_ord_nonneg.mp hf)
  by_contra! h
  exact hv ((value_eq_zero_iff W hf).mpr ((W.valuation_lt_one_iff_ord_pos hf0).mpr h))

/-- For a function regular at the place, reduction commutes with affine transformations
with base-field coefficients. -/
private theorem Lines.value_affine (W : Place k K) (A B : k) {f : K}
    (hf : f ∈ W.integers) :
    value W (algebraMap k K A * f + algebraMap k K B) =
      algebraMap k W.ResidueField A * value W f + algebraMap k W.ResidueField B := by
  have hA := W.algebraMap_mem_integers A
  rw [value_add W (mul_mem hA hf) (W.algebraMap_mem_integers B), value_mul W hA hf,
    value_algebraMap, value_algebraMap]

/-- For one-variable function fields over exact constants with finite source base, assume a
positive order match identifying principal-unit images. If a source local unit has residue
outside the base-field image, its translate by one is also a local unit. The matched
representatives satisfy an affine residue relation at the matched place. -/
private theorem Lines.sample_at [Finite k] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    {u : PG k K ≃* PG l L} {π : Place k K ≃ Place l L} (ho : Orders u (π, 1))
    (hu : FirstUnits u π) (W : Place k K) {x z : Kˣ} {y b : Lˣ}
    (hx : W.ord (x : K) = 0)
    (hres : value W (x : K) ∉ (algebraMap k W.ResidueField).range)
    (hz : (z : K) = 1 + (x : K))
    (hy : u (x : PG k K) = (y : PG l L)) (hb : u (z : PG k K) = (b : PG l L)) :
    W.ord (z : K) = 0 ∧ ∃ A B : lˣ, value (π W) (b : L) =
      algebraMap l (π W).ResidueField (A : l) * value (π W) (y : L) +
        algebraMap l (π W).ResidueField (B : l) := by
  classical
  obtain ⟨P, hPW, hdeg⟩ := large_auxiliary hK W (2 * (genus k K : ℤ) - 1)
  obtain ⟨s, hs⟩ := evalAt_surjective hK exK hPW hdeg (value W (x : K))
  rw [evalAt_apply] at hs
  have hxreg := W.mem_integers_iff_ord_nonneg.mpr hx.ge
  have hsreg := section_mem_integers hPW s
  have hsnonconst (a : k) (ha : algebraMap k K a = (s : K)) : False :=
    hres ⟨a, by rw [← hs, ← ha, value_algebraMap]⟩
  have hs0 : (s : K) ≠ 0 := fun h ↦ hsnonconst 0 ((map_zero _).trans h.symm)
  have hs1 : 1 + (s : K) ≠ 0 := by
    intro heq
    apply hsnonconst (-1)
    rw [map_neg, map_one]
    linear_combination -heq
  let t : Kˣ := Units.mk0 (s : K) hs0
  let v : Kˣ := Units.mk0 (1 + (s : K)) hs1
  have htord : P.ord (t : K) = -1 := by
    have hlower := (mem_riemannRochSpace_iff_neg_le_ord hs0).mp s.property P
    simp only [WeilDivisor.coeff_ofPoint_self] at hlower
    have hneg : P.ord (s : K) < 0 := by
      by_contra! h
      have hreg (Q : Place k K) : (s : K) ∈ Q.integers := by
        rcases eq_or_ne Q P with rfl | hQP
        · exact Q.mem_integers_iff_ord_nonneg.mpr h
        · exact section_mem_integers hQP.symm s
      obtain ⟨a, ha⟩ := Lines.constant_of_regular hK exK hreg
      exact hsnonconst a ha
    change P.ord (s : K) = -1
    omega
  have htv : value W (t : K) = value W (x : K) := hs
  have hvz : value W (v : K) = value W (z : K) := by
    change value W (1 + (s : K)) = _
    rw [hz, value_add W (one_mem _) hsreg, value_add W (one_mem _) hxreg, hs]
  have hval0 : value W (x : K) ≠ 0 := fun h ↦ hres ⟨0, (map_zero _).trans h.symm⟩
  have hval1 : value W (z : K) ≠ 0 := by
    rw [hz, value_add W (one_mem _) hxreg, value_one]
    intro h
    apply hres
    refine ⟨-1, ?_⟩
    rw [map_neg, map_one]
    linear_combination -h
  have hzreg : (z : K) ∈ W.integers := hz ▸ add_mem (one_mem _) hxreg
  have hzord := Lines.ord_eq_zero_of_value_ne_zero W hzreg hval1
  have htW := Lines.ord_eq_zero_of_value_ne_zero W hsreg (htv ▸ hval0)
  have hvW := Lines.ord_eq_zero_of_value_ne_zero W (add_mem (one_mem _) hsreg)
    (hvz ▸ hval1)
  obtain ⟨Y, hY⟩ := QuotientGroup.mk_surjective (u (t : PG k K))
  obtain ⟨D, hD⟩ := QuotientGroup.mk_surjective (u (v : PG k K))
  obtain ⟨C, E, hDE⟩ :=
    simple_pole hL exL u π ho hu P t v Y D htord s.property rfl hY.symm hD.symm
  obtain ⟨α, hα⟩ := matching_residues u π ho hu W x t y Y hx htW htv.symm hy hY.symm
  obtain ⟨β, hβ⟩ := matching_residues u π ho hu W z v b D hzord hvW hvz.symm hb hD.symm
  have hYreg := (π W).mem_integers_iff_ord_nonneg.mpr
    ((Lines.ord_eq ho W hY.symm).trans htW).ge
  refine ⟨hzord, β * C / α, β * E, ?_⟩
  rw [hα, hβ, hDE, Lines.value_affine _ _ _ hYreg]
  simp only [Units.val_div_eq_div_val, Units.val_mul, map_div₀, map_mul]
  field_simp [(map_ne_zero (algebraMap l (π W).ResidueField)).mpr α.ne_zero]

/-- For one-variable function fields over exact finite constants, a positive order match
identifying principal-unit images gives affine pairs for any matched representatives of a
nonconstant input and its translate by one.
Stage II, Lemma 10 of `notes/heights-function-fields.md`. -/
theorem sampled_translates [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (u : PG k K ≃* PG l L) (π : Place k K ≃ Place l L) (ho : Orders u (π, 1))
    (hu : FirstUnits u π) : Translates u := by
  classical
  intro x z y b hx hz hy hb
  let diff (p : lˣ × lˣ) : L :=
    (b : L) - (algebraMap l L (p.1 : l) * (y : L) + algebraMap l L (p.2 : l))
  let S : Set (Place k K) := ⋃ a : k, {W | 0 < W.ord ((x : K) - algebraMap k K a)}
  let T : Set (Place l L) := ⋃ p : lˣ × lˣ, {Q | 0 < Q.ord (diff p)}
  have hS : S.Finite := Set.finite_iUnion fun a ↦ Place.finite_setOf_ord_pos hK _
  have hT : T.Finite := Set.finite_iUnion fun p ↦ Place.finite_setOf_ord_pos hL _
  have := Place.infinite hK
  -- Sample where the source residue is nonconstant and no nonzero target difference vanishes.
  obtain ⟨W, hW⟩ := ((Place.finite_setOf_ord_ne_zero hK (x : K)).union
    (hS.union (hT.preimage π.injective.injOn))).exists_notMem
  have hxord : W.ord (x : K) = 0 := not_not.mp (fun h ↦ hW (Or.inl h))
  have hxreg := W.mem_integers_iff_ord_nonneg.mpr hxord.ge
  have hxres : value W (x : K) ∉ (algebraMap k W.ResidueField).range := by
    rintro ⟨a, ha⟩
    have hne : (x : K) - algebraMap k K a ≠ 0 := fun h ↦
      hx (mem_constUnits.mpr ⟨a, (sub_eq_zero.mp h).symm⟩)
    have haReg := W.algebraMap_mem_integers a
    have hlt := (value_eq_zero_iff W (sub_mem hxreg haReg)).mp (by
      rw [Lines.value_sub W hxreg haReg, value_algebraMap, ha, sub_self])
    exact hW (Or.inr (Or.inl (Set.mem_iUnion.mpr
      ⟨a, (W.valuation_lt_one_iff_ord_pos hne).mp hlt⟩)))
  obtain ⟨hzord, A, B, hAB⟩ := Lines.sample_at hK hL exK exL ho hu W hxord hxres hz hy hb
  have hyreg := (π W).mem_integers_iff_ord_nonneg.mpr ((Lines.ord_eq ho W hy).trans hxord).ge
  have hbreg := (π W).mem_integers_iff_ord_nonneg.mpr ((Lines.ord_eq ho W hb).trans hzord).ge
  refine ⟨A, B, sub_eq_zero.mp ?_⟩
  change diff (A, B) = 0
  by_contra hne
  have hreg := add_mem (mul_mem ((π W).algebraMap_mem_integers (A : l)) hyreg)
    ((π W).algebraMap_mem_integers (B : l))
  have hres : value (π W) (diff (A, B)) = 0 := by
    dsimp [diff]
    rw [Lines.value_sub _ hbreg hreg, Lines.value_affine _ _ _ hyreg, hAB, sub_self]
  have hlt := (value_eq_zero_iff (π W) (sub_mem hbreg hreg)).mp hres
  exact hW (Or.inr (Or.inr (Set.mem_iUnion.mpr
    ⟨(A, B), ((π W).valuation_lt_one_iff_ord_pos hne).mp hlt⟩)))

/-- An equivalence satisfying `Translates` preserves incident triples. -/
private theorem Lines.onLine_forward (u : PG k K ≃* PG l L) (h : Translates u)
    {a b z : PG k K} (hz : OnLine a b z) : OnLine (u a) (u b) (u z) := by
  classical
  -- Coincident endpoints give only the endpoint, as the span calculation below shows.
  by_cases hza : z = a
  · subst z
    exact Submodule.subset_span (Set.mem_insert _ _)
  by_cases hzb : z = b
  · subst z
    exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  change (z.out : K) ∈ Submodule.span k ({(a.out : K), (b.out : K)} : Set K) at hz
  obtain ⟨r, s, hrs⟩ := Submodule.mem_span_pair.mp hz
  simp only [Algebra.smul_def] at hrs
  have ha (c : k) (hc : (z.out : K) = algebraMap k K c * (a.out : K)) : False :=
    hza ((Quotient.out_eq z).symm.trans
      ((Lines.class_eq_of_const_mul c hc).trans (Quotient.out_eq a)))
  have hab : a ≠ b := by
    rintro rfl
    exact ha (r + s) (by rw [map_add, add_mul, hrs])
  have hr : r ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, zero_add] at hrs
    exact hzb ((Quotient.out_eq z).symm.trans
      ((Lines.class_eq_of_const_mul s hrs.symm).trans (Quotient.out_eq b)))
  have hs : s ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul, add_zero] at hrs
    exact ha r hrs.symm
  let c := Units.map (algebraMap k K : k →* K) (Units.mk0 r hr)
  let d := Units.map (algebraMap k K : k →* K) (Units.mk0 s hs)
  have hc : (c : PG k K) = 1 := (QuotientGroup.eq_one_iff c).mpr ⟨Units.mk0 r hr, rfl⟩
  have hd : (d : PG k K) = 1 := (QuotientGroup.eq_one_iff d).mpr ⟨Units.mk0 s hs, rfl⟩
  -- Normalize by the first summand so that the source relation becomes t = 1 + x.
  let x := (d * b.out) / (c * a.out)
  let t := z.out / (c * a.out)
  have hx : (x : PG k K) = b / a := by
    simp only [x, QuotientGroup.mk_div, QuotientGroup.mk_mul, hc, hd, one_mul, Lines.mk_out]
  have ht : (t : PG k K) = z / a := by
    simp only [t, QuotientGroup.mk_div, QuotientGroup.mk_mul, hc, one_mul, Lines.mk_out]
  have hxnc : x ∉ constUnits k K := by
    intro hxc
    exact hab (div_eq_one.mp (hx.symm.trans ((QuotientGroup.eq_one_iff x).mpr hxc))).symm
  have htx : (t : K) = 1 + (x : K) := by
    dsimp only [t, x]
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val]
    have hsum : ((c * a.out : Kˣ) : K) + ((d * b.out : Kˣ) : K) = (z.out : K) := hrs
    rw [← hsum, add_div, div_self (c * a.out).ne_zero]
  let y := (u b).out / (u a).out
  let v := (u z).out / (u a).out
  have hy : u (x : PG k K) = (y : PG l L) := by
    simp only [hx, map_div, y, QuotientGroup.mk_div, Lines.mk_out]
  have hv : u (t : PG k K) = (v : PG l L) := by
    simp only [ht, map_div, v, QuotientGroup.mk_div, Lines.mk_out]
  obtain ⟨A, B, hAB⟩ := h x t y v hxnc htx hy hv
  have heq : ((u z).out : L) / ((u a).out : L) =
      algebraMap l L (A : l) * (((u b).out : L) / ((u a).out : L)) +
        algebraMap l L (B : l) := by simpa only [v, y, Units.val_div_eq_div_val] using hAB
  have hmul := (div_eq_iff (u a).out.ne_zero).mp heq
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ (u a).out.ne_zero] at hmul
  refine Submodule.mem_span_pair.mpr ⟨(B : l), (A : l), ?_⟩
  rw [Algebra.smul_def, Algebra.smul_def, add_comm]
  exact hmul.symm

/-- If the equivalence and its inverse satisfy `Translates`, the equivalence preserves
projective line incidence in both directions.
Stage II, Lemma 11 of `notes/heights-function-fields.md`. -/
theorem lines_of_translates (u : PG k K ≃* PG l L) (h : Translates u)
    (hi : Translates u.symm) : Lines u := by
  intro a b z
  refine ⟨Lines.onLine_forward u h, fun hz ↦ ?_⟩
  simpa only [MulEquiv.symm_apply_apply] using Lines.onLine_forward u.symm hi hz

end MilnorAlgDep.Heights.FunctionField
