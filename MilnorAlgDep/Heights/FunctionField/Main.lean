module

public import MilnorAlgDep.Heights.FunctionField.Lines
public import MilnorAlgDep.Heights.FunctionField.ProjectiveLift
public import MilnorAlgDep.Heights.FunctionField.Relative
public import MilnorAlgDep.Heights.FunctionField.StageI
public import MilnorAlgDep.Heights.Uniqueness
public import MilnorAlgDep.Milnor.Integral.Relative.Comparison
public import TauCeti.FieldTheory.FunctionField.Divisor.Equiv

/-!
# Integral Milnor reconstruction from the pole height

Theorem F2 and its converse in `notes/heights-function-fields.md`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace MilnorAlgDep.Heights.FunctionField

open TauCeti AlgebraicGeometry MilnorKRel

variable {k l K L : Type*} [Field k] [Field l] [Field K] [Field L]
variable [Algebra k K] [Algebra l L]
variable {H : Subgroup Kˣ} {J : Subgroup Lˣ}

namespace Main

/-- Apply the grading sign on the target of a relative Milnor isomorphism. -/
private def withSign (φ : MilnorKRel H ≃+* MilnorKRel J) (s : ℤˣ) :
    MilnorKRel H ≃+* MilnorKRel J :=
  if s = 1 then φ else φ.trans (negDeg J)

/-- Composing with a target grading sign preserves grading. -/
private theorem withSign_graded {φ : MilnorKRel H ≃+* MilnorKRel J}
    (hφ : IsGraded φ.toRingHom) (s : ℤˣ) : IsGraded (withSign φ s).toRingHom := by
  unfold withSign
  split
  · exact hφ
  · exact isGraded_trans_negDeg hφ

/-- The grading sign raises the degree-one image to the corresponding signed power. -/
private theorem degOne_withSign (φ : MilnorKRel H ≃+* MilnorKRel J)
    (hφ : IsGraded φ.toRingHom) (s : ℤˣ) (x : Kˣ ⧸ H) :
    degOneEquiv (withSign φ s) (withSign_graded hφ s) x = degOneEquiv φ hφ x ^ (s : ℤ) := by
  apply degOneEquiv_eq_of_apply_ι
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [withSign, ite_eq_left rfl, Units.val_one, zpow_one]
    exact apply_ι_ofMul φ hφ x
  · have hs : (-1 : ℤˣ) ≠ 1 := by decide
    rw [withSign, ite_eq_right hs, RingEquiv.trans_apply, apply_ι_ofMul φ hφ, negDeg_ι]
    simp only [Units.val_neg, Units.val_one, zpow_neg_one, ofMul_inv, map_neg]

/-- An integer unit has square one. -/
private theorem sign_sq (s : ℤˣ) : (s : ℤ) * (s : ℤ) = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- Applying the same sign twice recovers the original group element. -/
private theorem apply_sign_twice {G : Type*} [Group G] (s : ℤˣ) (x : G) :
    (x ^ (s : ℤ)) ^ (s : ℤ) = x := by
  rw [← zpow_mul, sign_sq, zpow_one]

/-- The normalized order at a place of an integer power of a unit class is the exponent
times the original order. -/
private theorem ordClass_zpow (P : Place k K) (x : PG k K) (n : ℤ) :
    ordClass P (x ^ n) = n * ordClass P x := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  change ordClass P (QuotientGroup.mk' _ x ^ n) = n * ordClass P (QuotientGroup.mk' _ x)
  rw [← map_zpow]
  change ordClass P (↑(x ^ n) : PG k K) = n * ordClass P (x : PG k K)
  rw [ordClass_mk, ordClass_mk, Units.val_zpow_eq_zpow_val, P.ord_zpow]

/-- For one-variable function fields over exact finite constants, the degree-one map of a
graded integral Milnor isomorphism modulo all constants preserves projective line incidence
in both directions if it matches orders with sign `+1`. -/
private theorem lines_of_positive_orders [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (ψ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hψ : IsGraded ψ.toRingHom) (π : Place k K ≃ Place l L)
    (hpos : Orders (degOneEquiv ψ hψ) (π, 1)) : Lines (degOneEquiv ψ hψ) := by
  have hinv : Orders (degOneEquiv ψ.symm hψ.symm) (π.symm, 1) := by
    rw [degOneEquiv_symm ψ hψ]
    intro W y
    simpa using (hpos (π.symm W) ((degOneEquiv ψ hψ).symm y)).symm
  have hfirst := firstUnits_of_orders ψ hψ (π, 1) hpos
  have hfirstInv := firstUnits_of_orders ψ.symm hψ.symm (π.symm, 1) hinv
  apply lines_of_translates
  · exact sampled_translates hK hL exK exL (degOneEquiv ψ hψ) π hpos hfirst
  · rw [← degOneEquiv_symm ψ hψ]
    exact sampled_translates hL hK exL exK (degOneEquiv ψ.symm hψ.symm) π.symm hinv hfirstInv

end Main

open Main in
/-- For one-variable function fields over exact finite constants, a graded integral isomorphism
modulo all constants with a positive degree-one height scale has scale one by F1. Orienting
by its order sign gives a multiplicative collineation.
Stage II, Lemmas 6–11 of `notes/heights-function-fields.md`. -/
theorem signed_lines [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃ (s : ℤˣ) (u : PG k K ≃* PG l L),
      (∀ x, u x = (degOneEquiv φ hφ x) ^ (s : ℤ)) ∧ Lines u := by
  obtain ⟨hc', _, _, ⟨π, s⟩, horders, _⟩ := places_of_height hK hL exK exL _ hc h
  have ho := (horders (π, s)).mpr rfl
  let ψ := withSign φ s
  have hψ := withSign_graded hφ s
  let u := degOneEquiv ψ hψ
  have hu : ∀ x, u x = degOneEquiv φ hφ x ^ (s : ℤ) := degOne_withSign φ hφ s
  have hpos : Orders u (π, 1) := fun P x ↦ by
    rw [hu, ordClass_zpow, ho P x]
    simp only [← mul_assoc, sign_sq, Units.val_one]
  exact ⟨hc', s, u, hu, lines_of_positive_orders hK hL exK exL ψ hψ π hpos⟩

namespace Main

/-- A field isomorphism identifies the full groups of exact finite constant units. -/
private theorem comap_constants [Finite k] [Finite l] (exK : IsIntegrallyClosedIn k K)
    (exL : IsIntegrallyClosedIn l L) (σ : K ≃+* L) :
    (constUnits l L).comap (Units.map (σ : K →* L)) = constUnits k K := by
  rw [constUnits_eq_mu exK, constUnits_eq_mu exL]
  exact CommGroup.comap_torsion_of_injective (Units.map_injective σ.injective)

/-- In degree one, an inducing pair sends the class of each representative to the class of
its signed field image. -/
private theorem degOne_of_induces {φ : MilnorKRel H ≃+* MilnorKRel J}
    (hφ : IsGraded φ.toRingHom) {g : (K ≃+* L) × ℤˣ} (hg : Induces g φ) (x : Kˣ) :
    degOneEquiv φ hφ (x : Kˣ ⧸ H) =
      (↑(Units.map (g.1 : K →* L) x ^ (g.2 : ℤ)) : Lˣ ⧸ J) :=
  degOneEquiv_eq_of_apply_ι φ hφ (Uniqueness.induces_ι hg x)

/-- If the field map identifies the specified subgroups, agreement on the degree-one classes
of all representatives makes the signed field map induce the relative Milnor isomorphism. -/
private theorem induces_of_degOne (φ : MilnorKRel H ≃+* MilnorKRel J)
    (hφ : IsGraded φ.toRingHom) (g : (K ≃+* L) × ℤˣ)
    (hsub : J.comap (Units.map (g.1 : K →* L)) = H)
    (h : ∀ x : Kˣ, degOneEquiv φ hφ (x : Kˣ ⧸ H) =
      (↑(Units.map (g.1 : K →* L) x ^ (g.2 : ℤ)) : Lˣ ⧸ J)) : Induces g φ := by
  refine ⟨hsub, ?_⟩
  rcases Int.units_eq_one_or g.2 with hs | hs
  · rw [ite_eq_left hs]
    exact eq_mapEquiv_of_apply_ι hsub fun x ↦ by
      rw [apply_ι_ofMul φ hφ, h x, hs, Units.val_one, zpow_one]
      rfl
  · rw [ite_eq_right (hs ▸ (by decide : (-1 : ℤˣ) ≠ 1))]
    exact eq_trans_negDeg_of_apply_ι hsub fun x ↦ by
      rw [apply_ι_ofMul φ hφ, h x, hs, Units.val_neg, Units.val_one, zpow_neg_one]
      rfl

/-- On the full-constant quotients, removing the inducing sign gives the projective action
of the field map. -/
private theorem represents_of_induces
    {φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L)}
    (hφ : IsGraded φ.toRingHom) {g : (K ≃+* L) × ℤˣ} (hg : Induces g φ)
    {u : PG k K ≃* PG l L} (hu : ∀ x, u x = degOneEquiv φ hφ x ^ (g.2 : ℤ)) :
    Represents u g.1 := by
  intro x
  refine ⟨Units.map (g.1 : K →* L) x, rfl, ?_⟩
  rw [hu, degOne_of_induces hφ hg]
  change (QuotientGroup.mk' _ (_ ^ _) ^ _) = _
  rw [map_zpow, apply_sign_twice]
  rfl

/-- For a graded isomorphism of integral Milnor rings modulo the exact finite constant units,
an inducing pair transports places and matches orders with its grading sign. -/
private theorem orders_of_induces
    [Finite k] [Finite l] (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    {φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L)}
    (hφ : IsGraded φ.toRingHom) {g : (K ≃+* L) × ℤˣ} (hg : Induces g φ) :
    ∃ π : Place k K ≃ Place l L, Orders (degOneEquiv φ hφ) (π, g.2) := by
  obtain ⟨θ, hθ⟩ := field_constants exK exL g.1
  refine ⟨Place.equivOfRingEquiv θ g.1 hθ, fun P z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  rw [degOne_of_induces hφ hg, ordClass_mk, ordClass_mk, Units.val_zpow_eq_zpow_val,
    Place.ord_zpow]
  simp

end Main

open Main in
/-- For one-variable function fields over exact finite constants, a graded integral Milnor
isomorphism modulo all constants scaling the pole height in degree one by a positive factor
has scale one. Exactly one pair of a field isomorphism and a grading sign induces the given
graded isomorphism.
Stage II, Lemmas 12 and 14 of `notes/heights-function-fields.md`. -/
theorem full_reconstruction [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by
  obtain ⟨hc', s, u, hu, hlines⟩ := signed_lines hK hL exK exL φ hφ hc h
  obtain ⟨σ, hσ, hσuniq⟩ := field_of_lines hK u hlines
  have hind : Induces (σ, s) φ := by
    apply induces_of_degOne φ hφ (σ, s) (comap_constants exK exL σ)
    intro x
    obtain ⟨y, hy, hxy⟩ := hσ x
    have he : y = Units.map (σ : K →* L) x := Units.ext hy
    subst y
    have hz := congrArg (fun z : PG l L ↦ z ^ (s : ℤ)) ((hu _).symm.trans hxy)
    rw [apply_sign_twice] at hz
    exact hz.trans (map_zpow (QuotientGroup.mk' (constUnits l L))
      (Units.map (σ : K →* L) x) (s : ℤ)).symm
  refine ⟨hc', (σ, s), hind, fun g hg ↦ ?_⟩
  obtain ⟨_, _, _, a, ha, _⟩ := places_of_height hK hL exK exL _ hc h
  obtain ⟨π, hπ⟩ := orders_of_induces exK exL hφ hind
  obtain ⟨π', hπ'⟩ := orders_of_induces exK exL hφ hg
  have hs : g.2 = s := congrArg Prod.snd (((ha _).mp hπ').trans ((ha _).mp hπ).symm)
  exact Prod.ext (hσuniq g.1 (represents_of_induces hφ hg (by simpa only [hs] using hu))) hs

namespace Main

/-- For one-variable function fields over exact finite constants, a graded integral Milnor
isomorphism modulo subgroups of constant units whose degree-one map scales pole height
descends to the full-constant quotients. Matched degree-one representatives give matched
classes in the full quotients, and the scale is the same. -/
private theorem descend [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (φ : MilnorKRel H ≃+* MilnorKRel J)
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (h : Scales hK hL hH hJ (degOneEquiv φ hφ) c) :
    ∃ (f : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
      (hf : IsGraded f.toRingHom),
      Scales hK hL le_rfl le_rfl (degOneEquiv f hf) c ∧
      ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ J) →
        degOneEquiv f hf (x : PG k K) = (y : PG l L) := by
  have hdesc : ∃ (f : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
      (hf : IsGraded f.toRingHom),
      ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ J) →
        degOneEquiv f hf (x : PG k K) = (y : PG l L) := by
    rw [show constUnits k K = Mu K from constUnits_eq_mu exK,
      show constUnits l L = Mu L from constUnits_eq_mu exL]
    exact quotient_roots φ hφ ((constUnits_eq_mu exK) ▸ hH) ((constUnits_eq_mu exL) ▸ hJ)
  obtain ⟨f, hf, hrep⟩ := hdesc
  refine ⟨f, hf, ?_, hrep⟩
  intro z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (degOneEquiv φ hφ (x : Kˣ ⧸ H))
  have he := h (x : Kˣ ⧸ H)
  rw [← hy, poleHeight_mk, poleHeight_mk] at he
  rw [hrep x y hy.symm, poleHeight_mk, poleHeight_mk]
  exact he

/-- Assume `K` is a one-variable function field over `k` and `H ≤ constUnits k K`.
Let a pair `(σ, s)` induce the graded map modulo all base-field units, with `σ` carrying
`H` onto `J`. If the graded map modulo `H` and `J` is compatible on degree-one
representatives with the full-quotient map, then `(σ, s)` induces it as well. -/
private theorem remove_twist (hK : IsFunctionField k K) (hH : H ≤ constUnits k K)
    (φ : MilnorKRel H ≃+* MilnorKRel J) (hφ : IsGraded φ.toRingHom)
    (f : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
    (hf : IsGraded f.toRingHom)
    (hrep : ∀ (x : Kˣ) (y : Lˣ), degOneEquiv φ hφ (x : Kˣ ⧸ H) = (y : Lˣ ⧸ J) →
      degOneEquiv f hf (x : PG k K) = (y : PG l L))
    {g : (K ≃+* L) × ℤˣ} (hg : Induces g f)
    (hmatch : J.comap (Units.map (g.1 : K →* L)) = H) : Induces g φ := by
  let ψ := withSign (mapEquiv g.1 hmatch) g.2
  have hgψ : Induces g ψ := ⟨hmatch, rfl⟩
  have hψ := withSign_graded (φ := mapEquiv g.1 hmatch) (isGraded_mapEquiv g.1 hmatch) g.2
  let α := φ.trans ψ.symm
  have hα : IsGraded α.toRingHom := hφ.comp hψ.symm
  have hid := no_twist hK hH α hα (fun x y hxy ↦ by
    let z := Units.map (g.1 : K →* L) y ^ (g.2 : ℤ)
    have hι := apply_ι_ofMul α hα (x : Kˣ ⧸ H)
    rw [hxy] at hι
    have hφψ : φ (ι H (.ofMul (x : Kˣ ⧸ H))) = ψ (ι H (.ofMul (y : Kˣ ⧸ H))) := by
      simpa only [α, RingEquiv.trans_apply, RingEquiv.apply_symm_apply] using congrArg ψ hι
    have hxz : degOneEquiv φ hφ (x : Kˣ ⧸ H) = (z : Lˣ ⧸ J) :=
      degOneEquiv_eq_of_apply_ι φ hφ (hφψ.trans (Uniqueness.induces_ι hgψ y))
    exact (degOneEquiv f hf).injective ((hrep x z hxz).trans (degOne_of_induces hf hg y).symm))
  refine ⟨hmatch, RingEquiv.ext fun x ↦ ?_⟩
  change φ x = ψ x
  simpa only [α, RingEquiv.trans_apply, RingEquiv.apply_symm_apply, RingEquiv.refl_apply]
    using congrArg ψ (DFunLike.congr_fun hid x)

end Main

open Main in
/-- Theorem F2 of `notes/heights-function-fields.md`. For one-variable function fields over
their exact finite constant fields, a graded isomorphism of the integral Milnor rings modulo
subgroups of constants that scales the pole-degree height in degree one by a positive factor
has factor one. Exactly one pair of a field isomorphism and a grading sign induces the given
graded isomorphism. The field isomorphism identifies the subgroups, and the sign acts by its
`n`th power on degree `n`. -/
theorem reconstruction [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (φ : MilnorKRel H ≃+* MilnorKRel J)
    (hφ : IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : Scales hK hL hH hJ (degOneEquiv φ hφ) c) :
    c = 1 ∧ ∃! g : (K ≃+* L) × ℤˣ, Induces g φ := by
  obtain ⟨f, hf, hh, hrep⟩ := descend hK hL exK exL hH hJ φ hφ h
  obtain ⟨hc', g, hg, huniq⟩ := full_reconstruction hK hL exK exL f hf hc hh
  have hmu := constUnits_eq_mu exL
  let e := Units.map (algebraMap l L : l →* L)
  let : Finite (Mu L) := hmu ▸ Finite.of_surjective e.rangeRestrict e.rangeRestrict_surjective
  have hmatch := subgroups_match_finite g.1 (degOneEquiv φ hφ)
    ((constUnits_eq_mu exK) ▸ hH) (hmu ▸ hJ)
  refine ⟨hc', g, remove_twist hK hH φ hφ f hf hrep hg hmatch, fun g' hg' ↦ ?_⟩
  exact huniq g' (induces_of_degOne f hf g' (comap_constants exK exL g'.1)
    fun x ↦ hrep x _ (degOne_of_induces hφ hg' x))

/-- For one-variable function fields over their exact finite constant fields, a graded
isomorphism of the integral Milnor rings modulo subgroups of the respective constant units
that preserves pole height in degree one has exactly one inducing pair of a field isomorphism
and a grading sign. -/
theorem reconstruction_height_preserving [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (φ : MilnorKRel H ≃+* MilnorKRel J)
    (hφ : IsGraded φ.toRingHom) (h : Scales hK hL hH hJ (degOneEquiv φ hφ) 1) :
    ∃! g : (K ≃+* L) × ℤˣ, Induces g φ :=
  (reconstruction hK hL exK exL hH hJ φ hφ zero_lt_one h).2

namespace Main

/-- The bottom-subgroup equivalences transport signed field maps to the absolute Milnor rings. -/
private theorem bot_signed_map (g : (K ≃+* L) × ℤˣ)
    (h : (⊥ : Subgroup Lˣ).comap (Units.map ((g.1 : K →+* L) : K →* L)) = ⊥) :
    ((MilnorKRel.botEquiv K).symm.trans (withSign (mapEquiv g.1 h) g.2)).trans
        (MilnorKRel.botEquiv L) =
      if g.2 = 1 then MilnorK.mapEquiv g.1
        else (MilnorK.mapEquiv g.1).trans (MilnorK.negDeg L) := by
  apply RingEquiv.toRingHom_injective
  apply MilnorK.ringHom_ext
  intro x
  change (MilnorKRel.botEquiv L)
      (withSign (mapEquiv g.1 h) g.2 ((MilnorKRel.botEquiv K).symm (MilnorK.ι K (.ofMul x)))) =
    (if g.2 = 1 then MilnorK.mapEquiv g.1 else (MilnorK.mapEquiv g.1).trans (MilnorK.negDeg L))
      (MilnorK.ι K (.ofMul x))
  rw [botEquiv_symm_ι, withSign]
  split
  · rw [mapEquiv_ι, botEquiv_ι, MilnorK.mapEquiv_ι]
    rfl
  · rw [trans_negDeg_mapEquiv_ι, botEquiv_ι, MilnorK.trans_negDeg_mapEquiv_ι]
    rfl

end Main

open Main in
/-- Theorem F2 for absolute integral Milnor rings of one-variable function fields over exact
finite constants. A graded isomorphism scaling the pole degree of units through its degree-one
action by a positive factor has factor one. Exactly one pair of a field isomorphism and a
grading sign induces it. -/
theorem reconstruction_absolute [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (φ : MilnorK K ≃+* MilnorK L) (hφ : MilnorK.IsGraded φ.toRingHom) {c : ℝ} (hc : 0 < c)
    (h : ∀ x : Kˣ, (Divisor.degree (Divisor.poles hL (MilnorK.degOneEquiv φ hφ x)) : ℝ) =
      c * (Divisor.degree (Divisor.poles hK x) : ℝ)) :
    c = 1 ∧ ∃! g : (K ≃+* L) × ℤˣ, φ = if g.2 = 1 then MilnorK.mapEquiv g.1
      else (MilnorK.mapEquiv g.1).trans (MilnorK.negDeg L) := by
  let ψ := (MilnorKRel.botEquiv K).trans (φ.trans (MilnorKRel.botEquiv L).symm)
  have hψ : IsGraded ψ.toRingHom := by
    apply isGraded_of_mem_grade_one
    intro a
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective a.toMul
    rw [show a = .ofMul (x : Kˣ ⧸ (⊥ : Subgroup Kˣ)) from Additive.toMul.injective hx.symm]
    change (MilnorKRel.botEquiv L).symm (φ (MilnorKRel.botEquiv K (ι ⊥ (.ofMul _)))) ∈ _
    rw [botEquiv_ι]
    exact toRel_mem_grade (H := ⊥) (hφ 1 _ (MilnorK.ι_mem_grade_one _))
  have hh : Scales hK hL bot_le bot_le (degOneEquiv ψ hψ) c := by
    intro q
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    have he := degOneEquiv_eq_of_apply_ι ψ hψ (x := (x : Kˣ ⧸ (⊥ : Subgroup Kˣ)))
      (y := (MilnorK.degOneEquiv φ hφ x : Lˣ ⧸ (⊥ : Subgroup Lˣ))) (by
        simp [ψ, MilnorK.apply_ι_ofMul φ hφ])
    rw [he, poleHeight_mk, poleHeight_mk]
    exact h x
  obtain ⟨hc', hu⟩ := reconstruction hK hL exK exL bot_le bot_le ψ hψ hc hh
  refine ⟨hc', (existsUnique_congr fun g ↦ ?_).mp hu⟩
  constructor
  · rintro ⟨hsub, hg⟩
    change ψ = withSign (mapEquiv g.1 hsub) g.2 at hg
    have he := bot_signed_map g hsub
    rw [← hg] at he
    exact (RingEquiv.ext fun x ↦ by simp [ψ]).symm.trans he
  · intro hg
    have hsub : (⊥ : Subgroup Lˣ).comap (Units.map (g.1 : K →* L)) = ⊥ :=
      (MonoidHom.comap_bot _).trans (MonoidHom.ker_eq_bot _ (Units.map_injective g.1.injective))
    refine ⟨hsub, RingEquiv.ext fun z ↦ (MilnorKRel.botEquiv L).injective ?_⟩
    rw [← bot_signed_map g hsub] at hg
    simpa [ψ, withSign] using DFunLike.congr_fun hg (MilnorKRel.botEquiv K z)

namespace Main

/-- An isomorphism of one-variable function fields compatible with a base-field isomorphism
preserves pole-divisor degree via the induced place bijection. -/
private theorem degree_poles_map (hK : IsFunctionField k K) (hL : IsFunctionField l L)
    (θ : k ≃+* l) (σ : K ≃+* L)
    (hθ : ∀ a, σ (algebraMap k K a) = algebraMap l L (θ a)) (x : Kˣ) :
    Divisor.degree (Divisor.poles hL (Units.map (σ : K →* L) x)) =
      Divisor.degree (Divisor.poles hK x) := by
  rw [← Divisor.degree_domCongr_equivOfRingEquiv θ σ hθ (Divisor.poles hK x)]
  congr 1
  refine WeilDivisor.ext fun Q ↦ ?_
  obtain ⟨P, rfl⟩ := (Place.equivOfRingEquiv θ σ hθ).surjective Q
  simp only [WeilDivisor.coeff, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]
  rw [← WeilDivisor.coeff, ← WeilDivisor.coeff, Divisor.coeff_poles, Divisor.coeff_poles]
  simp

/-- Taking a signed power in a one-variable function field leaves pole degree unchanged
by the product formula. -/
private theorem degree_poles_sign (hL : IsFunctionField l L) (y : Lˣ) (s : ℤˣ) :
    Divisor.degree (Divisor.poles hL (y ^ (s : ℤ))) = Divisor.degree (Divisor.poles hL y) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [Units.val_neg, Units.val_one, zpow_neg_one, Divisor.poles_eq_zeros_inv, inv_inv,
      Divisor.degree_zeros_eq_degree_poles]

end Main

open Main in
/-- For one-variable function fields over exact finite constants, a field isomorphism identifying
the given subgroups of constant units and a grading sign induce a graded integral Milnor
isomorphism preserving pole height in degree one.
Stage II, Lemma 14 of `notes/heights-function-fields.md`. -/
theorem inducing_isometry [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L)
    (hH : H ≤ constUnits k K) (hJ : J ≤ constUnits l L) (g : (K ≃+* L) × ℤˣ)
    (hsub : J.comap (Units.map (g.1 : K →* L)) = H) :
    ∃ (φ : MilnorKRel H ≃+* MilnorKRel J) (hφ : IsGraded φ.toRingHom),
      Induces g φ ∧ Scales hK hL hH hJ (degOneEquiv φ hφ) 1 := by
  let φ := withSign (mapEquiv g.1 hsub) g.2
  have hφ := withSign_graded (φ := mapEquiv g.1 hsub) (isGraded_mapEquiv g.1 hsub) g.2
  have hg : Induces g φ := ⟨hsub, rfl⟩
  obtain ⟨θ, hθ⟩ := field_constants exK exL g.1
  refine ⟨φ, hφ, hg, fun q ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  rw [degOne_of_induces hφ hg, poleHeight_mk, poleHeight_mk, one_mul,
    degree_poles_sign, degree_poles_map hK hL θ g.1 hθ]

open Main in
/-- Over exact finite constants, a graded isomorphism of the integral Milnor rings modulo all
constants preserving pole height in degree one exists exactly when the one-variable function
fields are isomorphic as fields. -/
theorem height_preserving_full_constants_iff [Finite k] [Finite l] (hK : IsFunctionField k K)
    (hL : IsFunctionField l L) (exK : IsIntegrallyClosedIn k K) (exL : IsIntegrallyClosedIn l L) :
    (∃ (φ : MilnorKRel (constUnits k K) ≃+* MilnorKRel (constUnits l L))
      (hφ : IsGraded φ.toRingHom), Scales hK hL le_rfl le_rfl (degOneEquiv φ hφ) 1) ↔
      Nonempty (K ≃+* L) := by
  constructor
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨g, _, _⟩ := reconstruction_height_preserving hK hL exK exL le_rfl le_rfl φ hφ h
    exact ⟨g.1⟩
  · rintro ⟨σ⟩
    obtain ⟨φ, hφ, _, h⟩ :=
      inducing_isometry hK hL exK exL le_rfl le_rfl (σ, 1) (comap_constants exK exL σ)
    exact ⟨φ, hφ, h⟩

end MilnorAlgDep.Heights.FunctionField
