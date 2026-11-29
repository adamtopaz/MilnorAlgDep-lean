module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import MilnorAlgDep.TheoremA

/-!
# A generic ultrapower for a polynomial pair

This file is not in the blueprint. It constructs the ultrapowers used in the polynomial-pair
lemma and verifies the hypotheses of Blueprint Theorem A.
-/

@[expose] public section

namespace MilnorAlgDep.Kronecker.PolynomialPair

open Filter MvPolynomial

variable {k l : Type*} [Field k] [Field l]

theorem finite_fiber (β : kˣ →* lˣ) (hβ : (β.ker : Set kˣ).Finite) (b : lˣ) :
    {a : kˣ | β a = b}.Finite := by
  by_cases h : ∃ a, β a = b
  · obtain ⟨a, ha⟩ := h
    refine Set.Finite.of_injOn (f := fun x ↦ x / a) (fun x hx ↦ ?_)
      (fun x y _ _ hxy ↦ div_left_injective hxy) hβ
    change β x = b at hx
    change β (x / a) = 1
    rw [map_div, hx, ha, div_self']
  · convert Set.finite_empty using 1
    ext x
    exact iff_false_intro fun hx ↦ h ⟨x, hx⟩

theorem infinite_unit_image [CharZero k] (β : kˣ →* lˣ)
    (hβ : (β.ker : Set kˣ).Finite) : (Set.range fun a ↦ (β a : l)).Infinite := by
  have hk : Infinite kˣ := by
    refine Infinite.of_injective (fun n : ℕ ↦ Units.mk0 ((n : k) + 1) ?_) ?_
    · exact_mod_cast Nat.succ_ne_zero n
    · intro n m h
      exact Nat.cast_injective (R := k) (add_right_cancel (congrArg Units.val h))
  intro h
  have h' : (Set.range β).Finite := by
    refine Set.Finite.of_injOn (f := Units.val) ?_ Units.val_injective.injOn h
    rintro _ ⟨x, rfl⟩
    exact ⟨x, rfl⟩
  have : Finite kˣ := (β.finite_iff_finite_ker_range).2 ⟨hβ, h'⟩
  exact not_finite kˣ

theorem exists_eval_pair_ne_zero (β : kˣ →* lˣ)
    (hβ : (Set.range fun a ↦ (β a : l)).Infinite) {G : MvPolynomial (Fin 2) l}
    (hG : G ≠ 0) : ∃ ab : kˣ × kˣ, eval ![(β ab.1 : l), (β ab.2 : l)] G ≠ 0 := by
  by_contra! hz
  apply hG
  refine MvPolynomial.funext_set (fun _ ↦ Set.range fun a ↦ (β a : l)) (fun _ ↦ hβ)
    (q := 0) fun v hv ↦ ?_
  obtain ⟨a, ha⟩ := hv 0 (Set.mem_univ _)
  obtain ⟨b, hb⟩ := hv 1 (Set.mem_univ _)
  have he : v = ![(β a : l), (β b : l)] := by
    ext i
    fin_cases i <;> simp [ha, hb]
  rw [he, map_zero]
  exact hz (a, b)

theorem exists_generic_ultrafilter (β : kˣ →* lˣ)
    (hβ : (Set.range fun a ↦ (β a : l)).Infinite) :
    ∃ U : Ultrafilter (kˣ × kˣ), ∀ G : MvPolynomial (Fin 2) l, G ≠ 0 →
      ∀ᶠ ab in (U : Filter (kˣ × kˣ)), eval ![(β ab.1 : l), (β ab.2 : l)] G ≠ 0 := by
  classical
  let S (G : MvPolynomial (Fin 2) l) :=
    {ab : kˣ × kˣ | eval ![(β ab.1 : l), (β ab.2 : l)] G ≠ 0}
  let T := S '' {G | G ≠ 0}
  have hT (A : Finset (Set (kˣ × kˣ))) (hA : (A : Set _) ⊆ T) :
      (⋂₀ (A : Set (Set (kˣ × kˣ)))).Nonempty := by
    have hrep (s : A) : ∃ G : MvPolynomial (Fin 2) l, G ≠ 0 ∧ S G = s.val :=
      hA s.property
    choose G hG hs using hrep
    obtain ⟨ab, hab⟩ := exists_eval_pair_ne_zero β hβ
      (Finset.prod_ne_zero_iff.2 fun s _ ↦ hG s : (∏ s : A, G s) ≠ 0)
    rw [map_prod, Finset.prod_ne_zero_iff] at hab
    refine ⟨ab, Set.mem_sInter.2 fun s hsA ↦ ?_⟩
    have hm : ab ∈ S (G ⟨s, hsA⟩) := hab ⟨s, hsA⟩ (Finset.mem_univ _)
    rw [hs] at hm
    exact hm
  obtain ⟨U, hU⟩ := Ultrafilter.exists_ultrafilter_of_finite_inter_nonempty T hT
  exact ⟨U, fun G hG ↦ hU ⟨G, hG, rfl⟩⟩

section Ultrapower

variable {I : Type*} (U : Ultrafilter I)

/-- The constant embedding of a field into its ultrapower. -/
def constHom (k : Type*) [Field k] : k →+* (U : Filter I).Germ k :=
  (Germ.coeRingHom _).comp (Pi.constRingHom I k)

/-- The subfield of constant germs in an ultrapower. -/
abbrev constants (k : Type*) [Field k] : Subfield ((U : Filter I).Germ k) :=
  (constHom U k).fieldRange

instance [CharZero k] : CharZero ((U : Filter I).Germ k) :=
  charZero_of_injective_ringHom (constHom U k).injective

theorem eval₂_constHom_germ (f : Fin 2 → I → l) (G : MvPolynomial (Fin 2) l) :
    eval₂ (constHom U l) (fun j ↦ (f j : (U : Filter I).Germ l)) G =
      ((fun i ↦ eval (fun j ↦ f j i) G) : (U : Filter I).Germ l) := by
  let e := eval₂Hom (Pi.constRingHom I l) f
  have h (i : I) : (Pi.evalRingHom (fun _ ↦ l) i).comp e = eval (fun j ↦ f j i) := by
    apply MvPolynomial.ringHom_ext <;> simp [e, eval]
  have hg : e G = fun i ↦ eval (fun j ↦ f j i) G := by
    funext i
    exact RingHom.congr_fun (h i) G
  rw [← hg]
  exact (eval₂_comp_left (Germ.coeRingHom (U : Filter I) : (I → l) →+* _) _ _ G).symm

theorem mem_constants_of_isAlgebraic (x : (U : Filter I).Germ l)
    (hx : IsAlgebraic (constants U l) x) : x ∈ constants U l := by
  obtain ⟨p, hp, hpx⟩ := hx
  let e := (constHom U l).rangeRestrictFieldEquiv
  let q : Polynomial l := p.map (e.symm : constants U l →+* l)
  have hq : q ≠ 0 := by
    intro hz
    apply hp (Polynomial.map_injective (e.symm : constants U l →+* l) e.symm.injective ?_)
    simpa only [Polynomial.map_zero] using hz
  have he : (constHom U l).comp (e.symm : constants U l →+* l) =
      algebraMap (constants U l) ((U : Filter I).Germ l) := by
    ext c
    exact (constHom U l).rangeRestrictFieldEquiv_apply_symm_apply c
  have hqx : Polynomial.eval₂ (constHom U l) x q = 0 := by
    simpa only [q, Polynomial.eval₂_map, he, ← Polynomial.aeval_def] using hpx
  revert hqx
  induction x using Germ.inductionOn with
  | _ f =>
    intro hqx
    have heval (i : I) : Polynomial.eval₂ (Pi.constRingHom I l) f q i =
        q.eval (f i) := by
      have hcomp : (Pi.evalRingHom (fun _ ↦ l) i).comp (Pi.constRingHom I l) =
          RingHom.id l := RingHom.ext fun _ ↦ rfl
      rw [← Polynomial.eval₂_id (x := f i), ← hcomp]
      exact q.hom_eval₂ (Pi.constRingHom I l) (Pi.evalRingHom (fun _ ↦ l) i) f
    have hz : ∀ᶠ i in (U : Filter I), q.IsRoot (f i) := by
      have hqg : Germ.coeRingHom (U : Filter I) (Polynomial.eval₂ (Pi.constRingHom I l) f q) =
          0 := by
        rw [Polynomial.hom_eval₂]
        exact hqx
      have h := Germ.coe_eq.1 hqg
      filter_upwards [h] with i hi
      change Polynomial.eval₂ (Pi.constRingHom I l) f q i = 0 at hi
      rwa [heval] at hi
    have hevent : ∀ᶠ i in (U : Filter I), ∃ c ∈ {c | q.IsRoot c}, f i = c :=
      hz.mono fun i hi ↦ ⟨f i, hi, rfl⟩
    obtain ⟨c, _, hc⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Polynomial.finite_setOfPred_isRoot hq)).1 hevent
    exact ⟨c, (Germ.coe_eq.2 hc).symm⟩

/-- The map from germs of units to units of germs. -/
def germToUnit (k : Type*) [Field k] :
    (U : Filter I).Germ kˣ →* ((U : Filter I).Germ k)ˣ where
  toFun x := Units.mk0 (x.map Units.val) (by
    induction x using Germ.inductionOn with
    | _ f =>
      intro h
      obtain ⟨i, hi⟩ := (Germ.coe_eq.1 h).exists
      exact (f i).ne_zero hi)
  map_one' := Units.ext rfl
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂
    apply Units.ext
    rfl

theorem germToUnit_coe (f : I → kˣ) :
    ((germToUnit U k f : ((U : Filter I).Germ k)ˣ) : (U : Filter I).Germ k) =
      ((fun i ↦ (f i : k)) : (U : Filter I).Germ k) := rfl

theorem germToUnit_bijective : Function.Bijective (germToUnit U k) := by
  constructor
  · intro x y
    induction x, y using Germ.inductionOn₂ with
    | _ f g =>
      intro h
      have he := congrArg Units.val h
      rw [germToUnit_coe, germToUnit_coe] at he
      exact Germ.coe_eq.2 ((Germ.coe_eq.1 he).mono
        fun _ hi ↦ Units.val_injective hi)
  · classical
    intro x
    obtain ⟨f, hf⟩ : ∃ f : I → k, (f : (U : Filter I).Germ k) = x.val :=
      Germ.inductionOn x.val fun f ↦ ⟨f, rfl⟩
    have hn : ∀ᶠ i in (U : Filter I), f i ≠ 0 := by
      rw [Ultrafilter.eventually_not]
      exact fun h ↦ x.ne_zero (hf ▸ Germ.coe_eq.2 h)
    let g (i : I) := if h : f i ≠ 0 then Units.mk0 (f i) h else 1
    refine ⟨(g : (U : Filter I).Germ kˣ), Units.ext ?_⟩
    rw [← hf, germToUnit_coe]
    exact Germ.coe_eq.2 (hn.mono fun i hi ↦ by simp [g, hi])

/-- Units in an ultrapower can be represented by pointwise units. -/
noncomputable def germUnitEquiv (k : Type*) [Field k] :
    (U : Filter I).Germ kˣ ≃* ((U : Filter I).Germ k)ˣ :=
  MulEquiv.ofBijective (germToUnit U k) (germToUnit_bijective U)

/-- Apply a homomorphism to representatives of units in the ultrapower. -/
noncomputable def ultrapowerMap (β : kˣ →* lˣ) :
    ((U : Filter I).Germ k)ˣ →* ((U : Filter I).Germ l)ˣ :=
  (germToUnit U l).comp <| (show (U : Filter I).Germ kˣ →* (U : Filter I).Germ lˣ from
    { toFun := Germ.map β
      map_one' := by
        change Germ.map β (↑(1 : kˣ) : (U : Filter I).Germ kˣ) =
          (↑(1 : lˣ) : (U : Filter I).Germ lˣ)
        rw [Germ.map_const, map_one]
      map_mul' := fun x y ↦ Germ.inductionOn₂ x y fun _ _ ↦
        Germ.coe_eq.2 (Filter.Eventually.of_forall fun _ ↦ map_mul β _ _) }).comp
    (germUnitEquiv U k).symm.toMonoidHom

theorem ultrapowerMap_germToUnit (β : kˣ →* lˣ) (f : I → kˣ) :
    ultrapowerMap U β (germToUnit U k f) = germToUnit U l (β ∘ f) := by
  change germToUnit U l (Germ.map β ((germUnitEquiv U k).symm (germUnitEquiv U k f))) = _
  rw [MulEquiv.symm_apply_apply, Germ.map_coe]

theorem ultrapowerMap_const (β : kˣ →* lˣ) (x : kˣ) :
    ultrapowerMap U β (Units.map (constHom U k).toMonoidHom x) =
      Units.map (constHom U l).toMonoidHom (β x) := by
  have h (x : kˣ) : germToUnit U k ((fun _ : I ↦ x) : (U : Filter I).Germ kˣ) =
      Units.map (constHom U k).toMonoidHom x := by
    apply Units.ext
    rw [germToUnit_coe]
    rfl
  have h' (y : lˣ) : germToUnit U l ((fun _ : I ↦ y) : (U : Filter I).Germ lˣ) =
      Units.map (constHom U l).toMonoidHom y := by
    apply Units.ext
    rw [germToUnit_coe]
    rfl
  rw [← h, ultrapowerMap_germToUnit]
  exact h' _

end Ultrapower

end MilnorAlgDep.Kronecker.PolynomialPair
