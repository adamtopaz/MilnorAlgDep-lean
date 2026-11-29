module

public import Mathlib.NumberTheory.NumberField.Units.Basic
public import MilnorAlgDep.Heights.Defs

/-!
# The power lift

The power map that removes the dependence on a root-of-unity lift (Lemma 10 of
`notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

omit [NumberField L] in
private theorem PowerMap.pow_torsionOrder {x : Lˣ} (hx : x ∈ Mu L) :
    x ^ NumberField.Units.torsionOrder L = 1 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion x).mp hx)
  have hint (z : Lˣ) (hz : z ^ n = 1) : IsIntegral ℤ (z : L) :=
    IsIntegral.of_pow hn (by simpa only [← Units.val_pow_eq_pow_val, hz, Units.val_one]
      using (isIntegral_one : IsIntegral ℤ (1 : L)))
  let a : 𝓞 L := ⟨(x : L), hint x hpow⟩
  let b : 𝓞 L := ⟨(↑x⁻¹ : L), hint x⁻¹ (by rw [inv_pow, hpow, inv_one])⟩
  let t := Units.mkOfMulEqOne a b (by ext; exact x.mul_inv)
  have ht : t ∈ NumberField.Units.torsion L := by
    apply (CommGroup.mem_torsion t).mpr
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by ext; exact congrArg Units.val hpow⟩
  have he := NumberField.Units.pow_torsionOrder_eq_one L ht
  exact Units.ext (congrArg (fun z : (𝓞 L)ˣ ↦ ((z : 𝓞 L) : L)) he)

-- Keep both number-field instances in the frozen interface.
set_option linter.unusedSectionVars false in
/-- Raising a representative of the image class to the order of the target root group gives a
well-defined multiplicative lift. Part of Lemma 10 of `notes/heights.md` (package W7). -/
theorem power_lift (u : G K ≃* G L) :
    ∃ T : Kˣ →* Lˣ, ∀ (x : Kˣ) (y : Lˣ), u (x : G K) = (y : G L) →
      T x = y ^ NumberField.Units.torsionOrder L := by
  let f : Lˣ →* Lˣ := powMonoidHom (NumberField.Units.torsionOrder L)
  have hf : Mu L ≤ f.ker := fun _ hx ↦ PowerMap.pow_torsionOrder hx
  let F := QuotientGroup.lift (Mu L) f hf
  refine ⟨F.comp (u.toMonoidHom.comp (QuotientGroup.mk' (Mu K))), ?_⟩
  intro x y hxy
  change F (u (x : G K)) = _
  rw [hxy, QuotientGroup.lift_mk]
  rfl

end MilnorAlgDep.Heights
