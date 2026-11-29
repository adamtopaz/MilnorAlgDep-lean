module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Interpolation in a subfield

Descent from powers of integer translates via interpolation (Lemma 11 of `notes/heights.md`).
-/

@[expose] public section

set_option autoImplicit false

namespace MilnorAlgDep.Heights

open NumberField

variable {N : Type*} [Field N] [NumberField N]

/-- An element belongs to a subfield when the prescribed powers of its consecutive integer
translates belong to the subfield. Part of Lemma 11 of `notes/heights.md` (package W7). -/
theorem translates_descend (S : Subfield N) {z : N} {m : ℕ} (hm : 0 < m)
    (h : ∀ j : Fin (m + 1), (z + (j.val : N)) ^ m ∈ S) : z ∈ S := by
  let nodes : Finset (Fin (m + 1)) := Finset.univ
  let v (j : Fin (m + 1)) : S := j.val
  let values (j : Fin (m + 1)) : S := ⟨_, h j⟩
  let Q := Lagrange.interpolate nodes v values
  let P : Polynomial N := (Polynomial.X + Polynomial.C z) ^ m
  have hv : Set.InjOn v nodes :=
    (Nat.cast_injective.comp Fin.val_injective).injOn
  have hP : P = Q.map S.subtype := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq nodes
      (v := fun j ↦ (j.val : N)) (Nat.cast_injective.comp Fin.val_injective).injOn ?_ ?_ ?_
    · have hlt : (m : WithBot ℕ) < ((m + 1 : ℕ) : WithBot ℕ) := by
        exact_mod_cast Nat.lt_succ_self m
      simpa [P, Polynomial.degree_pow, nodes] using hlt
    · rw [Polynomial.degree_map]
      exact Lagrange.degree_interpolate_lt values hv
    · intro j hj
      have hQ : Q.eval (v j) = values j := Lagrange.eval_interpolate_at_node values hv hj
      change P.eval (S.subtype (v j)) = (Q.map S.subtype).eval (S.subtype (v j))
      rw [Polynomial.eval_map_apply, hQ]
      simp [P, v, values, add_comm]
  have hc := congrArg (fun p : Polynomial N ↦ p.coeff (m - 1)) hP
  change ((Polynomial.X + Polynomial.C z) ^ m).coeff (m - 1) =
    (Q.map S.subtype).coeff (m - 1) at hc
  have hsub : m - (m - 1) = 1 := by omega
  rw [Polynomial.coeff_X_add_C_pow, hsub, pow_one, Nat.choose_symm hm,
    Nat.choose_one_right, Polynomial.coeff_map] at hc
  have hmul : z * (m : N) ∈ S := hc.symm ▸ (Q.coeff (m - 1)).property
  have hdiv := S.div_mem hmul (show (m : N) ∈ S from (m : S).property)
  rwa [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hm.ne')] at hdiv

end MilnorAlgDep.Heights
