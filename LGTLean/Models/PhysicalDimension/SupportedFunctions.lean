/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# The dimension of a space of functions with a prescribed support

Let `ι` be a finite set and `P` a property of its elements. The functions `ψ : ι → ℂ` with
`ψ x = 0` wherever `P x` fails form a vector space of dimension `#{x | P x}`. This file mentions
no gauge theory. It is used to count the states that satisfy the Gauss laws in a basis in which
these are diagonal.

## Main results

* `LGT.finrank_eq_card_of_mem_iff`
-/

namespace LGT

/-- Let `S` be a subspace of the functions on a finite set `ι` such that `ψ ∈ S` if and only if
`ψ x = 0` for all `x` for which `P x` fails. Then `dim S = #{x | P x}`. -/
theorem finrank_eq_card_of_mem_iff {ι : Type*} [Finite ι] {S : Submodule ℂ (ι → ℂ)} {P : ι → Prop}
    (hS : ∀ ψ, ψ ∈ S ↔ ∀ x, ¬ P x → ψ x = 0) : Module.finrank ℂ S = Nat.card {x // P x} := by
  classical
  cases nonempty_fintype ι
  let e : S ≃ₗ[ℂ] ({x // P x} → ℂ) :=
    { toFun := fun ψ x ↦ ψ.1 x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun φ ↦ ⟨fun x ↦ if h : P x then φ ⟨x, h⟩ else 0,
        (hS _).2 fun _ hx ↦ dite_eq_right hx⟩
      left_inv := fun ψ ↦ Subtype.ext <| funext fun x ↦ by
        by_cases h : P x
        · simp [h]
        · simp [h, (hS _).1 ψ.2 x h]
      right_inv := fun φ ↦ funext fun x ↦ by simp [x.2] }
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]

end LGT
