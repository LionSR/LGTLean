/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Support
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Functions of modulus one with zero sum

On every finite set with at least two elements there is a function `f` to the unit circle with
`∑ i, f i = 0`: number the elements by `ZMod n` and take the `n`-th roots of unity. The diagonal
matrix of a function of modulus one is unitary.

For a finite group `G` this gives a unitary function of a group-valued variable with mean zero
over `G`. It need not be a character, so it exists also when `G` is perfect.

## Main results

* `ManyBody.ThreeRegions.balanced`: existence of the function.
* `ManyBody.ThreeRegions.phase_unitary`: its diagonal matrix is unitary.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

/-- On a finite type with at least two elements there is a complex function of modulus one with
sum zero. -/
theorem balanced (T : Type*) [Fintype T] [Nontrivial T] :
    ∃ f : T → ℂ, (∀ i, ‖f i‖ = 1) ∧ ∑ i, f i = 0 := by
  let n := Fintype.card T
  have hn : 1 < n := Fintype.one_lt_card
  let : NeZero n := ⟨by omega⟩
  let e : T ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  refine ⟨fun x ↦ ZMod.stdAddChar (e x), fun i ↦ ?_, ?_⟩
  · exact Circle.norm_coe (ZMod.toCircle (e i))
  rw [Equiv.sum_comp e ZMod.stdAddChar, AddChar.sum_eq_zero_iff_ne_zero]
  intro he
  obtain ⟨i, j, h⟩ := exists_pair_ne T
  refine h (e.injective (ZMod.injective_stdAddChar ?_))
  rw [he]
  rfl

/-- The diagonal matrix of a function of modulus one is unitary. -/
theorem phase_unitary {T : Type*} [Fintype T] [DecidableEq T] {f : T → ℂ}
    (h : ∀ i, ‖f i‖ = 1) : diagonal f ∈ unitary (Matrix T T ℂ) := by
  change diagonal f ∈ unitaryGroup T ℂ
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
    diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext i
  simpa [h i] using Complex.mul_conj' (f i)

end ManyBody.ThreeRegions

end
