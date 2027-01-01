/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Support
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A zero-sum phase on every nontrivial finite alphabet

A cyclic ordering of the alphabet suffices, regardless of any other
algebraic structure.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

/-- Uniformly distributed roots of unity as a balanced phase. -/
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
