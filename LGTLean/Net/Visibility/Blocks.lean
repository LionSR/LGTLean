/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Flow
import LGTLean.Net.Routing.Near
import LGTLean.Net.SpectralFlow.BlockCircuit

/-!
# Cells of bounded diameter

Let `V` be a finite set of sites with an integer-valued pseudodistance `g.dist`. The circuit
geometry `blocks g t` has as cells all nonempty sets of sites of diameter at most `t`, each of
cost one. This file compares it with two conditions on a general circuit geometry `Γ`.

* `RangeBound Γ g t`: every cell has diameter at most `t`, and every cell of cost zero has
  diameter zero. It holds for `blocks g t`.
* `HasBlocks Γ P`: every cell is nonempty, and every nonempty set `S` with `P S` is a cell of cost
  at most one. If this holds for the sets of diameter at most `t` (`Small g t`), and if `A x y`
  implies `g.dist x y ≤ t`, then it holds for the sets `{x, y}` with `A x y` (`Pair A`).

## Main results

* `ManyBody.Visibility.range_blocks`, `ManyBody.Visibility.pairs_of_blocks`.
-/

open ManyBody.SpectralFlow.Regional ManyBody.Routing

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℝ} {m t : ℕ}
  {g : ManyBody.SpectralFlow.Geometry V D m} {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop}

/-- The geometry whose cells are the nonempty sets of diameter at most `t`, all of cost one,
satisfies `RangeBound` with the constant `t`. -/
theorem range_blocks (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ) :
    RangeBound (blocks g t) g t := by
  refine ⟨blocks_diameter _ _, fun b h ↦ ?_⟩
  rw [blocks_cost] at h
  contradiction

/-- If every nonempty set of diameter at most `t` is a cell of cost at most one, and related sites
`A x y` are at distance at most `t`, then every set `{x, y}` with `A x y` is a cell of cost at
most one. -/
theorem pairs_of_blocks (hΓ : HasBlocks Γ (Small g t))
    (h : ∀ x y, A x y → g.dist x y ≤ t) : HasBlocks Γ (Pair A) := by
  refine ⟨hΓ.nonempty, ?_⟩
  rintro _ ⟨i, j, hij, rfl⟩ hn
  refine hΓ.gate _ ?_ hn
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact h _ _ hij | exact (g.refl _).trans_le (Nat.zero_le _) |
      exact (g.symm _ _).trans_le (h _ _ hij)

end ManyBody.Visibility

end
