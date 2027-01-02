/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Flow
import LGTLean.Net.Routing.Fit
import LGTLean.Net.Routing.Near

/-!
# Light cone bounds for circuits of two-site gates

A circuit geometry is a family of cells on which gates act, each with a cost. In the geometry
`pairs V` the cells are the sets `{i, j}`, for all ordered pairs of sites, with cost one if
`i ≠ j` and zero if `i = j`. In `couplings A` only the pairs with `A i j` are allowed, for a
relation `A` on the sites.

Both satisfy the hypothesis `Fan Γ 2` on the size of cells: a cell has at most two sites, and a
cell of cost zero has one. If related sites are at distance at most `t`, then `couplings A` also
satisfies `RangeBound Γ g t`: cells have diameter at most `t`, and zero if they have cost zero.
These are the hypotheses under which a light cone of depth `d` has at most `2 ^ d` sites, and
radius at most `t d`.

## Main results

* `ManyBody.Visibility.fan_pairs`, `ManyBody.Visibility.fan_couplings`: cells of at most two
  sites.
* `ManyBody.Visibility.range_couplings`: cells of diameter at most `t`.
-/

open Finset Matrix QuantumCircuit ManyBody.Routing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [DecidableEq V] {A : V → V → Prop}
  {D : ℝ} {m t : ℕ}

/-- In the geometry of all pairs of sites every cell has at most two sites, and a cell of cost
zero has one. -/
theorem fan_pairs (V : Type) [DecidableEq V] : Fan (pairs V) 2 := by
  refine ⟨by decide, pairs_size, fun i hi ↦ ?_⟩
  exact (pairs_charge i).trans (by rw [hi, zero_mul, zero_add])

/-- In the geometry of the pairs allowed by the relation `A` every cell has at most two sites, and
a cell of cost zero has one. -/
theorem fan_couplings (A : V → V → Prop) : Fan (couplings A) 2 :=
  ⟨by decide, fun i ↦ (fan_pairs V).size i.val, fun i ↦ (fan_pairs V).free i.val⟩

/-- If `A x y` implies `g.dist x y ≤ t`, then the cells of the geometry of the pairs allowed by
`A` have diameter at most `t`, and zero if their cost is zero. -/
theorem range_couplings [Fintype V] {g : ManyBody.SpectralFlow.Geometry V D m}
    (h : ∀ x y, A x y → g.dist x y ≤ t) : RangeBound (couplings A) g t := by
  constructor
  · rintro ⟨⟨i, j⟩, hij⟩ x hx y hy
    have hd := h i j hij
    change x ∈ ({i, j} : Finset V) at hx
    change y ∈ ({i, j} : Finset V) at hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      first | exact hd | exact (g.refl _).trans_le (Nat.zero_le _) |
        exact (g.symm _ _).trans_le hd
  · rintro ⟨⟨i, j⟩, _⟩ he x hx y hy
    change (if i = j then 0 else 1) = 0 at he
    have hij : i = j := by split at he <;> simp_all
    change x ∈ ({i, j} : Finset V) at hx
    change y ∈ ({i, j} : Finset V) at hy
    simp only [hij, insert_eq_of_mem, mem_singleton] at hx hy
    rw [hx, hy, g.refl]

end ManyBody.Visibility

end
