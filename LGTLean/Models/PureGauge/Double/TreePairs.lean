/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroupDifference
import LGTLean.Net.Routing.Stride

/-!
# A circuit of two-site gates for the values on the spanning tree

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The spanning tree with the root `(0, 0)` consists of the horizontal links that do
not end in the column `x = 0` and the vertical links of this column that do not end in the row
`y = 0`. As in `LGTLean.Models.PureGauge.TreeRegisters`, a configuration `z` is a set of
coordinates: the value on the tree link that enters a vertex `v` is the gauge at `v` (`gauges z`,
equal to `1` at the root), and `unpack z` is the gauge transform by `gauges z` of the configuration
that is `1` on the tree and `z` off the tree.

`Costed Γ d n F` (`ManyBody.Reversible.Costed`) says that a unitary circuit with gates on the cells
of `Γ`, of depth at most `d` and gate count at most `n`, maps the basis vector of `x` to that of
`F x` for every configuration `x`. The hypothesis `HasBlocks Γ (Pair (near t))` allows gates of cost
at most one on any two links whose starting points have `ℓ¹` distance at most `t` on the torus.
Replacing the values along a chain of `n + 1` registers by differences of neighbors takes depth
`Chain.depth n k = n / 2 ^ k + 2 * k` and at most `Chain.work n k = 2 * n - n / 2 ^ k` gates, if
gates may act on positions at distance up to `2 ^ k` (`LGTLean.Net.Routing.Scan`).

On the tree, `unpack` replaces the value at each link by a difference of this value with the one at
the previous tree link. The `L` rows are treated in parallel, and then the column `x = 0`. With
`2 ^ k ≤ t` this gives the depth `2 * Chain.depth (L - 1) k` and the gate count
`(L + 1) * Chain.work (L - 1) k`, without additional registers.

## Main results

* `LGT.QuantumDouble.TreeRegisters.Dyadic.horizontal`,
  `LGT.QuantumDouble.TreeRegisters.Dyadic.vertical`: the rows and the column.
* `LGT.QuantumDouble.TreeRegisters.Dyadic.tree_cost`: the whole tree.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters.Dyadic

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

omit [NeZero L] in
/-- For `j < L - 1` the gauge at the vertex `(j, y)` is the value at the position `j` of the
chain of the row `y`, where at the origin this value is replaced by `1`. -/
theorem row_input (x : ℰ → G) (y : ZMod L) {j : ℕ} (hj : j < L - 1) :
    gauges x (j, y) =
      Chain.operand (fun v z ↦ if v = 0 then 1 else z) y j (x (row y j)) := by
  simp only [gauges, Prod.mk_eq_zero, axis_nonzero hj, Chain.operand, row]
  split_ifs <;> grind

omit [NeZero L] in
/-- For `j < L - 1` the gauge at the vertex `(0, j)` is the value at the position `j` of the
chain of the column `x = 0`, where at the origin this value is replaced by `1`. -/
theorem column_input (x : ℰ → G) {j : ℕ} (hj : j < L - 1) :
    gauges x (0, j) =
      Chain.operand (fun _ _ ↦ 1) () j (x (column () j)) := by
  simp [gauges, Prod.mk_eq_zero, axis_nonzero hj, Chain.operand, column]

variable [Fintype G] [DecidableEq G]

/-- For `2 ^ k ≤ t` the values of `unpack` on all horizontal tree links are computed in depth
`Chain.depth (L - 1) k` with `L * Chain.work (L - 1) k` gates on pairs of links at distance at most
`t`. -/
theorem horizontal (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ^ k ≤ t) :
    Costed Γ (Chain.depth (L - 1) k) (L * Chain.work (L - 1) k)
      (branch (L := L) (G := G) false) := by
  have he : L * Chain.work (L - 1) k = Fintype.card (ZMod L) * Chain.work (L - 1) k := by simp
  rw [he]
  apply (row_fit ht).cost hΓ (treeDiff G) (fun y z ↦ if y = 0 then 1 else z)
  · intro x y j hj
    have h : row y (j + 1) ∈ squareTorusTreeLinks := by
      rw [row_next _ hj]
      exact Or.inl ⟨rfl, cast_ne hj⟩
    have h1 : (row y (j + 1)).2 = false := by rw [row_next _ hj]
    have h2 : (row y (j + 1)).1 = ((j : ZMod L), y) := by rw [row_next _ hj]
    rw [branch, ite_eq_left ⟨h, h1⟩, tree_value h, h2, row_input _ _ hj]
    rfl
  intro x e hv
  rcases e with ⟨⟨u, v⟩, d⟩
  apply ite_eq_right
  rintro ⟨h, rfl⟩
  have he : u + 1 ≠ 0 := by simpa [squareTorusTreeLinks] using h
  have hj := mem_range.1 (position he)
  exact hv v u.val hj (by rw [row_next _ hj, ZMod.natCast_zmod_val])

/-- For `2 ^ k ≤ t` the values of `unpack` on all vertical tree links are computed in depth
`Chain.depth (L - 1) k` with `Chain.work (L - 1) k` gates on pairs of links at distance at
most `t`. -/
theorem vertical (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ^ k ≤ t) :
    Costed Γ (Chain.depth (L - 1) k) (Chain.work (L - 1) k)
      (branch (L := L) (G := G) true) := by
  have he : Chain.work (L - 1) k = Fintype.card Unit * Chain.work (L - 1) k := by simp
  rw [he]
  apply (column_fit ht).cost hΓ (treeDiff G) (fun _ _ ↦ 1)
  · rintro x ⟨⟩ j hj
    have h : column (L := L) () (j + 1) ∈ squareTorusTreeLinks := by
      rw [column_next]
      exact Or.inr ⟨rfl, rfl, cast_ne hj⟩
    have h1 : (column (L := L) () (j + 1)).2 = true := by rw [column_next]
    have h2 : (column (L := L) () (j + 1)).1 = (0, (j : ZMod L)) := by rw [column_next]
    rw [branch, ite_eq_left ⟨h, h1⟩, tree_value h, h2, column_input _ hj]
    rfl
  intro x e hv
  rcases e with ⟨⟨u, v⟩, d⟩
  apply ite_eq_right
  rintro ⟨h, rfl⟩
  obtain ⟨rfl, he⟩ : u = 0 ∧ v + 1 ≠ 0 := by simpa [squareTorusTreeLinks] using h
  exact hv () v.val (mem_range.1 (position he)) (by rw [column_next, ZMod.natCast_zmod_val])

/-- For `2 ^ k ≤ t` the map that is `unpack` on the tree and the identity off the tree is
realized in depth `2 * Chain.depth (L - 1) k` with `(L + 1) * Chain.work (L - 1) k` gates on
pairs of links at distance at most `t`. -/
theorem tree_cost (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ^ k ≤ t) :
    Costed Γ (2 * Chain.depth (L - 1) k) ((L + 1) * Chain.work (L - 1) k)
      (write (unpack (L := L) (G := G)) (treeSet L)) := by
  rw [two_mul, add_mul, one_mul, ← branch_both]
  exact (horizontal hΓ ht).then_do (vertical hΓ ht)

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
