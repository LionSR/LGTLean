/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Endpoints
import LGTLean.Net.Routing.Scan

/-!
# The rows and the first column of the spanning tree as chains of registers

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The spanning tree with the root `(0, 0)` consists of the horizontal links that do
not end in the column `x = 0` and the vertical links of this column that do not end in the row
`y = 0`. As in `LGTLean.Models.PureGauge.TreeRegisters`, a configuration `z` is a set of
coordinates: the value on the tree link that enters a vertex `v` is the gauge at `v` (`gauges z`,
equal to `1` at the root), and `unpack z` is the gauge transform by `gauges z` of the configuration
that is `1` on the tree and `z` off the tree.

The incoming tree links of the vertices of the row `y`, in the order of the column, are
`row y 0, …, row y (L - 1)`, and those of the vertices of the column `x = 0` are
`column () 0, …, column () (L - 1)`. For `j < L - 1` the links `row y (j + 1)` and
`column () (j + 1)` are the horizontal and vertical links that leave `(j, y)` and `(0, j)`. The
first link `row y 0` is vertical, and it is the link `column () j` for the representative `j` of
`y`. The register `column () 0 = row 0 0` belongs to the origin, which has no incoming tree link; it
is included only so that all chains have the same length.

Consecutive registers of such a chain start at vertices of distance at most one. For `2 ^ k ≤ t` the
chains therefore satisfy `Chain.Fits`, the hypothesis of the circuits for differences along chains
in `LGTLean.Net.Routing.Scan`: registers of different chains or positions are different, and
positions at distance at most `2 ^ k` are registers at distance at most `t`.

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.Dyadic.row`, `LGT.QuantumDouble.TreeRegisters.Dyadic.column`.

## Main results

* `LGT.QuantumDouble.TreeRegisters.Dyadic.step_fits`: injective sequences with consecutive entries
  at distance at most one satisfy `Chain.Fits`.
* `LGT.QuantumDouble.TreeRegisters.Dyadic.row_fit`,
  `LGT.QuantumDouble.TreeRegisters.Dyadic.column_fit`.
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

/-- The position `j` of the chain for the row `y`: the tree link that enters the vertex `(j, y)`.
For `j = 0` and `y = 0` it is the unused link at the origin. -/
def row (y : ZMod L) (j : ℕ) : ℰ := parent (j, y)

/-- The tree link that enters the vertex `(0, j)`, as the position `j` of the single chain for the
column `x = 0`. For `j = 0` it is the unused link at the origin. -/
def column (_ : Unit) (j : ℕ) : ℰ := parent (0, j)

omit [NeZero L] in
/-- For `j < L - 1` the residue `j + 1` in `ZMod L` is not zero. -/
theorem cast_ne {j : ℕ} (hj : j < L - 1) : (j : ZMod L) + 1 ≠ 0 := by
  intro he
  rw [← Nat.cast_add_one] at he
  have h : ((j + 1 : ℕ) : ZMod L).val = 0 := by simp [he]
  rw [ZMod.val_natCast_of_lt (by omega)] at h
  omega

/-- Natural numbers at most `L - 1` with the same residue in `ZMod L` are equal. -/
theorem cast_inj {i j : ℕ} (hi : i ≤ L - 1) (hj : j ≤ L - 1)
    (he : (i : ZMod L) = j) : i = j := by
  have := NeZero.pos L
  rw [← ZMod.val_natCast_of_lt (show i < L by omega), ← ZMod.val_natCast_of_lt
    (show j < L by omega), he]

omit [NeZero L] in
@[simp] theorem row_zero (y : ZMod L) : row y 0 = ((0, y - 1), true) := by simp [row, parent]

omit [NeZero L] in
/-- For `j < L - 1` the position `j + 1` of the chain of the row `y` is the horizontal link at
`(j, y)`. -/
theorem row_next (y : ZMod L) {j : ℕ} (hj : j < L - 1) :
    row y (j + 1) = (((j : ZMod L), y), false) := by
  simp [row, parent, cast_ne hj]

omit [NeZero L] in
theorem column_eq (j : ℕ) :
    column (L := L) () j = ((0, (j : ZMod L) - 1), true) := by simp [column, parent]

omit [NeZero L] in
/-- The position `j + 1` of the chain of the column `x = 0` is the vertical link at `(0, j)`. -/
theorem column_next (j : ℕ) :
    column (L := L) () (j + 1) = ((0, (j : ZMod L)), true) := by simp [column_eq]

/-- Let the links `a i j`, `0 ≤ j ≤ L - 1`, be different for different pairs `(i, j)`, with
consecutive links of each sequence at distance at most one. If `2 ^ k ≤ t`, then links at
positions differing by at most `2 ^ k` in one sequence have distance at most `t`. -/
theorem step_fits {I : Type} {a : I → ℕ → ℰ}
    (ht : 2 ^ k ≤ t)
    (hi : ∀ {i j u v}, u ≤ L - 1 → v ≤ L - 1 → a i u = a j v → i = j ∧ u = v)
    (hs : ∀ i j, j < L - 1 → near 1 (a i (j + 1)) (a i j)) :
    Chain.Fits a (L - 1) k (near t) := by
  refine ⟨hi, ?_⟩
  intro i u v hv hu hk
  suffices h : (linkGeometry L).dist (a i u) (a i v) ≤ u - v from h.trans (hk.trans ht)
  clear hk
  induction u, hv using Nat.le_induction with
  | base => rw [(linkGeometry L).refl, Nat.sub_self]
  | succ u hv ih =>
    refine ((linkGeometry L).triangle _ (a i u) _).trans ?_
    have h := Nat.add_le_add (hs i u hu) (ih (by omega))
    exact h.trans (by omega)

/-- For `2 ^ k ≤ t` the rows are disjoint chains of `L` registers in which positions differing by at
most `2 ^ k` have distance at most `t`. -/
theorem row_fit (ht : 2 ^ k ≤ t) : Chain.Fits (row (L := L)) (L - 1) k (near t) := by
  apply step_fits ht
  · intro i j u v hu hv eq
    unfold row at eq
    have he := Prod.mk.inj (Function.LeftInverse.injective parent_dst eq)
    exact ⟨he.2, cast_inj hu hv he.1⟩
  intro y j hj
  rw [row_next _ hj]
  cases j with
  | zero =>
    rw [Nat.cast_zero, row, Nat.cast_zero]
    exact parent_dist (0, y)
  | succ j =>
    rw [row_next _ (by omega), Nat.cast_add_one]
    exact unit_step (((j : ZMod L), y), false)

/-- For `2 ^ k ≤ t` the column `x = 0` is a chain of `L` registers in which positions differing
by at most `2 ^ k` have distance at most `t`. -/
theorem column_fit (ht : 2 ^ k ≤ t) : Chain.Fits (column (L := L)) (L - 1) k (near t) := by
  apply step_fits ht
  · intro i j u v hu hv eq
    unfold column at eq
    have he := (Prod.mk.inj (Function.LeftInverse.injective parent_dst eq)).2
    exact ⟨Subsingleton.elim _ _, cast_inj hu hv he⟩
  rintro ⟨⟩ j _
  rw [column_next]
  exact parent_dist (0, (j : ZMod L))

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
