/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Axes

/-!
# Differences along the spanning tree and along the seams

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The spanning tree with the root `(0, 0)` consists of the horizontal links that do
not end in the column `x = 0` and the vertical links of this column that do not end in the row
`y = 0`. As in `LGTLean.Models.PureGauge.TreeRegisters`, a configuration `z` is a set of
coordinates: the value on the tree link that enters a vertex `v` is the gauge at `v` (`gauges z`,
equal to `1` at the root), and `unpack z` is the gauge transform by `gauges z` of the configuration
that is `1` on the tree and `z` off the tree.

On a tree link `e` from `v` to `v'` the map `unpack` gives `k v * (k v')⁻¹`, where `k v'` is the
value stored at `e` itself and `k v` the value at the tree link that enters `v`. So it replaces the
values along a chain of tree links by the differences `g * h⁻¹` of consecutive ones. This file
contains

* the operations `(g, h) ↦ g * h⁻¹` for the tree (`treeDiff`) and `(g, h) ↦ h * g⁻¹` for the two
  seams, the links that end in the column `0` or the row `0` and cross it (`wrapDiff`), as instances
  of `ManyBody.Reversible.Chain.Difference`, which requires in addition an operation that computes
  the difference of `h` and `h'` from those of `g, h` and `g, h'`;
* the restriction `branch b` of `unpack` to the tree links of one direction, and the identity that
  the horizontal links followed by the vertical ones give `unpack` on the whole tree.

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.Dyadic.treeDiff`,
  `LGT.QuantumDouble.TreeRegisters.Dyadic.wrapDiff`,
  `LGT.QuantumDouble.TreeRegisters.Dyadic.branch`.

## Main results

* `LGT.QuantumDouble.TreeRegisters.Dyadic.tree_value`: `unpack` on a tree link.
* `LGT.QuantumDouble.TreeRegisters.Dyadic.branch_both`: composition of the two directions.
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

/-- The difference `x * y⁻¹` of two group elements, with `(x * y⁻¹)⁻¹ * (x * z⁻¹) = y * z⁻¹`. -/
def treeDiff (G : Type) [Group G] : Chain.Difference G where
  sub x y := x * y⁻¹
  cut x y := x⁻¹ * y
  sub_inj _ := fun _ _ h ↦ inv_injective (mul_left_cancel h)
  cut_inj _ := fun _ _ h ↦ mul_left_cancel h
  cancel x y z := by simp [mul_assoc]

/-- The difference `y * x⁻¹` of two group elements, with `(z * x⁻¹) * (y * x⁻¹)⁻¹ = z * y⁻¹`. -/
def wrapDiff (G : Type) [Group G] : Chain.Difference G where
  sub x y := y * x⁻¹
  cut x y := y * x⁻¹
  sub_inj _ := fun _ _ h ↦ mul_right_cancel h
  cut_inj _ := fun _ _ h ↦ mul_right_cancel h
  cancel x y z := by simp [mul_assoc]

/-- On a tree link `e` the map `unpack` gives the gauge at the source of `e` times the inverse
of the value at `e`. -/
theorem tree_value {e : ℰ} (he : e ∈ squareTorusTreeLinks) (x : ℰ → G) :
    unpack x e = gauges x e.1 * (x e)⁻¹ := by
  rw [unpack, gaugeAct, background, ite_eq_left he, mul_one, gauges_dst x he]

open scoped Classical in
/-- The map that replaces the values on the tree links of the direction `b` by those of
`unpack x` and keeps all other values. -/
def branch (b : Bool) (x : ℰ → G) (e : ℰ) :=
  if e ∈ squareTorusTreeLinks ∧ e.2 = b then unpack x e else x e

omit [NeZero L] in
/-- The change of the horizontal tree links does not change the gauges at the vertices of the column
`x = 0`. -/
theorem branch_holds (x : ℰ → G) (y : ZMod L) :
    gauges (branch false x) (0, y) = gauges x (0, y) := by
  simp [gauges, branch, parent]

/-- Changing first the horizontal and then the vertical tree links gives `unpack` on the tree
and the identity off the tree. -/
theorem branch_both :
    branch true ∘ branch false =
      write (unpack (L := L) (G := G)) (treeSet L) := by
  funext x e
  rw [Function.comp_apply, branch, write]
  by_cases ht : e ∈ squareTorusTreeLinks
  · rw [ite_eq_left (mem_treeSet.2 ht)]
    cases hd : e.2
    · simp [branch, hd, ht]
    have hv : e.1.1 = 0 := by
      change (_ ∧ _) ∨ (_ ∧ e.1.1 = 0 ∧ _) at ht
      exact (ht.resolve_left fun h ↦ Bool.noConfusion (hd.symm.trans h.1)).2.1
    rw [ite_eq_left ⟨ht, rfl⟩, tree_value ht, tree_value ht]
    have he : e.1 = (0, e.1.2) := Prod.ext hv rfl
    rw [he, branch_holds, branch, ite_eq_right (fun h ↦ Bool.noConfusion (hd.symm.trans h.2))]
  simp [branch, ht]

omit [NeZero L] in
/-- For `j < L - 1` the residue of `j` in `ZMod L` is zero only if `j = 0`. -/
theorem axis_nonzero {j : ℕ} (hj : j < L - 1) : (j : ZMod L) = 0 ↔ j = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← ZMod.val_natCast_of_lt (show j < L by omega), h, ZMod.val_zero]

/-- The representative of `x ≠ -1` in `0, …, L - 1` is less than `L - 1`. -/
theorem position {x : ZMod L} (hx : x + 1 ≠ 0) : x.val ∈ range (L - 1) := by
  have h := (x + 1).val_lt
  rw [val_add_one_of_ne_zero hx] at h
  exact mem_range.2 (by omega)

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
