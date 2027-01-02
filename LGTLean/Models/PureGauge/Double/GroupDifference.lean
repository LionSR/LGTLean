/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Axes

/-!
# Two ordered group differences

For a tree edge, the parent gauge is on the left. For a seam,
the current link is on the left. Reversing the order changes both
the difference and its cancellation.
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

/-- The difference used in the tree. -/
def treeDiff (G : Type) [Group G] : Chain.Difference G where
  sub x y := x * y⁻¹
  cut x y := x⁻¹ * y
  sub_inj _ := fun _ _ h ↦ inv_injective (mul_left_cancel h)
  cut_inj _ := fun _ _ h ↦ mul_left_cancel h
  cancel x y z := by simp [mul_assoc]

/-- The difference used on the seams, traversed in reverse order. -/
def wrapDiff (G : Type) [Group G] : Chain.Difference G where
  sub x y := y * x⁻¹
  cut x y := y * x⁻¹
  sub_inj _ := fun _ _ h ↦ mul_right_cancel h
  cut_inj _ := fun _ _ h ↦ mul_right_cancel h
  cancel x y z := by simp [mul_assoc]

theorem tree_value {e : ℰ} (he : e ∈ squareTorusTreeLinks) (x : ℰ → G) :
    unpack x e = gauges x e.1 * (x e)⁻¹ := by
  rw [unpack, gaugeAct, background, ite_eq_left he, mul_one, gauges_dst x he]

open scoped Classical in
/-- Replace the tree edges of one orientation, retaining all other slots. -/
def branch (b : Bool) (x : ℰ → G) (e : ℰ) :=
  if e ∈ squareTorusTreeLinks ∧ e.2 = b then unpack x e else x e

omit [NeZero L] in
theorem branch_holds (x : ℰ → G) (y : ZMod L) :
    gauges (branch false x) (0, y) = gauges x (0, y) := by
  simp [gauges, branch, parent]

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
theorem axis_nonzero {j : ℕ} (hj : j < L - 1) : (j : ZMod L) = 0 ↔ j = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← ZMod.val_natCast_of_lt (show j < L by omega), h, ZMod.val_zero]

theorem position {x : ZMod L} (hx : x + 1 ≠ 0) : x.val ∈ range (L - 1) := by
  have h := (x + 1).val_lt
  rw [val_add_one_of_ne_zero hx] at h
  exact mem_range.2 (by omega)

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
