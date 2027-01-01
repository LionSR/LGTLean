/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.GroupDifference
import LGTLean.Net.Routing.Stride

/-!
# An in-place binary circuit for all tree differences

The entire bank of horizontal chains runs in parallel. A single
vertical scan completes the tree. The incoming link at the origin is
ignored during each scan and is returned unchanged.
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
theorem row_input (x : ℰ → G) (y : ZMod L) {j : ℕ} (hj : j < L - 1) :
    gauges x (j, y) =
      Chain.operand (fun v z ↦ if v = 0 then 1 else z) y j (x (row y j)) := by
  simp only [gauges, Prod.mk_eq_zero, axis_nonzero hj, Chain.operand, row]
  split_ifs <;> grind

omit [NeZero L] in
theorem column_input (x : ℰ → G) {j : ℕ} (hj : j < L - 1) :
    gauges x (0, j) =
      Chain.operand (fun _ _ ↦ 1) () j (x (column () j)) := by
  simp [gauges, Prod.mk_eq_zero, axis_nonzero hj, Chain.operand, column]

variable [Fintype G] [DecidableEq G]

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

/-- Both branches, on the original tree registers. -/
theorem tree_cost (hΓ : HasBlocks Γ (Pair (near t))) (ht : 2 ^ k ≤ t) :
    Costed Γ (2 * Chain.depth (L - 1) k) ((L + 1) * Chain.work (L - 1) k)
      (write (unpack (L := L) (G := G)) (treeSet L)) := by
  rw [two_mul, add_mul, one_mul, ← branch_both]
  exact (horizontal hΓ ht).then_do (vertical hΓ ht)

end LGT.QuantumDouble.TreeRegisters.Dyadic

end
