/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Endpoints
import LGTLean.Net.Routing.Scan

/-!
# Embedding the chains in the original link registers

All chains have `L` slots, including the incoming link of the first
vertex. Where this vertex is the root, its slot is an untouched
placeholder in an arbitrary state.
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

/-- Zero-based horizontal vertex slots. -/
def row (y : ZMod L) (j : ℕ) : ℰ := parent (j, y)

/-- Vertical vertex slots, just in the first column. -/
def column (_ : Unit) (j : ℕ) : ℰ := parent (0, j)

omit [NeZero L] in
theorem cast_ne {j : ℕ} (hj : j < L - 1) : (j : ZMod L) + 1 ≠ 0 := by
  intro he
  rw [← Nat.cast_add_one] at he
  have h : ((j + 1 : ℕ) : ZMod L).val = 0 := by simp [he]
  rw [ZMod.val_natCast_of_lt (by omega)] at h
  omega

theorem cast_inj {i j : ℕ} (hi : i ≤ L - 1) (hj : j ≤ L - 1)
    (he : (i : ZMod L) = j) : i = j := by
  have := NeZero.pos L
  rw [← ZMod.val_natCast_of_lt (show i < L by omega), ← ZMod.val_natCast_of_lt
    (show j < L by omega), he]

omit [NeZero L] in
@[simp] theorem row_zero (y : ZMod L) : row y 0 = ((0, y - 1), true) := by simp [row, parent]

omit [NeZero L] in
theorem row_next (y : ZMod L) {j : ℕ} (hj : j < L - 1) :
    row y (j + 1) = (((j : ZMod L), y), false) := by
  simp [row, parent, cast_ne hj]

omit [NeZero L] in
theorem column_eq (j : ℕ) :
    column (L := L) () j = ((0, (j : ZMod L) - 1), true) := by simp [column, parent]

omit [NeZero L] in
theorem column_next (j : ℕ) :
    column (L := L) () (j + 1) = ((0, (j : ZMod L)), true) := by simp [column_eq]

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
