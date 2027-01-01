/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Flow
import LGTLean.Net.Routing.Near
import LGTLean.Net.SpectralFlow.BlockCircuit

/-!
# Range and pair inclusions for block geometries

These bridge lemmas belong with the circuit geometry interface in QICLean.
-/

open ManyBody.SpectralFlow.Regional ManyBody.Routing

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [Fintype V] [DecidableEq V] {D : ℝ} {m t : ℕ}
  {g : ManyBody.SpectralFlow.Geometry V D m} {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop}

theorem range_blocks (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ) :
    RangeBound (blocks g t) g t := by
  refine ⟨blocks_diameter _ _, fun b h ↦ ?_⟩
  rw [blocks_cost] at h
  contradiction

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
