/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Flow
import LGTLean.Net.Routing.Fit
import LGTLean.Net.Routing.Near

/-!
# Unit-depth pair layers in the two circuit geometries

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Routing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility

variable {V : Type} [DecidableEq V] {A : V → V → Prop}
  {D : ℝ} {m t : ℕ}

theorem fan_pairs (V : Type) [DecidableEq V] : Fan (pairs V) 2 := by
  refine ⟨by decide, pairs_size, fun i hi ↦ ?_⟩
  exact (pairs_charge i).trans (by rw [hi, zero_mul, zero_add])

theorem fan_couplings (A : V → V → Prop) : Fan (couplings A) 2 :=
  ⟨by decide, fun i ↦ (fan_pairs V).size i.val, fun i ↦ (fan_pairs V).free i.val⟩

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
