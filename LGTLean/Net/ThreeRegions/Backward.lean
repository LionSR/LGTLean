/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Trajectory

/-!
# Spatial extent of a backward cone

Take the union over branches. This bound is geometric and only the
operator support theorem will require lack of feedforward.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Visibility
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y Z : V → Type} {S R : Finset V} {x y : V}
  {r t m : ℕ} {D : ℝ} {g : ManyBody.SpectralFlow.Geometry V D m}

open Circuit

/-- Closed metric neighborhood of a finite set. -/
def reach (g : ManyBody.SpectralFlow.Geometry V D m) (r : ℕ) (S : Finset V) :=
  S.biUnion fun i ↦ g.ball i r

theorem mem_reach : x ∈ reach g r S ↔ ∃ y ∈ S, g.dist y x ≤ r := by
  simp only [reach, mem_biUnion, g.mem_ball]

theorem reach_mono {s : ℕ} (hle : r ≤ s) (h : S ⊆ R) : reach g r S ⊆ reach g s R := by
  intro i hi
  obtain ⟨j, hj, he⟩ := mem_reach.1 hi
  exact mem_reach.2 ⟨j, h hj, he.trans hle⟩

theorem reach_reach (s r : ℕ) (S : Finset V) :
    reach g r (reach g s S) ⊆ reach g (s + r) S := by
  intro i hi
  obtain ⟨j, hj, he⟩ := mem_reach.1 hi
  obtain ⟨k, hk, hf⟩ := mem_reach.1 hj
  exact mem_reach.2 ⟨k, hk, (g.triangle k j i).trans (Nat.add_le_add hf he)⟩

theorem backward_range (h : RangeBound Γ g t) :
    {X Z : V → Type} → (c : Circuit Γ KrausGate X Z) →
    ∀ S, c.lightCone S ⊆ reach g (t * c.depth) S
  | _, _, done _, S => fun _ hx ↦ mem_reach.2 ⟨_, hx, by rw [g.refl]; exact Nat.zero_le _⟩
  | _, _, step l k, S => by
    intro x hx
    rw [Circuit.lightCone] at hx
    obtain ⟨y, hy, he⟩ := layer_source l hx
    obtain ⟨i, hi, hh⟩ := Finset.mem_sup.1 hy
    obtain ⟨z, hz, hf⟩ := mem_reach.1 (backward_range h (k i) S hh)
    refine mem_reach.2 ⟨z, hz, ((g.triangle z y x).trans (Nat.add_le_add hf
      (h.step l he))).trans ?_⟩
    rw [add_comm, ← mul_add, depth_step]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Finset.le_sup (f := fun j ↦ (k j).depth) hi) _)

end ManyBody.ThreeRegions

end
