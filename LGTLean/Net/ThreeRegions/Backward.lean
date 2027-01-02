/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Trajectory

/-!
# Metric neighborhoods and the backward light cone of a circuit

Let the finite set of sites `V` carry an integer-valued pseudometric `g.dist`
(`ManyBody.SpectralFlow.Geometry`, whose bound on the volume of balls plays no role here). The
`r`-neighborhood of a region `S` is `reach g r S`, the sites at distance at most `r` from `S`.

Let `c` be a circuit whose gates act on sets of sites of diameter at most `t`, where cells
declared free of cost have diameter zero (`ManyBody.Visibility.RangeBound`). The backward light
cone `c.lightCone S` is the set of input sites that can influence the output on `S`, over all
branches of the circuit if later gates depend on earlier outcomes. Then

    c.lightCone S ⊆ reach g (t * c.depth) S.

This is a statement on the geometry only; that observables on `S` pull back to operators on the
light cone is proved in `LGTLean/Net/ThreeRegions/Pullback.lean` for circuits without feedforward.

## Main definitions

* `ManyBody.ThreeRegions.reach`: the neighborhood of a region.

## Main results

* `ManyBody.ThreeRegions.reach_reach`: an `r`-neighborhood of an `s`-neighborhood lies in the
  `(s + r)`-neighborhood.
* `ManyBody.ThreeRegions.backward_range`: the bound on the light cone.
-/

open Finset Matrix QuantumCircuit ManyBody.Visibility
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type} [Fintype V] [DecidableEq V] {Γ : QuantumCircuit.Geometry V}
  {X Y Z : V → Type} {S R : Finset V} {x y : V}
  {r t m : ℕ} {D : ℝ} {g : ManyBody.SpectralFlow.Geometry V D m}

open Circuit

/-- The closed `r`-neighborhood of the finite set `S`. -/
def reach (g : ManyBody.SpectralFlow.Geometry V D m) (r : ℕ) (S : Finset V) :=
  S.biUnion fun i ↦ g.ball i r

/-- A site is in the `r`-neighborhood of `S` if and only if it is within `r` of a site of `S`. -/
theorem mem_reach : x ∈ reach g r S ↔ ∃ y ∈ S, g.dist y x ≤ r := by
  simp only [reach, mem_biUnion, g.mem_ball]

/-- The neighborhood is monotone in the radius and in the set. -/
theorem reach_mono {s : ℕ} (hle : r ≤ s) (h : S ⊆ R) : reach g r S ⊆ reach g s R := by
  intro i hi
  obtain ⟨j, hj, he⟩ := mem_reach.1 hi
  exact mem_reach.2 ⟨j, h hj, he.trans hle⟩

/-- The `r`-neighborhood of the `s`-neighborhood of `S` lies in its `(s + r)`-neighborhood. -/
theorem reach_reach (s r : ℕ) (S : Finset V) :
    reach g r (reach g s S) ⊆ reach g (s + r) S := by
  intro i hi
  obtain ⟨j, hj, he⟩ := mem_reach.1 hi
  obtain ⟨k, hk, hf⟩ := mem_reach.1 hj
  exact mem_reach.2 ⟨k, hk, (g.triangle k j i).trans (Nat.add_le_add hf he)⟩

/-- If every gate acts on a set of diameter at most `t`, and on one of diameter zero if its cost is
zero, the backward light cone of `S` lies in the neighborhood of `S` of radius `t` times the depth
of the circuit. -/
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
