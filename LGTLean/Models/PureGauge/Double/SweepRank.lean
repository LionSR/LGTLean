/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusSweep
import LGTLean.Net.Crossing.RankFidelity
import LGTLean.Models.PureGauge.Double.Separated

/-!
# An oriented entanglement test with only two omitted lines

Each split corner of a fixed orientation supplies one independent
gauge parameter off the breaks. One may choose the breaks after
seeing the cut. This avoids a constant loss for packing squares.
-/

open Finset ManyBody LGT.GroupElement LGT.SquareTorus LGT.SquareTorus
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
variable {k l : ZMod L × ZMod L → G} {x : (ZMod L × ZMod L) × Bool → G}

variable {S : Finset (ZMod L × ZMod L)} {s : Bend}

private theorem sweep [NeZero L] (P : 𝒱 → Prop) (s : Bend) (a b : ZMod L)
    (ha : ∀ y, P (a, y)) (hb : ∀ x, P (x, b))
    (h : ∀ v, (∀ w ∈ block (s.base v), w ≠ v → P w) → P v) : ∀ v, P v := by
  cases s
  · apply sweep_square a b _ ha hb (· + 1) (· + 1) (sweep_add a) (sweep_add b)
    intro x y hx hy hd
    apply h
    simp only [Bend.base, block, mem_insert, mem_singleton]
    rintro w (rfl | rfl | rfl | rfl) hn
    exacts [False.elim (hn rfl), hx, hy, hd]
  · apply sweep_square a b _ ha hb (· - 1) (· + 1) (sweep_sub a) (sweep_add b)
    intro x y hx hy hd
    apply h
    simp only [Bend.base, block, mem_insert, mem_singleton, sub_add_cancel]
    rintro w (rfl | rfl | rfl | rfl) hn
    exacts [hx, False.elim (hn rfl), hd, hy]
  apply sweep_square a b _ ha hb (· + 1) (· - 1) (sweep_add a) (sweep_sub b)
  intro x y hx hy hd
  apply h
  simp only [Bend.base, block, mem_insert, mem_singleton, sub_add_cancel]
  rintro w (rfl | rfl | rfl | rfl) hn
  exacts [hy, hd, False.elim (hn rfl), hx]

variable [NeZero L] [Fintype G] [DecidableEq G]
  {u v : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}

theorem sweep_rank (hL : 1 < L) (hS : ∀ w ∈ S, ¬ ((s.links w).1 ∈ D ↔ (s.links w).2 ∈ D))
    (a b : ZMod L) (hv : v ∈ doubleCode G (squareTorusPlaquettes L))
    (hn : ‖v‖ = 1) (hu : ‖u‖ = 1) :
    (Fintype.card G : ℝ) ^ (S.filter fun w ↦ w.1 ≠ a ∧ w.2 ≠ b).card *
      ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ cutRank D u.ofLp := by
  let : Fact (1 < L) := ⟨hL⟩
  let T := S.filter fun w ↦ w.1 ≠ a ∧ w.2 ≠ b
  have hv' := mem_doubleCode.1 hv
  have hh : (Fintype.card (T → G) : ℝ) * ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ cutRank D u.ofLp := by
    refine Crossing.orbit_rank (cutEquiv 𝕏 D)
      (fun t : T → G ↦ transform (signal T t)) (IsFlat (squareTorusPlaquettes L))
      hn hu hv'.flat (fun t ↦ hv'.gauge _) ?_
    intro z c t r ht hr
    let P := fun w ↦ signal T t w = signal T r w
    have hf (w : 𝒱) (hw : w ∉ T) : P w := by simp [P, signal, hw]
    have hp : ∀ w, P w := by
      apply sweep P s a b (fun _ ↦ hf _ (by simp [T])) (fun _ ↦ hf _ (by simp [T]))
      intro w h
      by_cases hw : w ∈ T
      · exact corner_force s w (hS w (mem_filter.1 hw).1)
          (x := z) (c := c) (k := signal T t) (l := signal T r) ht hr h
      exact hf w hw
    funext w
    simpa only [P, signal, dite_eq_left w.property] using hp w
  rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow] at hh
  exact hh

end LGT.QuantumDouble

end
