/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusSweep
import LGTLean.Net.Crossing.RankFidelity
import LGTLean.Models.PureGauge.Double.Separated

/-!
# The overlap of ground states with states of small Schmidt rank

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`. At each vertex `v`
there are three positions `s : LGT.SquareTorus.Bend` of a corner, a pair `s.links v` of a horizontal
and a vertical link that meet at `v`, of which at most one ends there. Both are sides of the
plaquette at `s.base v`.

Let `D` be a set of links, `s` one of the three positions, and `S` a set of vertices at which `D`
contains exactly one of the two links `s.links w`. Omit from `S` the vertices of one column `x = a`
and one row `y = b`, and let `n` be the number of the remaining ones. For `L > 1`, a normalized
ground state `v` and a unit vector `u`,

    |G| ^ n * |⟨u, v⟩|² ≤ rank of u across D ,

where the right side is the Schmidt rank `ManyBody.cutRank D u`. All these vertices contribute, in
contrast to `LGT.QuantumDouble.separated_overlap`, because the corners have the same position: a
gauge transformation which is known on the column `a` and the row `b` is determined vertex by vertex
by flatness at the split corners (`LGT.QuantumDouble.corner_force`).

## Main results

* `LGT.QuantumDouble.sweep_rank`.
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

/-- Let `L > 1`, and let `D` contain exactly one of the links `s.links w` for every `w ∈ S`. For a
normalized ground state `v` and a unit vector `u`, the product of `|⟨u, v⟩|²` with `|G| ^ n`, where
`n` is the number of `w ∈ S` with `w.1 ≠ a` and `w.2 ≠ b`, is at most the Schmidt rank of `u` across
`D`. -/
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
