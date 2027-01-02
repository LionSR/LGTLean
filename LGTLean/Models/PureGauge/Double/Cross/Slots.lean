/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Axes

/-!
# The links of a cross

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Fix a vertex `r`. The cross `region r` consists of the `4 L - 2` links that start
in the column or in the row of `r`. At the vertex `axis r b j`, which is `j` steps below `r` for
`b = true` and `j` steps to the left of `r` for `b = false`, start the longitudinal link
`line r b j` in the direction of the axis and the transverse link `bar r b j`. The transverse links
are called marked; both links at `r` are among them (`LGTLean.Models.PureGauge.Double.Cross.Axes`).

This file counts the links of the cross, and shows that every marked link is a transverse link at
some position of an axis. It also describes the neighborhood of `r`: the link `(r, b)` leads to the
vertex at the last position `L - 1` of the axis `b`, because the axis closes up on the torus. So the
longitudinal link at this position starts at distance at most one from `r`.

## Main results

* `LGT.QuantumDouble.Cross.card_region`: the cross has `4 L - 2` links.
* `LGT.QuantumDouble.Cross.bar_cover`, `LGT.QuantumDouble.Cross.bar_other`: the marked links are the
  links `bar r b j`.
* `LGT.QuantumDouble.Cross.tip_dst`, `LGT.QuantumDouble.Cross.tip_near`: the last position of an
  axis.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

/-- The cross at `r` has `4 L - 2` links. -/
theorem card_region (r : 𝒱) : (region r).card + 2 = 4 * L := by
  have hc : (region r)ᶜ = (univ.erase r.1 ×ˢ univ.erase r.2) ×ˢ univ := by
    ext e
    simp [mem_region]
  have he := card_compl_add_card (region r)
  rw [hc, card_product, card_product, card_erase_of_mem (mem_univ _),
    card_erase_of_mem (mem_univ _), card_univ, card_univ,
    Fintype.card_bool, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool] at he
  have hl : 1 ≤ L := NeZero.pos L
  have hh := Nat.sub_add_cancel hl
  have ht : (L - 1) * (L - 1) * 2 + 4 * L = L * L * 2 + 2 := by
    generalize L - 1 = n at hh ⊢
    rw [← hh]
    ring
  omega

/-- Every marked link is a transverse link `bar r b j` with `j ≤ L - 1`. -/
theorem bar_cover {e : ℰ} (h : marked r e) :
    ∃ b j, j ≤ L - 1 ∧ e = bar r b j := by
  rcases e with ⟨⟨x, y⟩, b⟩
  have ha (u : ZMod L) : u.val ≤ L - 1 := by have := u.val_lt; omega
  cases b
  · change x = r.1 at h
    exact ⟨true, _, ha (r.2 - y), by simp [bar, axis, h]⟩
  · change y = r.2 at h
    exact ⟨false, _, ha (r.1 - x), by simp [bar, axis, h]⟩

/-- A marked link that does not start at `r` is a transverse link at one of the positions
`1, …, L - 1`. -/
theorem bar_other {e : ℰ} (h : marked r e) (he : e.1 ≠ r) :
    ∃ b j, j < L - 1 ∧ e = bar r b (j + 1) := by
  obtain ⟨b, j, hj, rfl⟩ := bar_cover h
  cases j with
  | zero => exact (he (axis_zero r b)).elim
  | succ j => exact ⟨_, _, hj, rfl⟩

omit [NeZero L] in
/-- The two links that start at `r` are marked. -/
theorem tip_marked (r : 𝒱) (b : Bool) : marked r (r, b) := by simp [marked]

/-- The link `(r, b)` leads to the last vertex `axis r b (L - 1)` of the axis in its direction. -/
theorem tip_dst (r : 𝒱) (b : Bool) : (squareTorus L).dst (r, b) = axis r b (L - 1) := by
  have ht : ((L - 1 : ℕ) : ZMod L) = -1 := by
    rw [Nat.cast_sub (NeZero.pos L), ZMod.natCast_self, Nat.cast_one, zero_sub]
  cases b <;> simp [axis, ht]

/-- For `t > 0` the link `(r, b)` and the last longitudinal link of the axis `b` have distance
at most `t`. -/
theorem tip_near (r : 𝒱) (b : Bool) (ht : 0 < t) :
    near t (r, b) (line r b (L - 1)) := by
  have hh := unit_step (r, b)
  rw [tip_dst] at hh
  rw [near, (linkGeometry L).symm]
  exact hh.trans ht

omit [NeZero L] in
/-- For `L > 1` the last longitudinal link of an axis is not marked. -/
theorem tip_other (r : 𝒱) (b : Bool) (hL : 1 < L) :
    ¬marked r (line r b (L - 1)) := by
  rw [show L - 1 = L - 2 + 1 by omega]
  exact line_unmarked _ _ (by omega)

end LGT.QuantumDouble.Cross

end
