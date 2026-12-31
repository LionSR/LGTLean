/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Timing
import LGTLean.Gauge.Lattices.Tile.Size
import LGTLean.Gauge.Sweep.Sweep

/-!
# At most one moving gauge per column

A second live vertex in the same column would need the outgoing
link of the first vertex to have already fired. This works even
during an incomplete pass through a row, in any order within it.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile

variable {L r : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓘" => Axis L r × Axis L r
local notation "ℓ" => tiles L r

variable (hr : 0 < r) {u v : ZMod L × ZMod L}
  {S : Finset ((ZMod L × ZMod L) × Bool)}

private theorem no_pair (h : Earlier (ℓ).inner (timing L hr).score S)
    (hu : u ∈ (timing L hr).frontier S) (hv : v ∈ (timing L hr).frontier S)
    (hx : u.1 = v.1) : v.2.val ≤ u.2.val := by
  obtain ⟨hu', _, ha⟩ := (timing L hr).mem_frontier.1 hu
  obtain ⟨hv', hb, _⟩ := (timing L hr).mem_frontier.1 hv
  by_contra! hlt
  apply ha
  rcases (show u.2.val + 1 ≤ v.2.val from hlt).eq_or_lt with he | he
  · have he' : u.2 = v.2 - 1 := by
      apply ZMod.val_injective
      have := prev_val (interior_pos (interior_row hv'))
      omega
    have hh : torusUp u = inLink v := congrArg (fun w ↦ (w, true)) (Prod.ext hx he')
    change torusUp u ∈ S
    rw [hh]
    exact hb
  refine h.2 _ hb _ ((ℓ).mem_inner.2 ((timing L hr).last_inner hu')) ?_
  have ht := incoming_time hv'
  change 2 * u.2.val + 1 < priority (inLink v)
  omega

theorem frontier (h : Earlier (ℓ).inner (timing L hr).score S) (i : 𝓘) :
    (((timing L hr).frontier S).filter fun v ↦ (ℓ).owner v = i).card ≤ r := by
  refine le_trans ?_ (line_card hr i.1)
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · exact fun v hv ↦ mem_filter.2 ⟨mem_univ _, congrArg Prod.fst (mem_filter.1 hv).2⟩
  intro u hu v hv hx
  have h1 := (mem_filter.1 hu).1
  have h2 := (mem_filter.1 hv).1
  exact Prod.ext hx (ZMod.val_injective _ (le_antisymm
    (no_pair hr h h2 h1 hx.symm) (no_pair hr h h1 h2 hx)))

theorem width : (timing L hr).Width (capacity r) := by
  intro S hs i
  have h1 := bank_card hr i
  have h2 := frontier hr hs i
  have h3 : ((timing L hr).kept S i).card ≤ ((ℓ).bank i).card +
      (((timing L hr).frontier S).filter fun v ↦ (ℓ).owner v = i).card := by
    rw [Layout.Timing.kept, filter_union]
    exact card_union_le ..
  have hv := (card_le_card (erase_subset (ℓ).root _)).trans h3
  have hk := card_le_univ ((ℓ).central ((ℓ).live S) i)
  rw [Fintype.card_bool] at hk
  exact (Nat.add_le_add hv hk).trans (le_trans
    (Nat.add_le_add_right (Nat.add_le_add_left (h2.trans (by omega : r ≤ 2 * r)) _) _) h1)

end LGT.SquareTorus.Tile

end
