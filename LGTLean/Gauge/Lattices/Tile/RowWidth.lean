/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.Tile.Pass
import LGTLean.Gauge.Sweep.Closure

/-!
# A two-row memory bound for the connectivity-optimal encoder

One permanent row carries the closing cycle. No two vertices of the
same column outside that row ever have to coexist.
-/

open Finset LGT.GaugeSweep ManyBody.Routing

noncomputable section

namespace LGT.SquareTorus.Tile.Rim

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "ℓ" => loop L


variable {u v : ZMod L × ZMod L} {S : Finset ((ZMod L × ZMod L) × Bool)}

private theorem order (h : Earlier (ℓ).inner (pass L).score S)
    (hu : u ∈ (pass L).frontier S) (hv : v ∈ (pass L).frontier S)
    (he : u.1 = v.1) : v.2.val ≤ u.2.val := by
  obtain ⟨hu', _, ha⟩ := (pass L).mem_frontier.1 hu
  obtain ⟨_, hb, _⟩ := (pass L).mem_frontier.1 hv
  by_contra! hlt
  apply ha
  rcases (show u.2.val + 1 ≤ v.2.val from hlt).eq_or_lt with hh | hh
  · have hy : u.2 = v.2 - 1 := by
      have hk := ZMod.val_injective _ ((step hu').trans hh)
      rw [← hk, add_sub_cancel_right]
    have hx : outLink u = inLink v := congrArg (fun x ↦ (x, true)) (Prod.ext he hy)
    change outLink u ∈ S
    rw [hx]
    exact hb
  refine h.2 _ hb _ ((ℓ).mem_inner.2 ((pass L).last_inner hu')) ?_
  change 2 * (u.2 + 1).val + 1 < tick (inLink v)
  simp only [tick, inLink, sub_add_cancel, ↓reduceIte, step hu']
  omega

theorem space (h : Earlier (ℓ).inner (pass L).score S) :
    ((pass L).frontier S).card ≤ L := by
  refine le_trans ?_ (ZMod.card L).le
  refine card_le_card_of_injOn Prod.fst (fun _ _ ↦ mem_univ _) ?_
  intro u hu v hv he
  exact Prod.ext he (ZMod.val_injective _ (le_antisymm
    (order h hv hu he.symm) (order h hu hv he)))

/-- Whenever the vertical control is still present, at least one
column of the moving row is empty. -/
theorem before_release (h : Earlier (ℓ).inner (pass L).score S)
    (hl : true ∈ (ℓ).live S) : ((pass L).frontier S).card < L := by
  obtain ⟨e, he, hm⟩ : ∃ e ∉ S, (ℓ).mark e = some true := by
    obtain ⟨e, he⟩ := marks (L := L) true
    by_cases hs : e ∈ S
    · exact Layout.mem_live.1 hl _ hs he
    exact ⟨_, hs, he⟩
  rcases e with ⟨⟨x, y⟩, d⟩
  cases d
  · simp [loop, marker] at hm
  have hy : y = -1 := eq_neg_of_add_eq_zero_left (by simpa [loop, marker] using hm)
  subst y
  have miss (v : 𝒱) (hv : v ∈ (pass L).frontier S) : v.1 ≠ x := by
    intro hx
    obtain ⟨hv', hd, _⟩ := (pass L).mem_frontier.1 hv
    apply he
    by_cases hy : v.2 = 0
    · simpa only [pass, inLink, hx, hy, zero_sub] using hd
    have hc : (0 : ZMod L) ≠ -1 := by
      intro hh
      have : (1 : ZMod L) = 0 := neg_eq_zero.1 hh.symm
      exact hy (by rw [← mul_one v.2, this, mul_zero])
    apply h.2 _ hd
    · apply (ℓ).mem_inner.2
      exact fun h ↦ hc (by simpa [loop, squareTorus] using core.1 h.2)
    change tick ((x, -1), true) < tick (inLink v)
    have hh := mt (ZMod.val_eq_zero v.2).mp hy
    simp only [tick, inLink, neg_add_cancel, sub_add_cancel, ZMod.val_zero, ↓reduceIte]
    omega
  have ht : ((pass L).frontier S).card ≤ ((univ : Finset (ZMod L)).erase x).card := by
    refine card_le_card_of_injOn Prod.fst
      (fun v hv ↦ mem_erase.2 ⟨miss v hv, mem_univ _⟩) ?_
    intro u hu v hv hx
    exact Prod.ext hx (ZMod.val_injective _ (le_antisymm
      (order h hv hu hx.symm) (order h hu hv hx)))
  rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at ht
  have := NeZero.pos L
  omega

theorem width : (pass L).Width (2 * L) := by
  rintro S hs ⟨⟩
  have hk : ((pass L).kept S ()).card ≤ L + ((pass L).frontier S).card :=
    (card_filter_le _ _).trans ((card_union_le ..).trans (Nat.add_le_add_right size _))
  have hr : (ℓ).root ∈ (pass L).kept S () :=
    (pass L).mem_kept.2 ⟨.inl root, rfl⟩
  have hn := card_pos.2 ⟨_, hr⟩
  rw [card_erase_of_mem hr, Layout.central, ite_eq_left (show () = (ℓ).home from rfl)]
  by_cases hl : true ∈ (ℓ).live S
  · have := before_release hs hl
    have hm := card_le_univ ((ℓ).live S)
    rw [Fintype.card_bool] at hm
    omega
  have hm : (ℓ).live S ⊆ {false} := by
    rintro (_ | _) h
    exacts [mem_singleton_self _, (hl h).elim]
  have := card_le_card hm
  rw [card_singleton] at this
  have hh := space hs
  omega

variable (G : Type) [Group G] in
theorem route :
    (ℓ).Route G (2 * L) (2 * L ^ 2 - 1) ((pass L).running ∅) Layout.output := by
  have hh := Layout.Timing.route_one G valid width (by have := NeZero.pos L; omega)
    root connected marks (l := loop L) (fun i ↦ (ℓ).small (by
      simpa only [Bag.fits, Layout.readyLinks, card_empty, zero_add] using outgoing i))
  simpa only [Fintype.card_prod, Fintype.card_bool, ZMod.card, ← sq,
    Nat.mul_comm (_ ^ 2) 2] using hh

end LGT.SquareTorus.Tile.Rim

end
