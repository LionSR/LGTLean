/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusTrees

/-!
# A regular family of simultaneous trees

Index the cuts by the excluded vertex and the direction choice. Each
link belongs to exactly `L² - 1` cuts. Double counting gives a cut
capturing the optimal uniform fraction of any distribution of costs.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- A family indexed by links, with no need to generate permutations exhaustively. -/
def treeAt (p : ℰ) := weave (Equiv.swap p.1.2 p.1.1) p.1.2 p.2

theorem treeAt_cut (p : ℰ) : TreeCut (treeAt p) := tree_weave _ _ _

theorem treeAt_count (e : ℰ) :
    (univ.filter (fun p ↦ e ∈ treeAt p)).card = L ^ 2 - 1 := by
  rcases e with ⟨⟨x, y⟩, d⟩
  rw [← Nat.cast_id (univ.filter _).card, ← sum_boole, Fintype.sum_prod_type]
  have hv (v : 𝒱) : (∑ b : Bool, if ((x, y), d) ∈ treeAt (v, b) then 1 else 0) =
      if (x, y) ≠ v then 1 else 0 := by
    rcases v with ⟨i, j⟩
    rw [Fintype.sum_bool]
    unfold treeAt
    simp only [mem_weave, Equiv.swap_apply_left]
    cases d <;> split_ifs <;> simp_all
  simp only [hv, sum_boole, Nat.cast_id, filter_ne, card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_prod, ZMod.card, sq]

theorem treeAt_sum (f : ℰ → ℕ) :
    (∑ p : ℰ, ∑ e ∈ treeAt p, f e) = (L ^ 2 - 1) * ∑ e, f e := by
  have hf (p : ℰ) : ∑ e ∈ treeAt p, f e = ∑ e : ℰ, if e ∈ treeAt p then f e else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hf]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun e _ ↦ by rw [← sum_filter, sum_const, smul_eq_mul, treeAt_count]

/-- No larger universal fraction can hold, by taking constant weights. -/
theorem exists_heavy_tree (f : ℰ → ℕ) :
    ∃ D : Finset ℰ, TreeCut D ∧
      (L ^ 2 - 1) * (∑ e, f e) ≤ L ^ 2 * 2 * ∑ e ∈ D, f e := by
  obtain ⟨p, _, hp⟩ := exists_max_image (univ : Finset ℰ) (fun p ↦ ∑ e ∈ treeAt p, f e)
    univ_nonempty
  refine ⟨_, treeAt_cut p, ?_⟩
  rw [← treeAt_sum]
  exact (sum_le_sum hp).trans_eq (by
    rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card,
      Fintype.card_bool, ← sq, smul_eq_mul])

theorem exists_tree_inter (S : Finset ℰ) :
    ∃ D : Finset ℰ, TreeCut D ∧ (L ^ 2 - 1) * S.card ≤ L ^ 2 * 2 * (D ∩ S).card := by
  obtain ⟨D, hd, h⟩ := exists_heavy_tree (fun e ↦ if e ∈ S then 1 else 0)
  exact ⟨D, hd, by simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] using h⟩

end LGT.SquareTorus

end
