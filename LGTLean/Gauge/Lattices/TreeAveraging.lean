/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TorusTrees

/-!
# A spanning tree that carries almost half of any weight on the links

On the torus `LGT.squareTorus L` with the vertices `(x, y)`, `x, y : ZMod L`, the link
`((x, y), false)` leads to `(x + 1, y)` and the link `((x, y), true)` to `(x, y + 1)`. A set of
links is a simultaneous spanning tree (`LGT.SquareTorus.TreeCut`) if it has `L² - 1` elements and
contains no closed path of the torus nor, with each link replaced by the crossing one, of the dual
lattice. This file constructs `2 L²` such sets, one for each link `p` (`LGT.SquareTorus.treeAt p`),
in such a way that each link lies in exactly `L² - 1` of them. Hence for each weight `f` on the
links with values in `ℕ` one of the sets satisfies

  `∑_{e ∈ D} f e ≥ (L² - 1) / (2 L²) ∑_e f e`

(`LGT.SquareTorus.exists_heavy_tree`). For a constant weight this is an equality, so that the
factor cannot be improved.

## Main definitions

* `LGT.SquareTorus.treeAt` — the family of simultaneous spanning trees.

## Main results

* `LGT.SquareTorus.treeAt_count` — each link lies in `L² - 1` of them.
* `LGT.SquareTorus.exists_heavy_tree` — a tree with a large part of a given weight.
* `LGT.SquareTorus.exists_tree_inter` — a tree with a large part of a given set of links.
-/

open Finset

noncomputable section

namespace LGT.SquareTorus

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable [NeZero L] {D : Finset ((ZMod L × ZMod L) × Bool)}

/-- The simultaneous spanning tree with the index `p = ((i, j), b)`. It has one link at each vertex
other than `(i, j)`, in the direction `b` at `(x, y)` unless `x` is the image of `y` under the
transposition of `i` and `j`, and in the other direction there. -/
def treeAt (p : ℰ) := weave (Equiv.swap p.1.2 p.1.1) p.1.2 p.2

/-- Each set of the family is a spanning tree of the torus and of its dual. -/
theorem treeAt_cut (p : ℰ) : TreeCut (treeAt p) := tree_weave _ _ _

/-- Each link lies in exactly `L² - 1` sets of the family. -/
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

/-- The sums of a weight over the sets of the family add up to `L² - 1` times the total weight. -/
theorem treeAt_sum (f : ℰ → ℕ) :
    (∑ p : ℰ, ∑ e ∈ treeAt p, f e) = (L ^ 2 - 1) * ∑ e, f e := by
  have hf (p : ℰ) : ∑ e ∈ treeAt p, f e = ∑ e : ℰ, if e ∈ treeAt p then f e else 0 := by
    rw [← sum_filter]
    simp
  simp_rw [hf]
  rw [sum_comm, mul_sum]
  exact sum_congr rfl fun e _ ↦ by rw [← sum_filter, sum_const, smul_eq_mul, treeAt_count]

/-- For each weight `f` on the links with values in `ℕ`, some simultaneous spanning tree `D` of the
torus and its dual satisfies `(L² - 1) ∑_e f e ≤ 2 L² ∑_{e ∈ D} f e`. Equality holds for constant
weights. -/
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

/-- For each set `S` of links, some simultaneous spanning tree `D` of the torus and its dual
satisfies `(L² - 1) |S| ≤ 2 L² |D ∩ S|`. -/
theorem exists_tree_inter (S : Finset ℰ) :
    ∃ D : Finset ℰ, TreeCut D ∧ (L ^ 2 - 1) * S.card ≤ L ^ 2 * 2 * (D ∩ S).card := by
  obtain ⟨D, hd, h⟩ := exists_heavy_tree (fun e ↦ if e ∈ S then 1 else 0)
  exact ⟨D, hd, by simpa only [sum_boole, Nat.cast_id, filter_mem_eq_inter, univ_inter] using h⟩

end LGT.SquareTorus

end
