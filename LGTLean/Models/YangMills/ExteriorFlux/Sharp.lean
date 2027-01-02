/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ExteriorFlux.Cuts

/-!
# The splitting threshold of a residue is attained

For a residue `x ∈ ℤ/N` let `fluxCost x = (N + 1) k (N - k) / (2 N)`, `0 ≤ k < N` the representative
of `x`, be the least Casimir of a representation of `SU(N)` on which the centre acts by `x`. Any two
or more nonzero residues of sum `x` have a total cost of at least `fluxCost x + splittingGap x`
(`Realization/ExteriorFlux/Splitting.lean`). This file shows, for `N ≥ 2`, that the bound is
attained:

* by two nonzero residues, unless `N = 2` and `x ≠ 0`;
* by three residues, of which at least two are not zero, in all cases. For `N = 2` and `x ≠ 0` all
  three are needed.

Only the cost of the links through a cut is considered; to join them to the charges on a lattice,
further links may be necessary. The electric normalization is that of arXiv:hep-lat/0107007v2,
(56)–(59).

## Main results

* `LGT.RepFunctions.exists_pair_splitting`, `LGT.RepFunctions.exists_three_splitting`
-/

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N]

private theorem split_pair {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ N) :
    ∃ a b : ZMod N, a ≠ 0 ∧ b ≠ 0 ∧ a + b = m ∧
      fluxCost a + fluxCost b = fluxCost (m : ZMod N) +
        ((N : ℝ) + 1) / N * ((m : ℝ) - 1) := by
  let a := ((1 : ℕ) : ZMod N)
  let b := ((m - 1 : ℕ) : ZMod N)
  have ha : a.val = 1 := ZMod.val_natCast_of_lt (by omega)
  have hb : b.val = m - 1 := ZMod.val_natCast_of_lt (by omega)
  have he : a + b = m := by
    unfold a b
    rw [← Nat.cast_add, show 1 + (m - 1) = m by omega]
  refine ⟨a, b, fun h ↦ ?_, fun h ↦ ?_, he, ?_⟩
  · rw [h, ZMod.val_zero] at ha
    omega
  · rw [h, ZMod.val_zero] at hb
    omega
  rw [← he, ← sub_eq_iff_eq_add', fluxCost_add_formula, ha, hb,
    Nat.cast_sub (show 1 ≤ m by omega)]
  split_ifs with h
  · push_cast
    ring
  have : m = N := by omega
  rw [this]
  push_cast
  ring

/-- For `N ≥ 2`, and `x = 0` if `N = 2`, there are two nonzero residues `a + b = x` of the total
cost `fluxCost x + splittingGap x`. -/
theorem exists_pair_splitting (hN : 2 ≤ N) (x : ZMod N) (h : N ≠ 2 ∨ x = 0) :
    ∃ a b : ZMod N, a ≠ 0 ∧ b ≠ 0 ∧ a + b = x ∧
      fluxCost a + fluxCost b = fluxCost x + splittingGap x := by
  let m := min N (exteriorSeparation N x.val)
  have hm := le_min hN (exteriorSeparation_ge_two x.val_lt)
  obtain ⟨a, b, ha, hb, he, hc⟩ := split_pair hm (min_le_left _ _)
  have hx : x.val = m ∨ N - x.val = m := by
    have := x.val_lt
    have : N ≠ 2 ∨ x.val = 0 := h.imp_right (ZMod.val_eq_zero x).mpr
    unfold m exteriorSeparation
    split_ifs <;> omega
  change fluxCost a + fluxCost b = fluxCost (m : ZMod N) + splittingGap x at hc
  change a + b = m at he
  rcases hx with hx | hx
  · have hh : (m : ZMod N) = x := hx ▸ ZMod.natCast_zmod_val x
    exact ⟨a, b, ha, hb, he.trans hh, hc.trans (by rw [hh])⟩
  · have hh : (m : ZMod N) = -x := by
      rw [← hx, Nat.cast_sub x.val_lt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    refine ⟨-a, -b, neg_ne_zero.mpr ha, neg_ne_zero.mpr hb, ?_, ?_⟩
    · rw [← neg_add, he, hh, neg_neg]
    rw [fluxCost_neg, fluxCost_neg, hc, hh, fluxCost_neg]

/-- For `N ≥ 2` and every `x` there are residues `a + b + c = x` with `a, b ≠ 0` of the total cost
`fluxCost x + splittingGap x`. -/
theorem exists_three_splitting (hN : 2 ≤ N) (x : ZMod N) :
    ∃ a b c : ZMod N, a ≠ 0 ∧ b ≠ 0 ∧ a + b + c = x ∧
      fluxCost a + fluxCost b + fluxCost c = fluxCost x + splittingGap x := by
  by_cases h : N ≠ 2 ∨ x = 0
  · obtain ⟨a, b, ha, hb, he, hc⟩ := exists_pair_splitting hN x h
    exact ⟨a, b, 0, ha, hb, by rw [he, add_zero], by rw [fluxCost_zero, add_zero, hc]⟩
  push Not at h
  obtain ⟨rfl, hx⟩ := h
  have hv : x.val = 1 := by
    have := mt (ZMod.val_eq_zero x).mp hx
    have := x.val_lt
    omega
  have he : x + x = 0 := by
    apply ZMod.val_injective 2
    rw [ZMod.val_add, hv, ZMod.val_zero]
  refine ⟨x, x, x, hx, hx, by rw [he, zero_add], ?_⟩
  norm_num [fluxCost, exteriorCasimir, hv, splittingGap, exteriorSeparation]

end LGT.RepFunctions

end
