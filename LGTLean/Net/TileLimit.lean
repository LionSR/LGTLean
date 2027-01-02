/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Limits of densities from copies of small systems in large ones

`LGT.exists_tendsto_of_tile`: let `x L` be a bounded sequence, for instance an energy per volume,
such that `((k L) ^ d / M ^ d) (x L - β L) ≤ x M` if `k` copies of the side `L` fit into the side
`M` in each direction, where `β L → 0`. Then `x L` converges.
-/

open Filter Topology

namespace LGT

/-- The part of a large cube that is filled by copies of a small one. -/
theorem tendsto_mul_natDiv_div (L : ℕ) (hL : 0 < L) (d : ℕ) :
    Tendsto (fun M : ℕ ↦ ((M / L * L : ℕ) : ℝ) ^ d / (M : ℝ) ^ d) atTop (𝓝 1) := by
  have h0 : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have h1 := (((tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / (L : ℝ))
    (by positivity)).comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (L : ℝ)).pow d
  rw [one_div_mul_cancel h0.ne', one_pow] at h1
  refine h1.congr fun M ↦ ?_
  simp only [Function.comp_apply]
  rw [one_div, inv_mul_eq_div, Nat.floor_div_eq_div, ← div_pow, Nat.cast_mul]
  congr 1
  ring

/-- **A density converges** if copies of a small system bound that of a large one from below. -/
theorem exists_tendsto_of_tile {d : ℕ} {x β : ℕ → ℝ} {C : ℝ} (hx : ∀ L, 2 ≤ L → |x L| ≤ C)
    (hβ : Tendsto β atTop (𝓝 0)) (h : ∀ k L M : ℕ, 0 < k → 2 ≤ L → k * L ≤ M →
      ((k * L : ℕ) : ℝ) ^ d / (M : ℝ) ^ d * (x L - β L) ≤ x M) :
    ∃ e, Tendsto x atTop (𝓝 e) := by
  have hC : ∀ᶠ L in atTop, |x L| ≤ C := (eventually_ge_atTop 2).mono hx
  have hb1 : IsBoundedUnder (· ≤ ·) atTop x := ⟨C, eventually_map.2 (hC.mono fun L h ↦
    (abs_le.1 h).2)⟩
  have hb2 : IsBoundedUnder (· ≥ ·) atTop x := ⟨-C, eventually_map.2 (hC.mono fun L h ↦
    (abs_le.1 h).1)⟩
  have h1 : ∀ L, 2 ≤ L → x L - β L ≤ liminf x atTop := fun L hL ↦ by
    have h2 := (tendsto_mul_natDiv_div L (by omega) d).mul_const (x L - β L)
    rw [one_mul] at h2
    rw [← h2.liminf_eq]
    refine liminf_le_liminf ?_ h2.isBoundedUnder_ge hb1.isCoboundedUnder_ge
    filter_upwards [eventually_ge_atTop L] with M hM
    exact h (M / L) L M (Nat.div_pos hM (by omega)) hL (Nat.div_mul_le_self M L)
  refine ⟨liminf x atTop, tendsto_of_le_liminf_of_limsup_le le_rfl ?_ hb1 hb2⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine limsup_le_of_le hb2.isCoboundedUnder_le ?_
  filter_upwards [eventually_ge_atTop 2, hβ.eventually (gt_mem_nhds hε)] with L hL h3
  linarith [h1 L hL]

end LGT
