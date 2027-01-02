/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Excess

/-!
# The energy of splitting a flux of the centre of `SU(N)` between several links

Setting: a state of a link has a charge `x ∈ ℤ/N` under the centre of `SU(N)`, and its least
electric energy is `c(x) = (N + 1) k (N - k) / (2 N)`, `0 ≤ k < N` the representative of `x`
(`fluxCost`), attained by the `k`-th exterior power, in the normalization of
arXiv:hep-lat/0107007v2, (56)–(59). If a flux `x` passes through several links with the charges
`x_e`, `∑ x_e = x`, its energy is at least `∑ c(x_e)`. This file contains only the arithmetic of
these numbers.

The function `c` is subadditive, so the flux has the least energy in a single link. If at least
two of the `x_e` are nonzero, then

`∑ c(x_e) ≥ c(x) + Δ(x)`, with `Δ(x) = ((N + 1)/N) (min(N, s) - 1) ≥ (N + 1)/N` (`splittingGap`)

for `N ≥ 2`, uniformly in the number of links. Here `s` (`exteriorSeparation N k`) is the smaller of
the numbers `k` and `N - k`, where a number below two is replaced by `N + 1`.
More precisely, every occupied link beyond the first costs at least `π_N` (`linkPrice`), which is
`(N + 1)/N` for `N ≥ 3` and `3/4` for `N = 2`.

## Main definitions

* `LGT.RepFunctions.fluxCost`, `LGT.RepFunctions.splittingGap`, `LGT.RepFunctions.linkPrice`

## Main results

* `LGT.RepFunctions.fluxCost_sum_le`, `LGT.RepFunctions.fluxCost_sum_gap`,
  `LGT.RepFunctions.fluxCost_count`
-/

open Finset
noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N]

/-- The least Casimir number `c(x) = (N + 1) k (N - k) / (2 N)` of a representation of `SU(N)`
with the central charge `x`, where `0 ≤ k < N` represents `x`. -/
def fluxCost (x : ZMod N) : ℝ := exteriorCasimir N x.val

theorem fluxCost_zero (N : ℕ) [NeZero N] : fluxCost (0 : ZMod N) = 0 := by
  simp [fluxCost, exteriorCasimir_zero]

/-- The additional energy `Δ(x) = ((N + 1)/N) (min(N, s) - 1)` of a flux `x` split into at least
two nonzero parts, where `s = exteriorSeparation N k` for the representative `k` of `x`. -/
def splittingGap (x : ZMod N) : ℝ :=
  ((N : ℝ) + 1) / N * ((min N (exteriorSeparation N x.val) : ℕ) - 1 : ℝ)

theorem splittingGap_le_separation (x : ZMod N) :
    splittingGap x ≤ exteriorSeparation N x.val := by
  have hn : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  let m := min N (exteriorSeparation N x.val)
  have hl : (m : ℝ) ≤ N := by exact_mod_cast min_le_left N (exteriorSeparation N x.val)
  refine le_trans (b := (m : ℝ)) ?_ (by exact_mod_cast min_le_right N (exteriorSeparation N x.val))
  change ((N : ℝ) + 1) / N * ((m : ℝ) - 1) ≤ m
  field_simp
  linarith

/-- `Δ(0) = (N + 1)(N - 1)/N`. -/
theorem splittingGap_zero (N : ℕ) [NeZero N] :
    splittingGap (0 : ZMod N) = ((N : ℝ) + 1) / N * (N - 1) := by
  simp only [splittingGap, ZMod.val_zero, exteriorSeparation, tsub_zero]
  congr 3
  split_ifs <;> omega

/-- The splitting energy is largest for the zero flux: `Δ(x) ≤ Δ(0)`. -/
theorem splittingGap_le_zero (x : ZMod N) :
    splittingGap x ≤ splittingGap (0 : ZMod N) := by
  rw [splittingGap_zero, splittingGap]
  refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) (by positivity)
  exact_mod_cast min_le_left N (exteriorSeparation N x.val)

/-- `Δ(x) ≥ (N + 1)/N` for `N ≥ 2`. -/
theorem splittingGap_ge_one (hN : 2 ≤ N) (x : ZMod N) :
    ((N : ℝ) + 1) / N ≤ splittingGap x := by
  have h : 2 ≤ min N (exteriorSeparation N x.val) :=
    le_min hN (exteriorSeparation_ge_two x.val_lt)
  have hh : (2 : ℝ) ≤ min N (exteriorSeparation N x.val) := by exact_mod_cast h
  exact le_mul_of_one_le_right (by positivity) (by linarith)

theorem splittingGap_pos (hN : 2 ≤ N) (x : ZMod N) :
    0 < splittingGap x := lt_of_lt_of_le (by positivity) (splittingGap_ge_one hN x)

/-- The energy gained by merging two fluxes with the representatives `k` and `l`:
`c(x) + c(y) - c(x + y)` is `((N + 1)/N) k l` if `k + l < N`, and `((N + 1)/N) (N - k) (N - l)`
otherwise. -/
theorem fluxCost_add_formula (x y : ZMod N) :
    fluxCost x + fluxCost y - fluxCost (x + y) =
      ((N : ℝ) + 1) / N * if x.val + y.val < N then (x.val : ℝ) * y.val
                          else ((N : ℝ) - x.val) * (N - y.val : ℝ) := by
  simp only [fluxCost, exteriorCasimir, ZMod.val_add]
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h, Nat.cast_add]
    ring
  · have hh : x.val + y.val - N < N := by have := x.val_lt; have := y.val_lt; omega
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt hh, Nat.cast_sub (le_of_not_gt h),
      Nat.cast_add]
    ring

private theorem pair_gap {x y : ZMod N} (hx : x ≠ 0) (hy : y ≠ 0) :
    splittingGap (x + y) ≤ fluxCost x + fluxCost y - fluxCost (x + y) := by
  have hx' := mt (ZMod.val_eq_zero x).mp hx
  have hy' := mt (ZMod.val_eq_zero y).mp hy
  have hxN := x.val_lt
  have hyN := y.val_lt
  rw [fluxCost_add_formula, splittingGap]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have he : (min N (exteriorSeparation N (x + y).val) : ℕ) ≤
      if x.val + y.val < N then x.val + y.val else N - x.val + (N - y.val) := by
    rw [ZMod.val_add]
    unfold exteriorSeparation
    by_cases h : x.val + y.val < N
    · rw [Nat.mod_eq_of_lt h]
      split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt
        (show x.val + y.val - N < N by omega)]
      split_ifs <;> omega
  split_ifs with h
  · rw [ite_eq_left h] at he
    have hl := Nat.cast_le (α := ℝ) |>.mpr he
    rw [Nat.cast_add] at hl
    have hx₁ : (1 : ℝ) ≤ x.val := by exact_mod_cast (show 1 ≤ x.val by omega)
    have hy₁ : (1 : ℝ) ≤ y.val := by exact_mod_cast (show 1 ≤ y.val by omega)
    nlinarith
  · rw [ite_eq_right h] at he
    have hl := Nat.cast_le (α := ℝ) |>.mpr he
    rw [Nat.cast_add, Nat.cast_sub hxN.le, Nat.cast_sub hyN.le] at hl
    have hx₁ : (x.val : ℝ) + 1 ≤ N := by exact_mod_cast hxN
    have hy₁ : (y.val : ℝ) + 1 ≤ N := by exact_mod_cast hyN
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hy₁)]

/-- `c(x + y) + Δ(x + y) ≤ c(x) + c(y)` for two nonzero fluxes `x`, `y`. -/
theorem fluxCost_add_gap {x y : ZMod N} (hx : x ≠ 0) (hy : y ≠ 0) :
    fluxCost (x + y) + splittingGap (x + y) ≤ fluxCost x + fluxCost y := by
  linarith only [pair_gap hx hy]

/-- The energy is subadditive: `c(x + y) ≤ c(x) + c(y)`. -/
theorem fluxCost_add_le (x y : ZMod N) : fluxCost (x + y) ≤ fluxCost x + fluxCost y := by
  by_cases hx : x = 0
  · simp [hx, fluxCost_zero]
  by_cases hy : y = 0
  · simp [hy, fluxCost_zero]
  have hN : 2 ≤ N := by
    have := mt (ZMod.val_eq_zero x).mp hx
    have := x.val_lt
    omega
  linarith only [fluxCost_add_gap hx hy, splittingGap_pos hN (x + y)]

variable {E : Type*}

/-- `c(∑ x_i) ≤ ∑ c(x_i)` for any finite family of fluxes. -/
theorem fluxCost_sum_le (s : Finset E) (x : E → ZMod N) :
    fluxCost (∑ i ∈ s, x i) ≤ ∑ i ∈ s, fluxCost (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fluxCost_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (fluxCost_add_le _ _).trans (add_le_add le_rfl ih)

/-- **The energy of a split flux**: if at least two of the fluxes `x_e`, `e ∈ s`, are nonzero,
then `c(x) + Δ(x) ≤ ∑ c(x_e)` with `x = ∑ x_e`. Fluxes that cancel each other are included. -/
theorem fluxCost_sum_gap {s : Finset E} {x : E → ZMod N}
    {i j : E} (hi : i ∈ s) (hj : j ∈ s) (hne : j ≠ i) (hx : x i ≠ 0) (hy : x j ≠ 0) :
    fluxCost (∑ e ∈ s, x e) + splittingGap (∑ e ∈ s, x e) ≤
      ∑ e ∈ s, fluxCost (x e) := by
  classical
  rw [← add_sum_erase _ x hi, ← add_sum_erase _ (fun e ↦ fluxCost (x e)) hi]
  by_cases h : ∑ e ∈ s.erase i, x e = 0
  · have hj' : j ∈ s.erase i := mem_erase.mpr ⟨hne, hj⟩
    rw [h, add_zero, add_le_add_iff_left]
    rw [← add_sum_erase _ x hj'] at h
    have hu : ∑ e ∈ (s.erase i).erase j, x e ≠ 0 := by
      intro he
      rw [he, add_zero] at h
      contradiction
    have hp := fluxCost_add_gap hy hu
    rw [h, fluxCost_zero, zero_add] at hp
    rw [← add_sum_erase _ (fun e ↦ fluxCost (x e)) hj']
    exact (splittingGap_le_zero _).trans (hp.trans (add_le_add le_rfl (fluxCost_sum_le _ x)))
  exact (fluxCost_add_gap hx h).trans (add_le_add le_rfl (fluxCost_sum_le _ x))

/-- The energy `π_N` of each additional occupied link: `(N + 1)/N` for `N ≠ 2`, and half of it,
`3/4`, for `N = 2`. For `N = 2` two links with cancelling fluxes cost only twice the fundamental
Casimir number, so the full value would be too large. -/
def linkPrice (N : ℕ) : ℝ := ((N : ℝ) + 1) / N * (if N = 2 then 1 / 2 else 1)

omit [NeZero N] in
/-- `3/4 ≤ π_N ≤ 2` for `N ≥ 2`. -/
theorem linkPrice_bounds (hN : 2 ≤ N) : 3 / 4 ≤ linkPrice N ∧ linkPrice N ≤ 2 := by
  have hn : (0 : ℝ) < N := by positivity
  unfold linkPrice
  split_ifs with h
  · norm_num [h]
  rw [mul_one]
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  constructor <;> field_simp <;> linarith

/-- `π_N ≤ Δ(x)` for `N ≥ 2`. -/
theorem linkPrice_le_gap (hN : 2 ≤ N) (x : ZMod N) : linkPrice N ≤ splittingGap x := by
  refine le_trans ?_ (splittingGap_ge_one hN x)
  exact mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)

/-- `2 π_N ≤ Δ(0)` for `N ≥ 2`. -/
theorem two_mul_linkPrice_le (hN : 2 ≤ N) : 2 * linkPrice N ≤ splittingGap (0 : ZMod N) := by
  rw [splittingGap_zero, linkPrice, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  split_ifs with h
  · norm_num [h]
  have h₃ : (3 : ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  linarith

private theorem adjusted_subadditive (hN : 2 ≤ N) (x y : ZMod N) :
    fluxCost (x + y) - (if x + y = 0 then 0 else linkPrice N) ≤
      fluxCost x - (if x = 0 then 0 else linkPrice N) +
      (fluxCost y - (if y = 0 then 0 else linkPrice N)) := by
  by_cases hx : x = 0
  · simp [hx, fluxCost_zero]
  by_cases hy : y = 0
  · simp [hy, fluxCost_zero]
  rw [ite_eq_right hx, ite_eq_right hy]
  have h := fluxCost_add_gap hx hy
  split_ifs with hxy
  · rw [hxy] at h
    rw [hxy]
    linarith only [h, two_mul_linkPrice_le hN]
  linarith only [h, linkPrice_le_gap hN (x + y)]

/-- **The energy excess bounds the number of additional occupied links.** For `N ≥ 2` and fluxes
`x_e` with the sum `x`, of which `n` are nonzero, `∑ c(x_e) ≥ c(x) + π_N (n - 1)` if `x ≠ 0`, and
`∑ c(x_e) ≥ π_N n` if `x = 0`. -/
theorem fluxCost_count (hN : 2 ≤ N) (s : Finset E) (x : E → ZMod N) :
    fluxCost (∑ e ∈ s, x e) - (if ∑ e ∈ s, x e = 0 then 0 else linkPrice N) ≤
      ∑ e ∈ s, (fluxCost (x e) - if x e = 0 then 0 else linkPrice N) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fluxCost_zero]
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (adjusted_subadditive hN _ _).trans (add_le_add le_rfl ih)

end LGT.RepFunctions

end
