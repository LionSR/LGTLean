/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.OccupiedCuts

/-!
# When a relative Casimir estimate resolves binding

If all string energies are between `1 - θ` and `1` times a common
multiple of the exterior Casimir, `(N-1) θ < 1` suffices for strict
binding against arbitrary nontrivial splittings at `N ≥ 3`. The constant
is sharp for this information alone, already at charge two. We also
resolve the coefficient of the `1/N` term in the ratio to the fundamental
string whenever `N θ` tends to zero.

The reference electric law is arXiv:hep-lat/0107007v2, (56)–(59).
The estimates here are implications of relative error bars.
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ} [NeZero N] {q : ZMod N}

/-- A uniform fractional margin for the cheapest possible splitting. -/
theorem fluxCost_le_mul_unforcedPrice (hN : 3 ≤ N) (hq : q ≠ 0) :
    fluxCost q ≤ ((N : ℝ) - 2) * (2 * unforcedPrice q) := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := unforcedPrice_pos hq
  by_cases hm : 2 ≤ q.valMinAbs.natAbs
  swap
  · have he : fluxCost q = 2 * unforcedPrice q := by
      have hj : q.valMinAbs ≠ 0 := mt (ZMod.valMinAbs_eq_zero q).mp hq
      rw [unforcedPrice, ite_eq_right hm, fluxCost_eq_minAbs,
        show q.valMinAbs.natAbs = 1 by omega, exteriorCasimir_one, mul_div_cancel₀ _ two_ne_zero]
    rw [he]
    exact le_mul_of_one_le_left (by positivity) (by linarith only [hn])
  let m : ℝ := q.valMinAbs.natAbs
  have hm' : 2 ≤ m := by unfold m; exact_mod_cast hm
  have h : m * (N - m : ℝ) ≤ ((N : ℝ) - 2) * (2 * (m - 1)) := by
    linarith only [sq_nonneg (m - 2),
      mul_nonneg (sub_nonneg.mpr hm') (show (0 : ℝ) ≤ N by positivity)]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (((N : ℝ) + 1) / N) / 2 by positivity)
  rw [fluxCost_eq_minAbs, exteriorCasimir, unforcedPrice, ite_eq_left hm]
  unfold m at h'
  convert h' using 1 <;> ring

variable {W θ : ℝ} {V : ZMod N → ℝ}
  (hW : 0 < W)
  (hV : ∀ a, a ≠ 0 → V a ∈ Set.Icc ((1 - θ) * (W * fluxCost a)) (W * fluxCost a))

include hW hV in
/-- **Strict binding** for every fragmentation with nonzero components,
including ones with cancellation or wrapping modulo `N`. -/
theorem lt_sum_of_relative_fluxCost (hN : 3 ≤ N) (hθ : ((N : ℝ) - 1) * θ < 1)
    {I : Type*} {s : Finset I} {b : I → ZMod N} (hq : q ≠ 0)
    (hb : ∀ i ∈ s, b i ≠ 0) (hs : 2 ≤ s.card) (he : ∑ i ∈ s, b i = q) :
    V q < ∑ i ∈ s, V (b i) := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hθ' : 0 < 1 - θ := by
    by_contra! h
    exact hθ.not_ge (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have hC (i : I) (hi : i ∈ s) : fundamentalCasimir (Fin N) ≤ fluxCost (b i) := by
    by_cases hm : 2 ≤ (b i).valMinAbs.natAbs
    · exact (fundamentalCasimir_lt_fluxCost hm).le
    have hj : (b i).valMinAbs ≠ 0 := mt (ZMod.valMinAbs_eq_zero _).mp (hb i hi)
    rw [fluxCost_eq_minAbs, show (b i).valMinAbs.natAbs = 1 by omega, exteriorCasimir_one]
  have hp := unforcedPrice_pos hq
  have hsplit := fluxCost_add_unforcedPrice_le hq (fun _ _ ↦ le_rfl) hC hs he
  have hh : fluxCost q + 2 * unforcedPrice q ≤ ∑ i ∈ s, fluxCost (b i) :=
    (add_le_add_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hp.le) _).trans hsplit
  have hgap : fluxCost q < (1 - θ) * (fluxCost q + 2 * unforcedPrice q) := by
    rcases le_total θ 0 with ht | ht
    · linarith only [hp, mul_nonpos_of_nonpos_of_nonneg ht (add_pos (fluxCost_pos hq)
        (mul_pos two_pos hp)).le]
    linarith only [mul_lt_mul_of_pos_right hθ hp,
      mul_le_mul_of_nonneg_left (fluxCost_le_mul_unforcedPrice hN hq) ht]
  refine (hV q hq).2.trans_lt (lt_of_lt_of_le ?_
    (sum_le_sum fun i hi ↦ (hV _ (hb i hi)).1))
  rw [← mul_sum, ← mul_sum, mul_left_comm]
  exact mul_lt_mul_of_pos_left (hgap.trans_le (mul_le_mul_of_nonneg_left hh hθ'.le)) hW

private theorem relative_ratio {x y t u : ℝ} (ht : 0 < t) (hu : 0 ≤ u)
    (hx : x ∈ Set.Icc ((1 - θ) * (t * u)) (t * u))
    (hy : y ∈ Set.Icc ((1 - θ) * t) t) (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    |u - x / y| ≤ 2 * θ * u := by
  have hy' : 0 < y := (mul_pos (show 0 < 1 - θ by linarith [hθ.2]) ht).trans_le hy.1
  have h := mul_le_mul_of_nonneg_left hy.2 hu
  have h' := mul_le_mul_of_nonneg_left hy.1 hu
  have ht' : t ≤ 2 * y := by linarith only [hy.1, mul_le_mul_of_nonneg_right hθ.2 ht.le]
  have hδ := mul_le_mul_of_nonneg_left ht' (mul_nonneg hθ.1 hu)
  rw [abs_le, le_sub_comm, div_le_iff₀ hy', sub_le_comm, le_div_iff₀ hy']
  constructor <;> linarith only [h, h', hx.1, hx.2, hδ]

include hW hV in
/-- **Resolving the `1/N` correction.** With `m = min(q,N-q)` the
rescaled binding deficit differs from `m (m-1)` by at most
`2 m (N-1) θ`, independently of the overall scale `W`. -/
theorem ratio_of_relative_fluxCost (hN : 2 ≤ N) (hq : q ≠ 0)
    (hθ : θ ∈ Set.Icc 0 (1 / 2)) :
    let m : ℝ := q.valMinAbs.natAbs
    |((N : ℝ) - 1) * (m - V q / V 1) - m * (m - 1)| ≤ 2 * θ * m * (N - 1 : ℝ) := by
  intro m
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) - 1 := by linarith only [hn]
  have h₁ : (1 : ZMod N) ≠ 0 := by
    have h : (1 : ZMod N).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
    exact fun he ↦ by simp [he] at h
  have hc := fluxCost_pos h₁
  let u := fluxCost q / fluxCost (1 : ZMod N)
  have hu : 0 ≤ u := (div_pos (fluxCost_pos hq) hc).le
  have he : ((N : ℝ) - 1) * (m - u) = m * (m - 1) := by
    have hl : fluxCost (1 : ZMod N) = exteriorCasimir N 1 := by
      simp [fluxCost, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hN]
    unfold u
    rw [hl, fluxCost_eq_minAbs, exteriorCasimir, exteriorCasimir, Nat.cast_one]
    unfold m
    field_simp
    ring
  have hl : u ≤ m := by
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hn'
    rw [he]
    have hj : q.valMinAbs ≠ 0 := mt (ZMod.valMinAbs_eq_zero _).mp hq
    have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ q.valMinAbs.natAbs by omega)
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hm)
  have hv := hV q hq
  rw [show W * fluxCost q = W * fluxCost (1 : ZMod N) * u by
    unfold u; rw [mul_assoc, mul_div_cancel₀ _ hc.ne']] at hv
  have h := relative_ratio (mul_pos hW hc) hu hv (hV _ h₁) hθ
  rw [← he, ← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_pos hn', mul_comm]
  exact mul_le_mul_of_nonneg_right
    (h.trans (mul_le_mul_of_nonneg_left hl (mul_nonneg zero_le_two hθ.1))) hn'.le

end LGT.RepFunctions

