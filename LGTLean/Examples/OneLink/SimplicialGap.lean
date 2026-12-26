/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.SimplicialFirstOrder

/-!
# The first-order transition of the simplicial chiral models for all `d > 4`

hep-th/9508015 and hep-lat/9609003 find numerically, for `d > 4`, a transition of first order at
`β_c = 1/d`, where `r = a_c²` does not vanish. Here, for the source's effective action and every
real `d > 4`:

* there is `c > 0` such that `min_i x_i + r ≥ c` for every number `N` of eigenvalues and every
  minimizer at `β = 1/d` (`LGT.OneLink.exists_critical_ge`);
* no limit of `scMin N d β / N²` for `N → ∞` is differentiable in `β` at `1/d`
  (`LGT.OneLink.not_differentiableAt_limit_of_four_lt`).

For `d ≤ 4` the parameter is at most `1/N` (`LGT.OneLink.IsMinimizer.critical_le`).

## The proof

Let `z_k² = x_k + r`, so that the mean of `1/z` is `1`. The equation of the critical point, tested
with `ψ(z)/z²`, becomes a sum over pairs with the weights `1/z²` in which `ψ` enters only through
differences (`LGT.OneLink.IsCriticalPoint.main_inequality`): for `ψ` decreasing,

`(d-4)/4 ∑ |ψ_k - ψ_j| ≤ ∑ |ψ_k - ψ_j| H(z_k, z_j)`, with `H → 0` for `z_k / z_j → 0`.

The terms of the self-interaction have the right sign by Chebyshev's inequality.

1. `ψ = -log z²` bounds the weight of `1/z²` below `s` by `C N / log(1/s)`
   (`LGT.OneLink.IsCriticalPoint.lowWeight_log`).
2. With a cut-off function `ψ`, the weight below `s_{m+1}` is at most a quarter of the weight below
   `s_m`, for `s_m = s (1 + 2 ^ {-m}) / 2` and `s` small. So there is no eigenvalue below `s/2`.
-/

open Finset Filter

open scoped Topology

namespace LGT.OneLink

variable {N : ℕ} {d : ℝ} {z ψ : Fin N → ℝ}

/-- The equation of the critical eigenvalues `z_k²` at `β = 1/d`, with the constraint `J = 1`. -/
structure IsCriticalPoint (d : ℝ) (z : Fin N → ℝ) : Prop where
  pos : ∀ k, 0 < z k
  inj : Function.Injective z
  sum : ∑ k, (z k)⁻¹ = N
  eq : ∀ k, 4 * ∑ j, (z j ^ 2 - z k ^ 2)⁻¹ = d * (∑ j, (z j * (z k + z j))⁻¹ - N / 2)

theorem IsMinimizer.isCriticalPoint {x : Fin N → ℝ} (hN : 0 < N) (hd : 0 < d)
    (hm : IsMinimizer (1 / d) d x) : IsCriticalPoint d fun k ↦ √(shift x (scR x) k) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : 1 / d * d = 1 := by field_simp
  obtain ⟨hw, hpos, hJ⟩ := hm.shift_scR hN (by positivity) hd h1
  set w := shift x (scR x)
  have hs (i : Fin N) : 0 < √(w i) := Real.sqrt_pos.mpr (hpos i)
  have hsum : ∑ i, (√(w i))⁻¹ = N := by
    rw [scJ, div_eq_one_iff_eq hN0.ne'] at hJ; exact hJ
  refine ⟨hs, fun i j h ↦ hw.mem.2 ((Real.sqrt_inj (hpos i).le (hpos j).le).1 h), hsum,
    fun k ↦ ?_⟩
  have he := eigenvalue_equation hN hd h1 hw hpos hJ k
  have e1 : ∑ j, (√(w j) ^ 2 - √(w k) ^ 2)⁻¹ = ∑ j ∈ univ.erase k, (w j - w k)⁻¹ := by
    rw [← add_sum_erase univ _ (mem_univ k)]
    simp only [Real.sq_sqrt (hpos _).le, sub_self, inv_zero, zero_add]
  have e2 : ∑ j, (√(w j) * (√(w k) + √(w j)))⁻¹ =
      (√(w k))⁻¹ * N - (√(w k))⁻¹ * ∑ j, (√(w k) + √(w j))⁻¹ := by
    rw [← hsum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have := hs j; have := hs k
    field_simp; ring
  rw [e1, e2]
  linarith

/-- The coefficient of the pair of `z`, `z'` in the main inequality. -/
noncomputable def pairH (d a b : ℝ) : ℝ :=
  d / 2 * (min a b / (a + b)) + 2 * (min a b ^ 2 / |a ^ 2 - b ^ 2|)

namespace IsCriticalPoint

variable (h : IsCriticalPoint d z)

include h

theorem sum_pos (hN : 0 < N) : 0 < ∑ k, (z k ^ 2)⁻¹ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact Finset.sum_pos (fun k _ ↦ by have := h.pos k; positivity) univ_nonempty

/-- The equation tested with `ψ / z²`, symmetrized. -/
theorem tested (ψ : Fin N → ℝ) :
    2 * ∑ k, ∑ j, ((z k ^ 2)⁻¹ * ψ k - (z j ^ 2)⁻¹ * ψ j) * (z j ^ 2 - z k ^ 2)⁻¹ =
      d / 2 * ∑ k, ∑ j, (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹ * ((ψ k * z j + ψ j * z k) / (z j + z k)) -
        d * N / 2 * ∑ k, (z k ^ 2)⁻¹ * ψ k := by
  have h1 : ∑ k, ∑ j, ((z k ^ 2)⁻¹ * ψ k - (z j ^ 2)⁻¹ * ψ j) * (z j ^ 2 - z k ^ 2)⁻¹ =
      2 * ∑ k, ∑ j, (z k ^ 2)⁻¹ * ψ k * (z j ^ 2 - z k ^ 2)⁻¹ := by
    have h2 : ∑ k, ∑ j, (z j ^ 2)⁻¹ * ψ j * (z j ^ 2 - z k ^ 2)⁻¹ =
        -∑ k, ∑ j, (z k ^ 2)⁻¹ * ψ k * (z j ^ 2 - z k ^ 2)⁻¹ := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ ↦ by rw [← neg_sub (z j ^ 2) (z k ^ 2), inv_neg]; ring
    simp only [sub_mul, sum_sub_distrib, h2]; ring
  have h3 : ∑ k, ∑ j, (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹ * ((ψ k * z j + ψ j * z k) / (z j + z k)) =
      2 * ∑ k, ∑ j, (z k ^ 2)⁻¹ * ψ k * (z j * (z k + z j))⁻¹ := by
    have h2 : ∑ k, ∑ j, (z j ^ 2)⁻¹ * ψ j * (z k * (z j + z k))⁻¹ =
        ∑ k, ∑ j, (z k ^ 2)⁻¹ * ψ k * (z j * (z k + z j))⁻¹ := sum_comm
    rw [two_mul]
    nth_rewrite 1 [← h2]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    have := h.pos k; have := h.pos j
    rw [add_comm (z k) (z j)]
    field_simp
    ring
  have h4 : 4 * ∑ k, ∑ j, (z k ^ 2)⁻¹ * ψ k * (z j ^ 2 - z k ^ 2)⁻¹ =
      d * ∑ k, ∑ j, (z k ^ 2)⁻¹ * ψ k * (z j * (z k + z j))⁻¹ -
        d * N / 2 * ∑ k, (z k ^ 2)⁻¹ * ψ k := by
    simp only [← mul_sum]
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    linear_combination (z k ^ 2)⁻¹ * ψ k * h.eq k
  rw [h1, h3]
  linarith

/-- The sum of `1/z²`. -/
theorem moment_two : d * N / 2 * ∑ k, (z k ^ 2)⁻¹ =
    (d / 2 - 2) * (∑ k, (z k ^ 2)⁻¹) ^ 2 + 2 * ∑ k, (z k ^ 2)⁻¹ ^ 2 := by
  have h1 := h.tested fun _ ↦ 1
  have h2 : ∑ k, ∑ j, ((z k ^ 2)⁻¹ * 1 - (z j ^ 2)⁻¹ * 1) * (z j ^ 2 - z k ^ 2)⁻¹ =
      (∑ k, (z k ^ 2)⁻¹) ^ 2 - ∑ k, (z k ^ 2)⁻¹ ^ 2 := by
    rw [sq (∑ k, (z k ^ 2)⁻¹), sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← add_sum_erase univ _ (mem_univ k),
      ← add_sum_erase univ (fun j ↦ (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹) (mem_univ k)]
    simp only [sub_self, zero_mul, zero_add]
    rw [← sq, add_sub_cancel_left]
    refine sum_congr rfl fun j hj ↦ ?_
    have a := h.pos k; have b := h.pos j
    have hne : z j ^ 2 - z k ^ 2 ≠ 0 := fun h0 ↦ ne_of_mem_erase hj (h.inj
      ((pow_left_inj₀ b.le a.le two_ne_zero).1 (sub_eq_zero.1 h0)))
    field_simp
  have h3 : ∑ k, ∑ j, (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹ * ((1 * z j + 1 * z k) / (z j + z k)) =
      (∑ k, (z k ^ 2)⁻¹) ^ 2 := by
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ ?_
    have a := h.pos k; have b := h.pos j
    field_simp
  rw [h2, h3] at h1
  simp only [mul_one] at h1
  linarith

theorem sum_le (hN : 0 < N) (hd : 4 < d) : ∑ k, (z k ^ 2)⁻¹ ≤ N * (d / (d - 4)) := by
  have h1 := h.moment_two
  have h2 := h.sum_pos hN
  have h3 : 0 ≤ ∑ k, (z k ^ 2)⁻¹ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  set P := ∑ k, (z k ^ 2)⁻¹
  have h4 : (d / 2 - 2) * P ≤ d * N / 2 := by
    refine le_of_mul_le_mul_right ?_ h2
    nlinarith
  rw [mul_div_assoc', le_div_iff₀ (by linarith)]
  linarith

/-- **The main inequality.** For `ψ` decreasing in `z`, with the weights `1/z²`. -/
theorem main_inequality (hN : 0 < N) (hψ : ∀ k j, z k < z j → ψ j ≤ ψ k) :
    (d - 4) / 4 * ∑ k, ∑ j, (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹ * |ψ k - ψ j| ≤
      ∑ k, ∑ j, (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹ * (|ψ k - ψ j| * pairH d (z k) (z j)) := by
  set W : Fin N → ℝ := fun k ↦ (z k ^ 2)⁻¹ with hW
  have hW0 : ∀ k, 0 < W k := fun k ↦ by have := h.pos k; positivity
  set P := ∑ k, W k
  have hP : 0 < P := h.sum_pos hN
  have h1 := h.tested ψ
  have h2 := h.moment_two
  -- Chebyshev's inequality
  have h3 : (∑ k, W k ^ 2) * ∑ k, W k * ψ k ≤ P * ∑ k, W k ^ 2 * ψ k := by
    have e : 2 * (P * ∑ k, W k ^ 2 * ψ k - (∑ k, W k ^ 2) * ∑ k, W k * ψ k) =
        ∑ k, ∑ j, W k * W j * ((W k - W j) * (ψ k - ψ j)) := by
      have e1 : ∀ k j, W k * W j * ((W k - W j) * (ψ k - ψ j)) =
          W k ^ 2 * ψ k * W j + W k * (W j ^ 2 * ψ j) - W k ^ 2 * (W j * ψ j) -
            W k * ψ k * W j ^ 2 := fun k j ↦ by ring
      simp only [e1, sum_sub_distrib, sum_add_distrib, ← sum_mul_sum]
      ring
    have h4 : 0 ≤ ∑ k, ∑ j, W k * W j * ((W k - W j) * (ψ k - ψ j)) := by
      refine sum_nonneg fun k _ ↦ sum_nonneg fun j _ ↦ mul_nonneg
        (mul_pos (hW0 k) (hW0 j)).le ?_
      have mono : ∀ i l, z i < z l → W l ≤ W i := fun i l hil ↦
        inv_anti₀ (by have := h.pos i; positivity) (pow_le_pow_left₀ (h.pos i).le hil.le 2)
      rcases lt_trichotomy (z k) (z j) with hkj | hkj | hkj
      · exact mul_nonneg (sub_nonneg.2 (mono k j hkj)) (sub_nonneg.2 (hψ k j hkj))
      · rw [h.inj hkj]; simp
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (mono j k hkj))
          (sub_nonpos.2 (hψ j k hkj))
    linarith
  -- the pairs
  have h5 : ∀ k j, W k * W j * |ψ k - ψ j| * ((d - 4) / 4) -
      W k * W j * (|ψ k - ψ j| * pairH d (z k) (z j)) + (if k = j then 2 * (W k ^ 2 * ψ k) else 0) =
      d / 2 * (W k * W j * ((ψ k * z j + ψ j * z k) / (z j + z k))) -
        (d / 2 - 2) / 2 * (W k * W j * (ψ k + ψ j)) -
          2 * ((W k * ψ k - W j * ψ j) * (z j ^ 2 - z k ^ 2)⁻¹) := by
    have aux : ∀ k j, z k < z j → W k * W j * |ψ k - ψ j| * ((d - 4) / 4) -
        W k * W j * (|ψ k - ψ j| * pairH d (z k) (z j)) =
        d / 2 * (W k * W j * ((ψ k * z j + ψ j * z k) / (z j + z k))) -
          (d / 2 - 2) / 2 * (W k * W j * (ψ k + ψ j)) -
            2 * ((W k * ψ k - W j * ψ j) * (z j ^ 2 - z k ^ 2)⁻¹) := by
      intro k j hkj
      have a := h.pos k; have b := h.pos j
      have c : 0 < z j ^ 2 - z k ^ 2 := sub_pos.2 (pow_lt_pow_left₀ hkj a.le two_ne_zero)
      rw [pairH, min_eq_left hkj.le, abs_of_nonneg (sub_nonneg.2 (hψ k j hkj)),
        abs_sub_comm (z k ^ 2), abs_of_pos c]
      simp only [hW]
      have c' := c.ne'
      field_simp
      ring
    intro k j
    rcases lt_trichotomy (z k) (z j) with hkj | hkj | hkj
    · rw [ite_eq_right (fun e ↦ by rw [e] at hkj; exact lt_irrefl _ hkj), add_zero]
      exact aux k j hkj
    · have e := h.inj hkj
      subst e
      have a := h.pos k
      simp only [sub_self, abs_zero, mul_zero, zero_mul, ite_true, inv_zero]
      field_simp
      ring
    · rw [ite_eq_right (fun e ↦ by rw [e] at hkj; exact lt_irrefl _ hkj), add_zero]
      have h6 := aux j k hkj
      have e1 : pairH d (z k) (z j) = pairH d (z j) (z k) := by
        rw [pairH, pairH, min_comm, add_comm (z k), abs_sub_comm]
      have e2 : (z j ^ 2 - z k ^ 2)⁻¹ = -(z k ^ 2 - z j ^ 2)⁻¹ := by rw [← inv_neg, neg_sub]
      rw [e1, e2, abs_sub_comm (ψ k), add_comm (z j) (z k)]
      linear_combination h6
  have h6 : ∑ k, ∑ j, (W k * W j * |ψ k - ψ j| * ((d - 4) / 4) -
      W k * W j * (|ψ k - ψ j| * pairH d (z k) (z j)) +
        (if k = j then 2 * (W k ^ 2 * ψ k) else 0)) = _ :=
    sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ h5 k j
  have h7 : ∑ k, ∑ j, W k * W j * (ψ k + ψ j) = 2 * (P * ∑ k, W k * ψ k) := by
    have : ∀ k j, W k * W j * (ψ k + ψ j) = W k * ψ k * W j + W k * (W j * ψ j) :=
      fun k j ↦ by ring
    simp only [this, sum_add_distrib, ← sum_mul_sum]; ring
  have h8 : ∑ k, ∑ j, (W k * W j * |ψ k - ψ j| * ((d - 4) / 4) -
      W k * W j * (|ψ k - ψ j| * pairH d (z k) (z j)) +
        (if k = j then 2 * (W k ^ 2 * ψ k) else 0)) =
      (d - 4) / 4 * ∑ k, ∑ j, W k * W j * |ψ k - ψ j| -
        ∑ k, ∑ j, W k * W j * (|ψ k - ψ j| * pairH d (z k) (z j)) +
          2 * ∑ k, W k ^ 2 * ψ k := by
    simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true, mul_sum]
    congr 2
    exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring
  have h9 : ∑ k, ∑ j, (d / 2 * (W k * W j * ((ψ k * z j + ψ j * z k) / (z j + z k))) -
        (d / 2 - 2) / 2 * (W k * W j * (ψ k + ψ j)) -
          2 * ((W k * ψ k - W j * ψ j) * (z j ^ 2 - z k ^ 2)⁻¹)) =
      d / 2 * ∑ k, ∑ j, W k * W j * ((ψ k * z j + ψ j * z k) / (z j + z k)) -
        (d / 2 - 2) / 2 * ∑ k, ∑ j, W k * W j * (ψ k + ψ j) -
          2 * ∑ k, ∑ j, (W k * ψ k - W j * ψ j) * (z j ^ 2 - z k ^ 2)⁻¹ := by
    simp only [sum_sub_distrib, mul_sum]
  rw [h8, h9, h7] at h6
  refine le_of_sub_nonpos (le_of_mul_le_mul_left (a := P) ?_ hP)
  rw [mul_zero]
  have h10 : P * ((d - 4) / 4 * ∑ k, ∑ j, W k * W j * |ψ k - ψ j| -
      ∑ k, ∑ j, W k * W j * (|ψ k - ψ j| * pairH d (z k) (z j))) =
      2 * ((∑ k, W k ^ 2) * ∑ k, W k * ψ k - P * ∑ k, W k ^ 2 * ψ k) := by
    linear_combination P * h6 - P * h1 + (∑ k, W k * ψ k) * h2
  rw [h10]
  linarith

/-! ### Little weight near zero -/

/-- The part of `∑ 1/z²` with `z² < s`. -/
noncomputable def _root_.LGT.OneLink.lowWeight (z : Fin N → ℝ) (s : ℝ) : ℝ :=
  ∑ k, if z k ^ 2 < s then (z k ^ 2)⁻¹ else 0

omit h in
theorem lowWeight_nonneg (z : Fin N → ℝ) (s : ℝ) : 0 ≤ lowWeight z s :=
  sum_nonneg fun k _ ↦ by split_ifs <;> positivity

omit h in
theorem lowWeight_mono (z : Fin N → ℝ) {s t : ℝ} (hst : s ≤ t) :
    lowWeight z s ≤ lowWeight z t := by
  refine sum_le_sum fun k _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le hst) h2
  · positivity
  · exact le_rfl

/-- A quarter of `N` is in the bulk `z² ≥ S`, for `S` small. -/
theorem bulk_ge (hN : 0 < N) (hd : 4 < d) {S : ℝ} (hS : 0 < S)
    (hS1 : √S * (d / (d - 4)) ≤ 1 / 2) :
    (N : ℝ) / 4 ≤ ∑ k, if S ≤ z k ^ 2 then (z k ^ 2)⁻¹ else 0 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ∑ k, (z k)⁻¹ ≤ √S * ∑ k, (z k ^ 2)⁻¹ + ∑ k, if S ≤ z k ^ 2 then (z k)⁻¹ else 0 := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    have a := h.pos k
    split_ifs with hk
    · have : 0 ≤ √S * (z k ^ 2)⁻¹ := by positivity
      linarith
    · rw [add_zero]
      have h2 : z k ≤ √S := Real.le_sqrt_of_sq_le (not_le.1 hk).le
      have h3 : (z k)⁻¹ = z k * (z k ^ 2)⁻¹ := by field_simp
      rw [h3]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h2 := mul_le_mul_of_nonneg_left (h.sum_le hN hd) (Real.sqrt_nonneg S)
  have h3 : √S * (N * (d / (d - 4))) ≤ N / 2 := by nlinarith
  rw [h.sum] at h1
  have h4 : (N : ℝ) / 2 ≤ ∑ k, if S ≤ z k ^ 2 then (z k)⁻¹ else 0 := by linarith
  have h5 : (∑ k, if S ≤ z k ^ 2 then (z k)⁻¹ else 0) ^ 2 ≤
      N * ∑ k, if S ≤ z k ^ 2 then (z k ^ 2)⁻¹ else 0 := by
    have := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin N ↦ (1 : ℝ))
      fun k ↦ if S ≤ z k ^ 2 then (z k)⁻¹ else 0
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at this
    refine this.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  have h6 : ((N : ℝ) / 2) ^ 2 ≤ N * ∑ k, if S ≤ z k ^ 2 then (z k ^ 2)⁻¹ else 0 :=
    (pow_le_pow_left₀ (by positivity) h4 2).trans h5
  refine le_of_mul_le_mul_left ?_ hN0
  linarith

/-- A lower bound of the double sum by the pairs of a low and a bulk eigenvalue. -/
theorem pairs_ge (hN : 0 < N) (hd : 4 < d) {S s c : ℝ} (hS : 0 < S)
    (hS1 : √S * (d / (d - 4)) ≤ 1 / 2) (hc : 0 ≤ c)
    (hψ : ∀ k j, z k ^ 2 < s → S ≤ z j ^ 2 → c ≤ |ψ k - ψ j|) :
    lowWeight z s * (N / 4) * c ≤
      ∑ k, ∑ j, (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹ * |ψ k - ψ j| := by
  have h1 := mul_le_mul_of_nonneg_left (h.bulk_ge hN hd hS hS1) (lowWeight_nonneg z s)
  refine (mul_le_mul_of_nonneg_right h1 hc).trans ?_
  rw [lowWeight, sum_mul_sum, sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ ↦ ?_
  split_ifs with h2 h3
  · exact mul_le_mul_of_nonneg_left (hψ k j h2 h3) (by positivity)
  all_goals simp only [mul_zero, zero_mul]; positivity

/-- **Tightness**: the weight below `s` is small, uniformly in `N`. -/
theorem lowWeight_log (hN : 0 < N) (hd : 4 < d) {S s : ℝ} (hs : 0 < s) (hsS : s < S)
    (hS1 : √S * (d / (d - 4)) ≤ 1 / 2) :
    (d - 4) / 4 * (lowWeight z s * (N / 4) * Real.log (S / s)) ≤
      (d + 2) * (N * (d / (d - 4))) ^ 2 := by
  have hS := hs.trans hsS
  have mono : ∀ k j, z k < z j → -Real.log (z j ^ 2) ≤ -Real.log (z k ^ 2) := fun k j hkj ↦
    neg_le_neg (Real.log_le_log (by have := h.pos k; positivity)
      (pow_le_pow_left₀ (h.pos k).le hkj.le 2))
  have h1 := h.main_inequality hN (ψ := fun k ↦ -Real.log (z k ^ 2)) mono
  have h2 := h.pairs_ge hN hd (ψ := fun k ↦ -Real.log (z k ^ 2)) (s := s) hS hS1
    (Real.log_nonneg (by rw [le_div_iff₀ hs]; linarith) : 0 ≤ Real.log (S / s)) fun k j hk hj ↦ by
      have a := h.pos k
      refine le_trans ?_ (le_abs_self _)
      rw [neg_sub_neg, Real.log_div hS.ne' hs.ne']
      exact sub_le_sub (Real.log_le_log hS hj) (Real.log_le_log (by positivity) hk.le)
  refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (h1.trans ?_)
  -- the kernel times the logarithm is bounded
  have h3 : ∀ a b : ℝ, 0 < a → a < b →
      |-Real.log (a ^ 2) - -Real.log (b ^ 2)| * pairH d a b ≤ d + 2 := by
    intro a b ha hab
    have hb := ha.trans hab
    have hsq : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha.le two_ne_zero
    have e : |-Real.log (a ^ 2) - -Real.log (b ^ 2)| = Real.log (b ^ 2 / a ^ 2) := by
      rw [neg_sub_neg, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by positivity) hsq.le)),
        Real.log_div (by positivity) (by positivity)]
    have l1 : Real.log (b ^ 2 / a ^ 2) ≤ b ^ 2 / a ^ 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have l2 : Real.log (b ^ 2 / a ^ 2) ≤ 2 * (b / a) := by
      rw [← div_pow, Real.log_pow]
      have := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
      push_cast; linarith
    rw [e, pairH, min_eq_left hab.le, abs_sub_comm, abs_of_pos (sub_pos.2 hsq), mul_add]
    have m1 : Real.log (b ^ 2 / a ^ 2) * (d / 2 * (a / (a + b))) ≤ d := by
      refine (mul_le_mul_of_nonneg_right l2 (by positivity)).trans ?_
      have : 2 * (b / a) * (d / 2 * (a / (a + b))) = d * (b / (a + b)) := by field_simp
      rw [this]
      exact mul_le_of_le_one_right (by linarith) ((div_le_one (by positivity)).2 (by linarith))
    have m2 : Real.log (b ^ 2 / a ^ 2) * (2 * (a ^ 2 / (b ^ 2 - a ^ 2))) ≤ 2 := by
      have hp := sub_pos.2 hsq
      refine (mul_le_mul_of_nonneg_right l1 (by positivity)).trans (le_of_eq ?_)
      have := hp.ne'
      field_simp
    linarith
  have h4 : ∀ k j, |-Real.log (z k ^ 2) - -Real.log (z j ^ 2)| * pairH d (z k) (z j) ≤ d + 2 := by
    intro k j
    rcases lt_trichotomy (z k) (z j) with hkj | hkj | hkj
    · exact h3 _ _ (h.pos k) hkj
    · rw [hkj]; simp; linarith
    · have := h3 _ _ (h.pos j) hkj
      rwa [abs_sub_comm, show pairH d (z k) (z j) = pairH d (z j) (z k) by
        rw [pairH, pairH, min_comm, add_comm (z k), abs_sub_comm]]
  have h5 : ∑ k, ∑ j, (z k ^ 2)⁻¹ * (z j ^ 2)⁻¹ *
      (|-Real.log (z k ^ 2) - -Real.log (z j ^ 2)| * pairH d (z k) (z j)) ≤
        (d + 2) * (∑ k, (z k ^ 2)⁻¹) ^ 2 := by
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_le_sum fun k _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ ↦ ?_
    rw [mul_comm (d + 2)]
    exact mul_le_mul_of_nonneg_left (h4 k j) (by positivity)
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  exact pow_le_pow_left₀ (h.sum_pos hN).le (h.sum_le hN hd) 2

/-! ### The iteration -/

/-- One step: the weight below `s - h'` against that below `s`. -/
theorem lowWeight_step (hN : 0 < N) (hd : 4 < d) {S₀ S s w : ℝ} (hS₀ : 0 < S₀)
    (hS1 : √S₀ * (d / (d - 4)) ≤ 1 / 2) (hw : 0 < w) (hs : 0 < s) (hsS₀ : s ≤ S₀)
    (hS : 0 < S) :
    (d - 4) / 4 * (lowWeight z (s - w) * (N / 4)) ≤
      2 * (lowWeight z s * (d / 2 * (lowWeight z S + √(s / S) * ∑ j, (z j ^ 2)⁻¹) +
        2 * s * ∑ j, (z j ^ 2)⁻¹ * (max w (z j ^ 2 - s))⁻¹)) := by
  set W : Fin N → ℝ := fun k ↦ (z k ^ 2)⁻¹ with hW
  have hW0 : ∀ k, 0 < W k := fun k ↦ by have := h.pos k; positivity
  let ψ : Fin N → ℝ := fun k ↦ cut s w (z k ^ 2)
  have mono : ∀ k j, z k < z j → ψ j ≤ ψ k := by
    intro k j hkj
    refine max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right ?_ hw.le))
    have := pow_le_pow_left₀ (h.pos k).le hkj.le 2
    linarith
  have h1 := h.main_inequality hN mono
  have h2 := h.pairs_ge hN hd (ψ := ψ) (s := s - w) (c := 1) hS₀ hS1 zero_le_one fun k j hk hj ↦ by
    simp only [ψ]
    rw [cut_eq_one hw hk.le, cut_eq_zero hw (hsS₀.trans hj)]; norm_num
  rw [mul_one] at h2
  refine (mul_le_mul_of_nonneg_left h2 (by linarith)).trans (h1.trans ?_)
  -- the bound of a pair
  let e : Fin N → ℝ := fun k ↦ if z k ^ 2 < s then 1 else 0
  let R : Fin N → ℝ := fun j ↦ d / 2 * ((if z j ^ 2 < S then 1 else 0) + √(s / S)) +
    2 * s * (max w (z j ^ 2 - s))⁻¹
  have he0 : ∀ k, 0 ≤ e k := fun k ↦ by simp only [e]; split_ifs <;> norm_num
  have hR0 : ∀ j, 0 ≤ R j := fun j ↦ by
    have : 0 ≤ (max w (z j ^ 2 - s))⁻¹ := inv_nonneg.2 (hw.le.trans (le_max_left _ _))
    simp only [R]
    split_ifs <;> positivity
  have h3 : ∀ k j, z k < z j → |ψ k - ψ j| * pairH d (z k) (z j) ≤ e k * R j := by
    intro k j hkj
    have a := h.pos k; have b := h.pos j
    have hsq : z k ^ 2 < z j ^ 2 := pow_lt_pow_left₀ hkj a.le two_ne_zero
    have hq := quot_le (s := s) hw hsq
    rw [abs_of_nonneg (sub_nonneg.2 (mono k j hkj)), pairH, min_eq_left hkj.le,
      abs_sub_comm (z k ^ 2), abs_of_pos (sub_pos.2 hsq)]
    simp only [ψ, e, R]
    by_cases hk : z k ^ 2 < s
    · rw [ite_eq_left hk] at hq ⊢
      rw [one_mul] at hq ⊢
      rw [mul_add]
      have hm0 : 0 ≤ (max w (z j ^ 2 - s))⁻¹ := inv_nonneg.2 (hw.le.trans (le_max_left _ _))
      have hψ1 : cut s w (z k ^ 2) - cut s w (z j ^ 2) ≤ 1 := by
        linarith [cut_le_one s w (z k ^ 2), cut_nonneg s w (z j ^ 2)]
      have hψ0 : 0 ≤ cut s w (z k ^ 2) - cut s w (z j ^ 2) := sub_nonneg.2 (mono k j hkj)
      refine add_le_add ?_ ?_
      · have q1 : z k / (z k + z j) ≤ (if z j ^ 2 < S then 1 else 0) + √(s / S) := by
          split_ifs with hj
          · have : z k / (z k + z j) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
            linarith [Real.sqrt_nonneg (s / S)]
          · rw [zero_add]
            refine Real.le_sqrt_of_sq_le ?_
            rw [div_pow]
            refine div_le_div₀ hs.le hk.le hS ((not_lt.1 hj).trans ?_)
            exact pow_le_pow_left₀ b.le (by linarith) 2
        have q2 : d / 2 * (z k / (z k + z j)) ≤
            d / 2 * ((if z j ^ 2 < S then 1 else 0) + √(s / S)) :=
          mul_le_mul_of_nonneg_left q1 (by linarith)
        refine le_trans ?_ q2
        exact mul_le_of_le_one_left (by positivity) hψ1
      · have e1 : (cut s w (z k ^ 2) - cut s w (z j ^ 2)) *
            (2 * (z k ^ 2 / (z j ^ 2 - z k ^ 2))) = 2 * z k ^ 2 *
              ((cut s w (z k ^ 2) - cut s w (z j ^ 2)) / (z j ^ 2 - z k ^ 2)) := by ring
        rw [e1]
        refine mul_le_mul (by linarith) hq (div_nonneg hψ0 (sub_pos.2 hsq).le) (by positivity)
    · have hk' := not_lt.1 hk
      rw [cut_eq_zero hw hk', cut_eq_zero hw (hk'.trans hsq.le)]
      simp [hk]
  have h4 : ∀ k j, W k * W j * (|ψ k - ψ j| * pairH d (z k) (z j)) ≤
      W k * e k * (W j * R j) + W j * e j * (W k * R k) := by
    intro k j
    have p1 : 0 ≤ W k * e k * (W j * R j) :=
      mul_nonneg (mul_nonneg (hW0 k).le (he0 k)) (mul_nonneg (hW0 j).le (hR0 j))
    have p2 : 0 ≤ W j * e j * (W k * R k) :=
      mul_nonneg (mul_nonneg (hW0 j).le (he0 j)) (mul_nonneg (hW0 k).le (hR0 k))
    have p3 := (mul_pos (hW0 k) (hW0 j)).le
    rcases lt_trichotomy (z k) (z j) with hkj | hkj | hkj
    · have := mul_le_mul_of_nonneg_left (h3 k j hkj) p3
      linarith
    · rw [h.inj hkj] at p1 p2 ⊢
      simp only [sub_self, abs_zero, zero_mul, mul_zero]
      linarith
    · have h5 := h3 j k hkj
      rw [abs_sub_comm, show pairH d (z j) (z k) = pairH d (z k) (z j) by
        rw [pairH, pairH, min_comm, add_comm (z j), abs_sub_comm]] at h5
      have := mul_le_mul_of_nonneg_left h5 p3
      linarith
  refine (sum_le_sum fun k _ ↦ sum_le_sum fun j _ ↦ h4 k j).trans (le_of_eq ?_)
  have h5 : ∑ k, ∑ j, (W k * e k * (W j * R j) + W j * e j * (W k * R k)) =
      2 * ((∑ k, W k * e k) * ∑ j, W j * R j) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun k j ↦ W j * e j * (W k * R k)), ← sum_mul_sum]; ring
  have h6 : ∑ k, W k * e k = lowWeight z s :=
    sum_congr rfl fun k _ ↦ by simp only [e, hW]; split_ifs <;> simp
  have h7 : ∑ j, W j * R j = d / 2 * (lowWeight z S + √(s / S) * ∑ j, (z j ^ 2)⁻¹) +
      2 * s * ∑ j, (z j ^ 2)⁻¹ * (max w (z j ^ 2 - s))⁻¹ := by
    rw [lowWeight, mul_add, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun j _ ↦ ?_
    simp only [R, hW]
    split_ifs <;> ring
  rw [h5, h6, h7]

/-- **The iteration** with constants: if the weight below `S` is at most `η N`, `η` small, there is
no eigenvalue below `η² S / 2`. -/
theorem sq_ge (hN : 0 < N) (hd : 4 < d) {S₀ S η : ℝ} (hS₀ : 0 < S₀)
    (hS1 : √S₀ * (d / (d - 4)) ≤ 1 / 2) (hS : 0 < S) (hSS : S ≤ S₀) (hη : 0 < η) (hη2 : η ≤ 1 / 2)
    (hηd : η * (d / 2 + d / 2 * (d / (d - 4)) + 4 * (d / (d - 4)) + 40) ≤ (d - 4) / 128)
    (hlow : lowWeight z S ≤ η * N) (k : Fin N) : η ^ 2 * S / 2 ≤ z k ^ 2 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hd4 : 0 < d - 4 := by linarith
  set M := d / (d - 4) with hM
  have hM0 : 0 < M := div_pos (by linarith) hd4
  set a := η ^ 2 * S / 2 with ha
  have ha0 : 0 < a := by positivity
  have hη1 : η ^ 2 ≤ 1 / 4 := by nlinarith
  have haS : 2 * a ≤ S / 4 := by nlinarith
  have hsm : ∀ m : ℕ, a / 2 ^ m ≤ a := fun m ↦ div_le_self ha0.le (one_le_pow₀ one_le_two)
  have hP := h.sum_le hN hd
  have hP0 := (h.sum_pos hN).le
  have hW0 : ∀ j, 0 < (z j ^ 2)⁻¹ := fun j ↦ by have := h.pos j; positivity
  have key : ∀ m : ℕ, lowWeight z (a + a / 2 ^ m) ≤ η * N * (1 / 4) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      cases m with
      | zero =>
        rw [pow_zero, pow_zero, mul_one, div_one]
        exact (lowWeight_mono z (by linarith)).trans hlow
      | succ m =>
        have hsm0 : 0 < a / 2 ^ m := by positivity
        have hs2 : a + a / 2 ^ m ≤ 2 * a := by linarith [hsm m]
        have h1 := h.lowWeight_step hN hd (s := a + a / 2 ^ m) (w := a / 2 ^ (m + 1)) hS₀ hS1
          (by positivity) (by positivity) (by linarith) hS
        rw [show a + a / 2 ^ m - a / 2 ^ (m + 1) = a + a / 2 ^ (m + 1) by
          rw [pow_succ]; field_simp; ring] at h1
        -- the kernel
        have hK : ∑ j, (z j ^ 2)⁻¹ * (max (a / 2 ^ (m + 1)) (z j ^ 2 - (a + a / 2 ^ m)))⁻¹ ≤
            2 / S * (N * M) + 10 / a * (η * N) := by
          have k1 : ∀ j, (z j ^ 2)⁻¹ * (max (a / 2 ^ (m + 1)) (z j ^ 2 - (a + a / 2 ^ m)))⁻¹ ≤
              2 / S * (z j ^ 2)⁻¹ + (2 / a * (if z j ^ 2 < S then (z j ^ 2)⁻¹ else 0) +
                ∑ i ∈ range (m + 1), 2 ^ (i + 2) / a *
                  if z j ^ 2 < a + a / 2 ^ i then (z j ^ 2)⁻¹ else 0) := by
            intro j
            have hsum0 : 0 ≤ ∑ i ∈ range (m + 1), 2 ^ (i + 2) / a *
                if z j ^ 2 < a + a / 2 ^ i then (z j ^ 2)⁻¹ else 0 :=
              sum_nonneg fun i _ ↦ by have := hW0 j; split_ifs <;> positivity
            have hp := hW0 j
            by_cases hj : z j ^ 2 < S
            · have k2 := mul_le_mul_of_nonneg_left (kernel_le (L := a) (v := z j ^ 2) ha0 m) hp.le
              rw [ite_eq_left hj]
              have e : (z j ^ 2)⁻¹ * (2 / a + ∑ i ∈ range (m + 1), 2 ^ (i + 2) / a *
                  if z j ^ 2 < a + a / 2 ^ i then 1 else 0) = 2 / a * (z j ^ 2)⁻¹ +
                    ∑ i ∈ range (m + 1), 2 ^ (i + 2) / a *
                      if z j ^ 2 < a + a / 2 ^ i then (z j ^ 2)⁻¹ else 0 := by
                rw [mul_add, mul_sum]
                congr 1
                · ring
                · refine sum_congr rfl fun i _ ↦ ?_
                  split_ifs <;> ring
              rw [e] at k2
              have : 0 ≤ 2 / S * (z j ^ 2)⁻¹ := by positivity
              linarith
            · have hj' := not_lt.1 hj
              have k2 : (max (a / 2 ^ (m + 1)) (z j ^ 2 - (a + a / 2 ^ m)))⁻¹ ≤ 2 / S := by
                rw [← inv_div S 2]
                exact inv_anti₀ (by positivity) (le_trans (by linarith) (le_max_right _ _))
              have k3 := mul_le_mul_of_nonneg_left k2 hp.le
              rw [ite_eq_right hj]
              linarith
          refine (sum_le_sum fun j _ ↦ k1 j).trans ?_
          rw [sum_add_distrib, sum_add_distrib, sum_comm, ← mul_sum, ← mul_sum]
          have k4 : ∑ i ∈ range (m + 1), ∑ j, 2 ^ (i + 2) / a *
              (if z j ^ 2 < a + a / 2 ^ i then (z j ^ 2)⁻¹ else 0) ≤
                ∑ i ∈ range (m + 1), 4 / a * (η * N) * (1 / 2 : ℝ) ^ i := by
            refine sum_le_sum fun i hi ↦ ?_
            rw [← mul_sum]
            refine (mul_le_mul_of_nonneg_left (ih i (mem_range.1 hi))
              (by positivity)).trans (le_of_eq ?_)
            rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, pow_add, one_div_pow]
            field_simp; norm_num
          have k5 : ∑ i ∈ range (m + 1), (1 / 2 : ℝ) ^ i ≤ 2 := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            have : (0 : ℝ) < (1 / 2) ^ (m + 1) := by positivity
            rw [div_le_iff_of_neg (by norm_num)]; linarith
          rw [← mul_sum] at k4
          have k6 := mul_le_mul_of_nonneg_left k5 (by positivity : 0 ≤ 4 / a * (η * N))
          have k7 := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ 2 / S)
          have k8 := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2 / a)
          have k9 : 2 / a * (η * N) + 4 / a * (η * N) * 2 = 10 / a * (η * N) := by ring
          simp only [lowWeight] at k8
          linarith
        -- the square root
        have hsq : √((a + a / 2 ^ m) / S) ≤ η := by
          refine Real.sqrt_le_iff.2 ⟨hη.le, ?_⟩
          rw [div_le_iff₀ hS]
          linarith
        have hbr : d / 2 * (lowWeight z S + √((a + a / 2 ^ m) / S) * ∑ j, (z j ^ 2)⁻¹) +
            2 * (a + a / 2 ^ m) * ∑ j, (z j ^ 2)⁻¹ *
              (max (a / 2 ^ (m + 1)) (z j ^ 2 - (a + a / 2 ^ m)))⁻¹ ≤ N * ((d - 4) / 128) := by
          have b1 : √((a + a / 2 ^ m) / S) * ∑ j, (z j ^ 2)⁻¹ ≤ η * (N * M) :=
            mul_le_mul hsq hP hP0 hη.le
          have b2 : d / 2 * (lowWeight z S + √((a + a / 2 ^ m) / S) * ∑ j, (z j ^ 2)⁻¹) ≤
              d / 2 * (η * N + η * (N * M)) :=
            mul_le_mul_of_nonneg_left (add_le_add hlow b1) (by linarith)
          have hK0 : 0 ≤ ∑ j, (z j ^ 2)⁻¹ *
              (max (a / 2 ^ (m + 1)) (z j ^ 2 - (a + a / 2 ^ m)))⁻¹ :=
            sum_nonneg fun j _ ↦ mul_nonneg (hW0 j).le (inv_nonneg.2
              ((by positivity : 0 ≤ a / 2 ^ (m + 1)).trans (le_max_left _ _)))
          have b3 := mul_le_mul (by linarith : 2 * (a + a / 2 ^ m) ≤ 4 * a) hK hK0
            (by positivity)
          have b4 : 4 * a * (2 / S * (N * M) + 10 / a * (η * N)) =
              N * (4 * η ^ 2 * M + 40 * η) := by rw [ha]; field_simp; ring
          have b5 : η ^ 2 * M ≤ η * M := by nlinarith [mul_pos hη hM0]
          have b6 := mul_le_mul_of_nonneg_left hηd hN0.le
          have b7 := mul_le_mul_of_nonneg_left b5 hN0.le
          rw [b4] at b3
          linarith
        have h2 := ih m (Nat.lt_succ_self m)
        have h3 : lowWeight z (a + a / 2 ^ (m + 1)) ≤ lowWeight z (a + a / 2 ^ m) / 4 := by
          have h4 := mul_le_mul_of_nonneg_left hbr (lowWeight_nonneg z (a + a / 2 ^ m))
          have h5 : 0 < N * ((d - 4) / 16) := by positivity
          refine le_of_mul_le_mul_left ?_ h5
          linarith
        rw [pow_succ (1 / 4 : ℝ) m]
        linarith
  by_contra hk
  rw [not_le] at hk
  have hkp := hW0 k
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < (z k ^ 2)⁻¹ / (η * N) by positivity)
    (show (1 / 4 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity)] at hm
  have h1 := key m
  have h2 : (z k ^ 2)⁻¹ ≤ lowWeight z (a + a / 2 ^ m) := by
    have h3 := single_le_sum (f := fun j ↦ if z j ^ 2 < a + a / 2 ^ m then (z j ^ 2)⁻¹ else 0)
      (fun j _ ↦ by have := hW0 j; split_ifs <;> positivity) (mem_univ k)
    have h4 : z k ^ 2 < a + a / 2 ^ m := by
      have : 0 < a / 2 ^ m := by positivity
      linarith
    rw [ite_eq_left h4] at h3
    exact h3
  linarith

end IsCriticalPoint

/-- **A gap uniform in `N`**: for `d > 4` the critical eigenvalues stay away from zero. -/
theorem exists_sq_ge (hd : 4 < d) : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (_ : 0 < N) (z : Fin N → ℝ),
    IsCriticalPoint d z → ∀ k, c ≤ z k ^ 2 := by
  have hd4 : 0 < d - 4 := by linarith
  set M := d / (d - 4) with hM
  have hM0 : 0 < M := div_pos (by linarith) hd4
  -- the constants
  set S₀ : ℝ := (1 / (2 * M)) ^ 2
  have hS₀ : 0 < S₀ := by positivity
  have hS1 : √S₀ * M ≤ 1 / 2 := by
    rw [Real.sqrt_sq (by positivity)]
    exact le_of_eq (by field_simp)
  set D := d / 2 + d / 2 * M + 4 * M + 40 with hD
  have hD0 : 0 < D := by have : 0 < d := by linarith
                         positivity
  set η := min (1 / 2) ((d - 4) / 128 / D)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηd : η * D ≤ (d - 4) / 128 := by
    have := min_le_right (1 / 2 : ℝ) ((d - 4) / 128 / D)
    rwa [le_div_iff₀ hD0] at this
  set Λ := 16 * (d + 2) * M ^ 2 / ((d - 4) * η)
  have hΛ : 0 < Λ := by have : 0 < d + 2 := by linarith
                        positivity
  set S := S₀ * Real.exp (-Λ)
  have hS : 0 < S := by positivity
  have hSS : S < S₀ := mul_lt_of_lt_one_right hS₀ (Real.exp_lt_one_iff.2 (by linarith))
  refine ⟨η ^ 2 * S / 2, by positivity, fun N hN z h k ↦ ?_⟩
  refine h.sq_ge hN hd hS₀ hS1 hS hSS.le hη (min_le_left _ _) hηd ?_ k
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := h.lowWeight_log hN hd hS hSS hS1
  have h2 : Real.log (S₀ / S) = Λ := by
    rw [show S₀ / S = Real.exp Λ by
      simp only [S]; rw [Real.exp_neg]; field_simp, Real.log_exp]
  rw [h2] at h1
  have h3 : (d - 4) / 4 * (lowWeight z S * (N / 4) * Λ) =
      (N * (d + 2) * M ^ 2 / η) * lowWeight z S := by
    simp only [Λ]; field_simp; ring
  have h4 : (d + 2) * (N * M) ^ 2 = (N * (d + 2) * M ^ 2 / η) * (η * N) := by field_simp
  rw [h3, h4] at h1
  have : 0 < d + 2 := by linarith
  exact le_of_mul_le_mul_left h1 (by positivity)

/-- **The critical parameter does not vanish for `d > 4`**: `min_i x_i + r ≥ c > 0` at every
minimizer at `β = 1/d`, with `c` independent of `N`. -/
theorem exists_critical_ge (hd : 4 < d) : ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ) (_ : 0 < N) (x : Fin N → ℝ),
    IsMinimizer (1 / d) d x → ∀ k, c ≤ x k + scR x := by
  obtain ⟨c, hc, h⟩ := exists_sq_ge hd
  refine ⟨c, hc, fun N hN x hm k ↦ ?_⟩
  have hd0 : 0 < d := by linarith
  have h1 := h N hN _ (hm.isCriticalPoint hN hd0) k
  obtain ⟨-, hpos, -⟩ := hm.shift_scR hN (by positivity) hd0 (by field_simp)
  rw [Real.sq_sqrt (hpos k).le] at h1
  exact h1

/-- **First-order transition at `N = ∞` for every `d > 4`**: if `scMin N d β / N²` converges for
every `β > 0`, for `N → ∞` or along a subsequence, the limit is not differentiable at `β = 1/d`. -/
theorem not_differentiableAt_limit_of_four_lt (hd : 4 < d) {l : Filter ℕ} [l.NeBot]
    (hl : l ≤ atTop) {f : ℝ → ℝ}
    (hf : ∀ β, 0 < β → Tendsto (fun N ↦ scMin N d β / (N : ℝ) ^ 2) l (𝓝 (f β))) :
    ¬ DifferentiableAt ℝ f (1 / d) := by
  obtain ⟨c, hc, h⟩ := exists_critical_ge hd
  exact not_differentiableAt_limit_of_le (by linarith) hc h hl hf

end LGT.OneLink
