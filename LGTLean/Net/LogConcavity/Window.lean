/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.Tails
import LGTLean.Net.LogConcavity.RelativeRatios

/-!
# Relative errors on a central window

Normalize at any one reference site. Only the distance
to that site enters the cumulative distortion, even if the
chain and the reference index are much larger.

Move these finite-sequence estimates to QICLean once the
application to vertex truncation has settled.
-/

open Finset

noncomputable section

namespace ManyBody.LogConcavity

variable {N i m k : ℕ} {c e : ℝ} {x y : ℕ → ℝ}

/-- Ratio of two coefficients after matching the two scales at m. -/
def scaleRatio (x y : ℕ → ℝ) (m i : ℕ) := (x m / y m) * y i / x i

private theorem log_error {r e : ℝ} (hr : 0 < r) (h : |Real.log r| ≤ e) :
    |r - 1| ≤ Real.exp e - 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have ht := (Real.log_le_iff_le_exp hr).mp hu
  have hh := Real.log_le_sub_one_of_pos hr
  exact abs_le.mpr ⟨by linarith only [hh, hl, Real.add_one_le_exp e], by linarith only [ht]⟩

/-- Log-ratio error e on every edge yields multiplicative distortion
exp(ke) after normalization, for a window of radius k. -/
theorem window_scale {i : Fin (N + 1)} (hm : m ≤ N) (hi : i ∈ window N m k)
    (he : 0 ≤ e) (hx : ∀ j, j ≤ N → 0 < x j)
    (hy : ∀ j, j ≤ N → j ≤ m + k → m ≤ j + k → 0 < y j)
    (h : ∀ j, j < N → j ≤ m + k → m ≤ j + k → Edge e x y j) :
    |scaleRatio x y m i - 1| ≤ Real.exp (k * e) - 1 := by
  have ht := mem_window.mp hi
  have h₀ := hx m hm
  have h₁ := hx i (by omega)
  have h₂ := hy m hm (by omega) (by omega)
  have h₃ := hy i (by omega) ht.1 ht.2
  unfold scaleRatio
  apply log_error (by positivity)
  rw [Real.log_div (by positivity) h₁.ne', Real.log_mul (by positivity) h₃.ne',
    Real.log_div h₀.ne' h₂.ne',
    show Real.log (x m) - Real.log (y m) + Real.log (y i) - Real.log (x i) =
      (Real.log (y i) - Real.log (x i)) - (Real.log (y m) - Real.log (x m)) by ring]
  have aux {a b : ℕ} (hab : a ≤ b) (ha : m ≤ a + k) (hb : b ≤ N)
      (hl : b ≤ m + k) (hd : b - a ≤ k) :
      |(Real.log (y b) - Real.log (x b)) - (Real.log (y a) - Real.log (x a))| ≤ k * e := by
    refine (Edge.accumulate hab (fun j _ _ ↦ hx j (by omega))
      (fun j _ _ ↦ h j (by omega) (by omega) (by omega))).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd) he
  rcases le_total m i.val with hh | hh
  · exact aux hh (by omega) (by omega) (by omega) (by omega)
  · rw [abs_sub_comm]
    exact aux hh (by omega) (by omega) (by omega) (by omega)

theorem window_mono {j : ℕ} (hl : j ≤ m + 1) (hr : m ≤ j + 1) :
    window N m k ⊆ window N j (k + 1) := by
  intro i hi
  rw [mem_window] at hi ⊢
  omega

/-- A one-site error in the estimated center costs only two extra terms. -/
theorem Curvature.tail_near {j : ℕ} (hc : Curvature N c x) (hm : Mode N x m)
    (hl : j ≤ m + 1) (hr : m ≤ j + 1) (k : ℕ) :
    ∑ i ∈ (window N j (k + 1))ᶜ, x i.val ≤
      Real.exp (-c * k * (k + 1)) * ∑ i : Fin (N + 1), x i.val := by
  apply le_trans _ (hc.tail hm k)
  apply sum_le_sum_of_subset_of_nonneg (compl_le_compl (window_mono hl hr))
  exact fun i _ _ ↦ (hc.pos i.val (by omega)).le

end ManyBody.LogConcavity

end
