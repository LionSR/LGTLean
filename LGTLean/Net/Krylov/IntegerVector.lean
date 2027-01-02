/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.LocalBlocks
import LGTLean.Net.LogConcavity.RoundedWeight

/-!
# Fixed-precision output from blocks of logarithmic length

Only a small integer is passed from one block to the next.
Neither the maximum integer nor the margin depends on the
size of the entries of the original system.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n K S k : ℕ} {ε : ℝ} (D : RatioData n)

/-- Nonnegative integer coefficients. -/
def integers (k S : ℕ) := (D.rates k).digits (n + 1) D.seek S

/-- A sufficient output ceiling for K steps on either side. -/
def ceiling (K : ℕ) (ε : ℝ) := ⌈8 * (K + 1 : ℝ) * (2 * K + 1) / ε⌉₊

theorem ceiling_le (he : 0 < ε) :
    ceiling K ε ≤ S ↔ 8 * (K + 1 : ℝ) * (2 * K + 1) ≤ S * ε := by
  rw [ceiling, Nat.ceil_le, div_le_iff₀ he]

theorem ceiling_pos (K : ℕ) (he : 0 < ε) : 0 < ceiling K ε :=
  Nat.ceil_pos.mpr (by positivity)

theorem padding_le (hd : 0 < ε) :
    padding K (Real.sqrt ε) ≤ k ↔ (K : ℝ) ^ 2 ≤ (7 : ℝ) ^ (2 * k) * ε := by
  rw [padding, Nat.clog_le_iff_le_pow (by decide : 1 < 7), Nat.ceil_le,
    div_le_iff₀ (Real.sqrt_pos.mpr hd)]
  push_cast
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt hd.le,
    ← pow_mul, mul_comm k]

theorem integer_budget (he : 0 < ε) (hk : padding K (Real.sqrt ε) ≤ k)
    (hS : ceiling K ε ≤ S) : Rates.budget K S (precision k) ≤ ε / 2 := by
  have hp : 0 < S := (ceiling_pos K he).trans_le hS
  have hl := (padding_le he).mp hk
  have hu := (ceiling_le he).mp hS
  have ht : (2 * K * precision k) ^ 2 ≤ ε / 4 := by
    rw [precision, one_div, inv_pow, ← div_eq_mul_inv, div_pow, div_le_iff₀ (by positivity)]
    rw [← pow_mul, mul_comm (k + 1), Nat.mul_add, Nat.mul_one, pow_add]
    linarith only [hl, mul_nonneg he.le (pow_nonneg (by norm_num : (0 : ℝ) ≤ 7) (2 * k))]
  have hh : 2 * (K + 1 : ℝ) * (2 * K + 1) / S ≤ ε / 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  rw [Rates.budget]
  linarith only [ht, hh]

variable {D} {z : ℕ → ℝ} (h : D.Fits z)
  (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z)

include h hc

theorem Fits.integers_bound (hS : 0 < S) {w : ℕ} {i : Fin (n + 2)} (hi : i ∈ D.selected w)
    (k : ℕ) : D.integers k S i ≤ S :=
  ((h.rates hc k).digits_spec hS hi).1

theorem Fits.integers_weighted (w : ℕ) (he : 0 < ε)
    (hk : padding (w + 1) (Real.sqrt ε) ≤ k) (hS : ceiling (w + 1) ε ≤ S) :
    ∃ u : ℝ, ∑ i ∈ D.selected w, |u * D.integers k S i / z i - 1| ^ 2 * z i ≤
      ε / 2 * ∑ i : Fin (n + 2), z i.val := by
  refine ⟨_, ((h.rates hc k).weighted ((ceiling_pos _ he).trans_le hS)).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (integer_budget he hk hS)
    (sum_nonneg fun i _ ↦ (h.pos _ (by omega)).le)

end RatioData

end ManyBody.FourTerm

end
