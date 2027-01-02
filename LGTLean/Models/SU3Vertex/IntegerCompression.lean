/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LocalGroundCost
import LGTLean.Net.Krylov.IntegerVector
import LGTLean.Net.Krylov.BlockSize

/-!
# Ground states with small integer coefficients

The same window as in `local_ground` can be filled using only
logarithmically long blocks and short integers between blocks.
All estimates are independent of the remaining quantum numbers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody ManyBody.FourTerm ManyBody.FourTerm.RatioData

/-- Rounded sum of signed naive kets with nonnegative integer multipliers. -/
def integerState (w k S : ℕ) :=
  let D := Q.ratioData n t
  ∑ i ∈ D.selected w, (D.integers k S i : ℂ) • Q.signedKet s (n + 1) t i

theorem integerState_mem (w k S : ℕ) :
    Q.integerState s n t w k S ∈ sector (Q.weight (n + 1) t s) := by
  unfold integerState
  refine sum_mem fun i _ ↦ ?_
  rw [signedKet, alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega)))

variable {ε : ℝ} {w k S : ℕ}

theorem tail_spec (he : 0 < ε) (hw : radius n ε ≤ w) : tailBudget n w ≤ ε := by
  have h₁ := (Real.sqrt_le_left (Nat.cast_nonneg w)).mp (Nat.ceil_le.mp hw)
  rw [tailBudget, ← Real.le_log_iff_exp_le he, div_le_iff₀ (by positivity : (0 : ℝ) < n + 3)]
  linarith only [h₁, Nat.cast_nonneg (α := ℝ) w]

theorem integerState_error (he : 0 < ε) (hw : radius n (ε / 2) ≤ w)
    (hk : padding (w + 1) (Real.sqrt ε) ≤ k) (hS : ceiling (w + 1) ε ≤ S) :
    ∃ a : ℂ, RelativeApproximation (Q.ground s (n + 1) t)
      (a • Q.integerState s n t w k S) ε := by
  let D := Q.ratioData n t
  let z := Q.amplitude n t
  have h := Q.amplitude_fits n t
  have hc := Q.curvature n t
  obtain ⟨a, ha⟩ := h.integers_weighted hc w he hk hS
  let u := fun i : Fin (n + 2) ↦ ((a * D.integers k S i / z i : ℝ) : ℂ)
  have he' : (a : ℂ) • Q.integerState s n t w k S =
      ∑ i ∈ D.selected w, u i • Q.groundTerm s n t i := by
    unfold integerState
    dsimp only
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hp : (z i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Q.amplitude_pos n t (i := i) (by omega)).ne'
    simp only [u, groundTerm, smul_smul, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_natCast]
    rw [show Q.amplitude n t i = z i by rfl, div_mul_cancel₀ _ hp]
  refine ⟨a, he'.symm ▸ ?_⟩
  refine ((Q.ground_expansion s n t).approximate_weighted (D.selected w) u
    (δ := ε / 2) (ε := ε / 2) ?_ ?_).mono (by linarith)
  · simp only [u, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact ha
  · have hs := h.selected_tail w hc
    rw [tailBudget_eq] at hs
    exact hs.trans (mul_le_mul_of_nonneg_right (tail_spec n (half_pos he) hw)
      (Finset.sum_nonneg fun i _ ↦ (h.pos i.val (by omega)).le))

/-- **Square-root work with short integers.** Simultaneous bounds on
support, output magnitudes, total local problem sizes and physical
infidelity. The largest output block solve has size at most `3*k+2`
by `extent_bound`. Larger integer parameters are allowed. -/
theorem integer_ground (he : 0 < ε) (he' : ε < 1) (hw : radius n (ε / 2) ≤ w)
    (hk : padding (w + 1) (Real.sqrt ε) ≤ k) (hS : ceiling (w + 1) ε ≤ S) :
    let D := Q.ratioData n t
    let x := Q.ground s (n + 1) t
    let y := Q.integerState s n t w k S
    (D.selected w).card ≤ min (n + 2) (2 * w + 3) ∧
      (∀ i ∈ D.selected w, D.integers k S i ≤ S) ∧
      (D.totalWork w k : ℝ) ≤ 10 * Real.sqrt (n + 1) + 6 * (w + 1 + k) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have h := Q.amplitude_fits n t
  have hc := Q.curvature n t
  obtain ⟨a, ha⟩ := Q.integerState_error s n t he hw hk hS
  exact ⟨selected_card _ _, fun i hi ↦ h.integers_bound hc ((ceiling_pos _ he).trans_le hS) hi k,
    totalWork_le (h.seek_le hc) w k, Q.integerState_mem _ _ _ _ _ _,
    RelativeApproximation.ray ha (Q.ground_ne_zero _ _ _) he'⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
