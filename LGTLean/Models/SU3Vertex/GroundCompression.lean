/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundTails
import LGTLean.Models.SU3Vertex.GroundOverlaps

/-!
# Square-root size compression in the physical Hilbert space

For dimension d the squared relative error is at most
exp(−k(k+1)/(d+1)) with at most 2k+1 consecutive naive kets.
The same estimate controls infidelity after normalization.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody ManyBody.LogConcavity

/-- The state keeping only the terms in a window. -/
def windowState (m k : ℕ) := ∑ i ∈ window (n + 1) m k, Q.groundTerm s n t i

theorem windowState_mem (m k : ℕ) :
    Q.windowState s n t m k ∈ sector (Q.weight (n + 1) t s) := by
  rw [windowState]
  refine sum_mem fun i _ ↦ ?_
  rw [groundTerm, signedKet, alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega)))

theorem window_error {m : ℕ} (hm : LogConcavity.Mode (n + 1) (Q.amplitude n t) m) (k : ℕ) :
    RelativeApproximation (Q.ground s (n + 1) t) (Q.windowState s n t m k) (tailBudget n k) :=
  (Q.ground_expansion s n t).truncate _ (Q.ground_tail _ _ hm _)

/-- The radius at squared-error tolerance ε. -/
def radius (n : ℕ) (ε : ℝ) := ⌈Real.sqrt ((n + 3 : ℝ) * (-Real.log ε))⌉₊

theorem radius_spec {ε : ℝ} (he : 0 < ε) : tailBudget n (radius n ε) ≤ ε := by
  let k := radius n ε
  have hk : Real.sqrt (((n : ℝ) + 3) * (-Real.log ε)) ≤ k := Nat.le_ceil _
  have hh := (Real.sqrt_le_left (Nat.cast_nonneg k)).mp hk
  rw [tailBudget, ← Real.le_log_iff_exp_le he]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 3)]
  change -(k : ℝ) * (k + 1) ≤ _
  linarith only [hh, Nat.cast_nonneg (α := ℝ) k]

/-- **Sublinear support at fixed fidelity.** For each tolerance between zero and
one a window of radius at most `⌈√((d+1) log(1/ε))⌉` suffices, with d the
sector dimension. There is no restriction on the five remaining counts. -/
theorem compressed {m : ℕ} (hm : LogConcavity.Mode (n + 1) (Q.amplitude n t) m)
    {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let k := radius n ε
    let x := Q.ground s (n + 1) t
    let y := Q.windowState s n t m k
    (window (n + 1) m k).card ≤ min (n + 2) (2 * k + 1) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧ ‖y - x‖ ^ 2 ≤ ε * ‖x‖ ^ 2 ∧
        1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  have h := (Q.window_error s n t hm (radius n ε)).mono (radius_spec n he)
  have hx := Q.ground_ne_zero s (n + 1) t
  exact ⟨window_card _ _ _, Q.windowState_mem _ _ _ _ _, h.ne_zero hx he', h, h.fidelity hx he'⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
