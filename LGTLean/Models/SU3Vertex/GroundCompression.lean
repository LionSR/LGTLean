/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundTails
import LGTLean.Models.SU3Vertex.GroundOverlaps

/-!
# The zero eigenvector on `O(√d)` naive kets

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. Together with the length `n` and the excess `t` it describes a sector of the trivalent
`SU(3)` vertex (a space with fixed irreducible representations on the three legs) of dimension
`n + 1`. A basis consists of the naive kets `k_j = Q.state n t j`, `0 ≤ j ≤ n`: the links
`12, 20, 01` between the legs `0, 1, 2` carry `x_i + j` quanta, the links `21, 02, 10` carry
`y_i + n - j` quanta (`i = 0, 1, 2`), and the determinant creator `T_A†` occurs `t` times. So `j`
counts the closed circuits in one orientation and `n - j` those in the other. The signed kets are
`e_j = (-1)^j k_j`. The Boolean `s` selects the species with the excess: for `s = true` the map
`exchange s` interchanges the bosons `A` and `B`, and the sector has the excess in `T_B†`.

Let `d = n + 2` be the dimension of the sector with parameter `n + 1`, and `ψ = Σ_i z_i g_i`
(`Q.ground s (n + 1) t`) the zero eigenvector of the seventh Casimir operator, with `z_i > 0` and
the signed kets `g_i = ±k_i` after the exchange. Let `z_m` be a maximum of `z` and
`ψ_k = Σ_{|i - m| ≤ k} z_i g_i` (`Q.windowState s n t m k`).

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.compressed`: for `0 < ε < 1` and `k = ⌈√((d + 1) log(1/ε))⌉`
(`radius n ε`), the state `ψ_k` is a nonzero vector of the sector, it contains at most
`min(d, 2k + 1)` naive kets, and

    ‖ψ_k - ψ‖² ≤ ε ‖ψ‖²,   |⟨ψ_k, ψ⟩|² / (‖ψ_k‖² ‖ψ‖²) ≥ 1 - ε.

The bounds are uniform in the triples `x, y` and in `t`. The proof combines the Gaussian tail of
`z` (`ground_tail`) with the error estimate in the Fock norm (`ground_expansion`).
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody ManyBody.LogConcavity

/-- The truncation `ψ_k = Σ_{|i - m| ≤ k} z_i g_i` of the zero eigenvector. -/
def windowState (m k : ℕ) := ∑ i ∈ window (n + 1) m k, Q.groundTerm s n t i

/-- The truncation lies in the same sector. -/
theorem windowState_mem (m k : ℕ) :
    Q.windowState s n t m k ∈ sector (Q.weight (n + 1) t s) := by
  rw [windowState]
  refine sum_mem fun i _ ↦ ?_
  rw [groundTerm, signedKet, alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega)))

/-- If `z_m` is a maximum, then `‖ψ_k - ψ‖² ≤ exp(-k(k + 1)/(n + 3)) ‖ψ‖²`. -/
theorem window_error {m : ℕ} (hm : LogConcavity.Mode (n + 1) (Q.amplitude n t) m) (k : ℕ) :
    RelativeApproximation (Q.ground s (n + 1) t) (Q.windowState s n t m k) (tailBudget n k) :=
  (Q.ground_expansion s n t).truncate _ (Q.ground_tail _ _ hm _)

/-- The distance `⌈√((n + 3) log(1/ε))⌉` for the squared error `ε`. -/
def radius (n : ℕ) (ε : ℝ) := ⌈Real.sqrt ((n + 3 : ℝ) * (-Real.log ε))⌉₊

/-- For `k = radius n ε` the tail bound `exp(-k(k + 1)/(n + 3))` is at most `ε`. -/
theorem radius_spec {ε : ℝ} (he : 0 < ε) : tailBudget n (radius n ε) ≤ ε := by
  let k := radius n ε
  have hk : Real.sqrt (((n : ℝ) + 3) * (-Real.log ε)) ≤ k := Nat.le_ceil _
  have hh := (Real.sqrt_le_left (Nat.cast_nonneg k)).mp hk
  rw [tailBudget, ← Real.le_log_iff_exp_le he]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < n + 3)]
  change -(k : ℝ) * (k + 1) ≤ _
  linarith only [hh, Nat.cast_nonneg (α := ℝ) k]

/-- **Few kets at fixed fidelity.** Let `d = n + 2` be the dimension of the sector, `z_m` a maximum
of the coefficients, `0 < ε < 1` and `k = ⌈√((d + 1) log(1/ε))⌉`. The truncation `y` of the zero
eigenvector `x` to distance at most `k` from `m` has at most `min(d, 2k + 1)` naive kets, is a
nonzero vector of the sector, and satisfies `‖y - x‖² ≤ ε ‖x‖²` and
`|⟨y, x⟩|² ≥ (1 - ε) ‖x‖² ‖y‖²`. -/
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
