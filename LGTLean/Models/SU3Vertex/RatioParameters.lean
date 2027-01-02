/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RatioCertificates

/-!
# Single-step volume bounds for adjacent ket amplitudes

Clearing all denominators leaves polynomial tests on an
arbitrary pair of triples, even if components vanish.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.Ratios

open ManyBody.PolynomialCertificate ManyBody.FourTerm

variable (x y : Fin 3 → ℕ) (t : ℕ)

theorem start_counts :
    start (counts x) (counts y) (t : ℝ) = edgeNear (y + 1) x t := by
  simp only [start, edgeNear, rates, ite_true, counts_add_one]

theorem finish_counts :
    finish (counts x) (counts y) (t : ℝ) = edgeNear y (x + 1) t := by
  simp only [finish, edgeNear, rates, ite_true, counts_add_one]

theorem small :
    16 * (volume (counts (x + 1)) * edgeNear x (y + 1) t) ≤
      edgeNear y (x + 1) t * (edgeNear (y + 1) x t : ℝ) := by
  have h := (data (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)).2.2
  rwa [start_counts, finish_counts, finish_counts, ← counts_add_one] at h

theorem volume_grows :
    (volume (counts (x + 1)) : ℝ) < volume (counts (x + 1 + 1)) := by
  have h (j) : 0 < (counts (x + 1) j : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  rw [counts_add_one (x + 1), volume, volume]
  simp only [Pi.add_apply, Pi.one_apply]
  have := h 0
  have := h 1
  have := h 2
  gcongr <;> linarith

theorem forward :
    Forward (volume (counts x)) (volume (counts (x + 1))) (volume (counts (x + 1 + 1)))
      (volume (counts (y + 1))) (volume (counts y)) (edgeNear (y + 1) x t)
      (edgeNear y (x + 1) t) (edgeNear x (y + 1) t) (edgeNear (x + 1) y t) := by
  have h := data (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  have hh := slopes (counts_nonneg x) (counts_nonneg y) (Nat.cast_nonneg t)
  simp only [start_counts, finish_counts, ← counts_add_one] at h hh
  exact ⟨⟨volume_nonneg _, volume_pos _ fun _ ↦ Nat.succ_pos _, edgeNear_pos _ _ _,
    h.1, edgeNear_pos _ _ _, h.2.1⟩, volume_grows _, hh.1, hh.2⟩

end LGT.SU3Vertex.LoopChart.Ratios

end
