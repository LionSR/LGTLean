/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ScaleEstimates
import LGTLean.Models.SU3Vertex.SecondLevel
import LGTLean.Net.InversePositive.ColumnEstimate
import LGTLean.Net.InversePositive.FiveColumn

/-!
# A dimension-independent upper bound in chain units

The two column norms have reciprocal losses. Thus the fourth power
of half the passive denominator bounds every real spectral value of
the integer product, uniformly over the entire sector.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

open Matrix ManyBody.InversePositive

theorem volume_pred (x : Fin 3 → ℕ) :
    (secondSize x : ℝ) = volume (counts x) * volume (counts x - 1) := by
  by_cases h : ∀ i, 0 < x i
  · have he : (counts (x - 1) : Fin 3 → ℝ) = counts x - 1 := by
      ext i
      change ((x i - 1 : ℕ) : ℝ) = (x i : ℝ) - 1
      rw [Nat.cast_sub (show 1 ≤ x i from h i), Nat.cast_one]
    rw [secondSize, he]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [secondSize, volume_zero x (Nat.eq_zero_of_le_zero hi), zero_mul, zero_mul]

theorem colMass_eq (s : Bool) (x y : Fin 3 → ℕ) (t : ℕ) :
    colMass s (counts x) (counts y) (t : ℝ) =
      center s x y t + (firstEntry s x y t + secondSize x) +
        (firstEntry s y x t + secondSize y) := by
  rw [colMass, edgeValue_counts, edgeValue_counts, siteValue_counts, firstEntry,
    firstEntry, volume_pred, volume_pred]
  ring

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

def factorWeight : ℝ := tilt s (counts (rise Q.x n)) (counts Q.y) (t : ℝ)

theorem factorWeight_pos : 0 < Q.factorWeight s n t := by
  unfold factorWeight
  apply tilt_pos s (counts_nonneg _) (counts_nonneg _)
  positivity

theorem factorWeight_eq {j : ℕ} (hj : j ≤ n) :
    Q.factorWeight s n t =
      tilt s (counts (rise Q.x j)) (counts (rise Q.y (n - j))) (t : ℝ) := by
  simp only [factorWeight, tilt, counts, rise, Nat.cast_add, Nat.cast_sub hj]
  split <;> ring

theorem abs_col (pf : PerronFor (Fin (n + 1))) (j : Fin (n + 1)) :
    ∑ i, |(Q.mat s n t i j : ℝ)| ≤
      colMass s (counts (rise Q.x j.val)) (counts (rise Q.y (n - j.val))) (t : ℝ) := by
  have h := (Q.connected s n t).diag_pos (Q.positiveRoots s n t) pf j
  rw [diagonal] at h
  rw [colMass_eq]
  exact abs_column_le j h.le (firstEntry_nonneg _ _ _ _) (secondSize_nonneg _)
    (firstEntry_nonneg _ _ _ _) (secondSize_nonneg _)

theorem columns (pf : PerronFor (Fin (n + 1))) :
    Columns (Q.mat s n t) (Q.factorWeight s n t) (Q.factorWeight (!s) n t)
      (Q.stepScale n t ^ 2) := by
  intro j
  apply (mul_le_mul_of_nonneg_left (Q.abs_col s n t pf j) (Q.factorWeight_pos s n t).le).trans
  have hj : j.val ≤ n := by omega
  rw [Q.factorWeight_eq s n t hj, Q.factorWeight_eq (!s) n t hj, Q.stepScale_eq n t hj]
  linarith only [colMass_bound s (counts_nonneg (rise Q.x j.val))
    (counts_nonneg (rise Q.y (n - j.val))) (Nat.cast_nonneg t)]

theorem product_bound (pf : PerronFor (Fin (n + 1))) {v : Fin (n + 1) → ℝ}
    {r : ℝ} (hv : v ≠ 0) (he : Q.product n t *ᵥ v = r • v) :
    |r| ≤ (Q.stepScale n t ^ 2) ^ 2 :=
  (Q.columns false n t pf).product_le (Q.columns true n t pf)
    (Q.factorWeight_pos _ _ _) (Q.factorWeight_pos _ _ _) (sq_nonneg _) hv he

end LoopChain

end LGT.SU3Vertex.LoopChart

end
