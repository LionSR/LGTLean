/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundCompression
import LGTLean.Net.Krylov.LocalVector

/-!
# Constructive compression of the physical zero mode

Only short systems enter the approximation, including the
search for a center. The scaling used to compare coefficients is
irrelevant to its final normalized overlap with the ground state.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody ManyBody.FourTerm ManyBody.LogConcavity

/-- Keep the selected local terms of a segment solution. This calculation
uses no entries of the full zero mode, even for normalization. -/
def cropped (w : ℕ) (δ : ℝ) :=
  let D := Q.ratioData n t
  ∑ i ∈ D.selected w, (D.compactVector w δ i : ℂ) • Q.signedKet s (n + 1) t i

theorem cropped_mem (w : ℕ) (δ : ℝ) :
    Q.cropped s n t w δ ∈ sector (Q.weight (n + 1) t s) := by
  unfold cropped
  refine sum_mem fun i _ ↦ ?_
  rw [signedKet, alt, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Q.exchange_mem _ _ _ (by omega)))

/-- Compare after matching the reference coefficient. -/
theorem cropped_error (w : ℕ) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ a : ℂ, RelativeApproximation (Q.ground s (n + 1) t) (a • Q.cropped s n t w δ)
      (tailBudget n w + (δ / 2) ^ 2) := by
  let D := Q.ratioData n t
  let z := Q.amplitude n t
  let y := D.compactVector w δ
  let u := fun i : Fin (n + 2) ↦ (scaleRatio z y D.seek i : ℂ)
  let a : ℂ := (z D.seek / y D.seek : ℝ)
  have h := Q.amplitude_fits n t
  have hc := Q.curvature n t
  have he : a • Q.cropped s n t w δ = ∑ i ∈ D.selected w, u i • Q.groundTerm s n t i := by
    unfold cropped
    dsimp only
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hp : (z i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (Q.amplitude_pos n t (i := i) (by omega)).ne'
    simp only [u, scaleRatio, groundTerm, smul_smul, a, Complex.ofReal_div, Complex.ofReal_mul]
    rw [show Q.amplitude n t i = z i by rfl, div_mul_cancel₀ _ hp]
  refine ⟨a, he.symm ▸ Q.ground_approximation s n t (D.selected w) u ?_ ?_⟩
  · intro i hi
    simp only [u, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h.selected_error w δ hc hd hd' hi
  · rw [← tailBudget_eq]
    exact h.selected_tail w hc

/-- **A sublinear local algorithm for a prescribed squared fidelity.**
For dimension d use at most ⌈log₂(d−1)⌉ small comparisons and
one padded system. The result is a nonzero state with normalized
squared overlap at least 1−ε. All labels and both species are allowed.
The one-ket case is exact by `ground_spec`. -/
theorem local_ground {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    let w := radius n (ε / 2)
    let x := Q.ground s (n + 1) t
    let y := Q.cropped s n t w (Real.sqrt ε)
    ((Q.ratioData n t).selected w).card ≤ min (n + 2) (2 * w + 3) ∧
      y ∈ sector (Q.weight (n + 1) t s) ∧ y ≠ 0 ∧
      1 - ε ≤ ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨a, ha⟩ := Q.cropped_error s n t (radius n (ε / 2)) (Real.sqrt_pos.mpr he)
    (Real.sqrt_le_one.mpr he'.le)
  have hh : tailBudget n (radius n (ε / 2)) + (Real.sqrt ε / 2) ^ 2 ≤ ε := by
    linarith only [he, Real.sq_sqrt he.le, radius_spec n (half_pos he)]
  exact ⟨RatioData.selected_card _ _, Q.cropped_mem _ _ _ _ _,
    RelativeApproximation.ray (ha.mono hh) (Q.ground_ne_zero _ _ _) he'⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
