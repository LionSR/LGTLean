/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ChainGram
import LGTLean.Models.SU3Vertex.GroundConcavity
import LGTLean.Net.RelativeApproximation

/-!
# A well-conditioned expansion of the ground state

The summands are generally nonorthogonal. Positivity of the
signed Gram matrix and constant overlaps give a contraction from
weighted coefficient errors to squared physical norm errors.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody

/-- The contribution of one signed ket to the integer zero mode. -/
def groundTerm (i : Fin (n + 2)) :=
  (Q.amplitude n t i : ℂ) • Q.signedKet s (n + 1) t i

theorem ground_expansion :
    PositiveExpansion (Q.ground s (n + 1) t) (Q.groundTerm s n t)
      (fun i ↦ Q.amplitude n t i) where
  sum_eq := by
    simp only [groundTerm, amplitude, Complex.ofReal_intCast]
    exact (Q.ground_sum _ _ _).symm
  pos _ := Q.amplitude_pos _ _ (by omega)
  gram i j := by
    obtain ⟨r, hr, he⟩ := Q.signedKet_pos s (n + 1) t
      (i := i) (j := j) (by omega) (by omega)
    refine ⟨Q.amplitude n t i * (Q.amplitude n t j * r),
      (mul_pos (Q.amplitude_pos _ _ (by omega))
        (mul_pos (Q.amplitude_pos _ _ (by omega)) hr)).le, ?_⟩
    rw [groundTerm, groundTerm, inner_smul_left, inner_smul_right, he, Complex.conj_ofReal]
    push_cast
    rfl
  row := by
    refine ⟨(⟪Q.signedKet s (n + 1) t 0, Q.ground s (n + 1) t⟫_ℂ).re, fun i ↦ ?_⟩
    rw [groundTerm, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul,
      Q.ground_inner s _ _ (by omega), mul_comm]

/-- Keep an arbitrary subset of kets, allowing complex relative errors
on those retained. The error bound holds in the physical Fock norm. -/
theorem ground_approximation (S : Finset (Fin (n + 2))) (u : Fin (n + 2) → ℂ)
    {δ ε : ℝ} (hr : ∀ i ∈ S, ‖u i - 1‖ ≤ δ)
    (ht : ∑ i ∈ Sᶜ, Q.amplitude n t i ≤ ε * ∑ i : Fin (n + 2), Q.amplitude n t i) :
    RelativeApproximation (Q.ground s (n + 1) t)
      (∑ i ∈ S, u i • Q.groundTerm s n t i) (ε + δ ^ 2) :=
  (Q.ground_expansion s n t).approximate S u hr ht

end LGT.SU3Vertex.LoopChart.LoopChain

end
