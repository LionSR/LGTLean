/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.CubicOverlapEstimate
import LGTLean.Net.ProjectionError

/-!
# Reoptimizing sparse complex coefficients

A fixed proportion of the omitted weight is lost from
the squared fidelity even under arbitrary complex changes
of the coefficients on the retained set.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

open ManyBody ManyBody.InversePositive ManyBody.ThreeTerm

variable (n t : ℕ) (S : Finset (Fin (n + 2))) {y : Fock}

/-- A subspace of the original (unsigned) naive ket basis. -/
def subspace := Submodule.span ℂ
  ((fun i : Fin (n + 2) ↦ equalLegs.state (n + 1) t i) '' (↑S : Set (Fin (n + 2))))

theorem reweight (hy : y ∈ subspace n t S) :
    ∃ u : Fin (n + 2) → ℂ, y = ∑ i ∈ S, u i • equalLegs.groundTerm false n t i := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).mp hy
  refine ⟨fun i ↦ c i / ((equalLegs.amplitude n t i : ℂ) * (-1 : ℂ) ^ i.val), ?_⟩
  rw [← hc]
  apply Finset.sum_congr rfl
  intro i _
  have hp : (equalLegs.amplitude n t i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (equalLegs.amplitude_pos n t (by omega)).ne'
  dsimp only
  rw [groundTerm, signedKet, exchange_false, alt, smul_smul, smul_smul,
    mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hp (by simp))]

theorem charged (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) :
    DiagonalShare (equalLegs.ground false (n + 1) t)
      (equalLegs.groundTerm false n t) (3 / 4) := by
  have ht' : 16 * (n + 1 : ℝ) ^ 3 ≤ (t : ℝ) ^ 2 := by exact_mod_cast ht
  have hp : 0 < t := Nat.pos_of_ne_zero (by
    intro he
    simp [he] at ht)
  rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num]
  exact share n t hp (by linarith only [ht'])

theorem infidelity_lower (ht : 16 * (n + 1) ^ 3 ≤ t ^ 2) (hy : y ∈ subspace n t S)
    (hn : y ≠ 0) {δ : ℝ}
    (hδ : δ * ∑ i : Fin (n + 2), equalLegs.amplitude n t i ≤
      ∑ i ∈ Sᶜ, equalLegs.amplitude n t i) :
    let x := equalLegs.ground false (n + 1) t
    δ / 2 ≤ 1 - ‖⟪y, x⟫_ℂ‖ ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
  rw [show δ / 2 = (2 * (3 / 4) - 1) * δ by ring]
  exact (equalLegs.ground_expansion false n t).infidelity (charged n t ht)
    (by norm_num) S hδ (equalLegs.ground_ne_zero _ _ _) hn (reweight n t S hy)

end LGT.SU3Vertex.LoopChart.LoopChain.EqualLegs

end
