/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Adiabatic.Evolution
import LGTLean.Net.Leakage.DrivenDiagonal
import LGTLean.Net.LocalCore
import LGTLean.Net.SchriefferWolff.DiagonalOperator

/-!
# Solutions with an unbounded diagonal part in the interaction picture

For a real function `ω` on the configurations, bounded or not, the generator of the group of phases
`e^{-itω}` is the multiplication by `ω` on its maximal domain (`ManyBody.generator_diagonalFlow`).

Let the energies have a common time-dependent factor, `H(t) = a(t) ω + B(t)`, with `a` bounded and
continuous and `B` bounded and continuous in norm. The solutions of the Schrödinger equation in the
components (`ManyBody.IsDrivenSolution`) are then solutions in the interaction picture with
`θ(t) = ∫₀ᵗ a` (`ManyBody.IsDrivenSolution.isInteractionSolution`), so that the adiabatic theorem
`ManyBody.IsGappedPath.norm_sub_projection_le` applies to them. For energies `∑_i f_i(t) ω_i` with
different factors the interaction picture is not that of one group, and the lemma says nothing.

The file mentions no gauge theory and belongs in QICLean. It is not taken from a source.
-/

open MeasureTheory Filter Topology Set
open scoped lp

noncomputable section

namespace ManyBody

variable {κ : Type*} {ω : κ → ℝ}

/-- **The generator of the phases `e^{-itω}`** is the multiplication by `ω`. -/
theorem generator_diagonalFlow (ω : κ → ℝ) : (diagonalFlow ω).generator = diagonalOperator ω :=
  UnitaryFlow.generator_eq_of_forall_mem (isSelfAdjoint_diagonalOperator ω) fun x y h ↦
    mem_generatorGraph_diagonalFlow_iff.2 fun k ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mem_graph_diagonalOperator.1 h k]

variable {a : ℝ → ℝ} {A β : ℝ} {B : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {x : ℓ²(κ, ℂ)}
  {ψ : ℝ → ℓ²(κ, ℂ)}

/-- The phases of `a(t) ω` are those of `ω` at the time `-∫₀ᵗ a`. -/
theorem drivenPhase_mul_eq_diagonalFlow (a : ℝ → ℝ) (ω : κ → ℝ) (t : ℝ) (y : ℓ²(κ, ℂ)) :
    drivenPhase (fun s k ↦ a s * ω k) t y = diagonalFlow ω (-∫ s in (0 : ℝ)..t, a s) y := by
  refine lp.ext (funext fun k ↦ ?_)
  rw [drivenPhase_apply, diagonalFlow_apply, intervalIntegral.integral_mul_const, neg_mul, neg_neg]

/-- **A solution in the components is a solution in the interaction picture** if the unbounded
energies have a common time-dependent factor. -/
theorem IsDrivenSolution.isInteractionSolution (h : IsDrivenSolution (fun s k ↦ a s * ω k) B x ψ)
    (ha : Continuous a) (haA : ∀ s, |a s| ≤ A) (hB : Continuous B) (hβ : ∀ s, ‖B s‖ ≤ β)
    (S : Set ℝ) :
    IsInteractionSolution (diagonalFlow ω) (fun t ↦ ∫ s in (0 : ℝ)..t, a s) B S ψ := by
  have hω : ∀ k, AEStronglyMeasurable (fun s ↦ a s * ω k) volume := fun k ↦
    (ha.mul continuous_const).aestronglyMeasurable
  have hW : ∀ s k, |a s * ω k| ≤ A * |ω k| := fun s k ↦ by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (haA s) (abs_nonneg _)
  have hBz : ∀ z : ℝ → ℓ²(κ, ℂ), Continuous z → Continuous fun s ↦ B s (z s) := fun z hz ↦
    hB.clm_apply hz
  have hc := continuous_drivenPhase_comp hω hW (hBz ψ h.continuous)
  intro t _
  have h1 := ((((hc.integral_hasStrictDerivAt 0 t).hasDerivAt).const_smul Complex.I).const_sub
    x).congr_of_eventuallyEq (.of_forall
      (h.phase_eq hω hW (fun z hz ↦ (hBz z hz).aestronglyMeasurable) hβ))
  simp only [drivenPhase_mul_eq_diagonalFlow] at h1
  exact (h1.congr_deriv (neg_smul _ _).symm).hasDerivWithinAt

end ManyBody

end
