/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Collision
import QICLean.Analysis.TraceNorm.PureStateTraceDistance

/-!
# Trace error forced by an indistinguishable pair

The reconstruction rule can be an arbitrary function. It may even
be nonlinear or depend on the promised input subspace.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Registers

variable {T B : Type} [Fintype T] [DecidableEq T] {x y : EuclideanSpace ℂ T}

/-- No common estimate is close to two orthogonal pure states. -/
theorem half_error (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (ho : ⟪x, y⟫_ℂ = 0) (ρ : Matrix T T ℂ) :
    1 / 2 ≤ traceDistance ρ (density x) ∨ 1 / 2 ≤ traceDistance ρ (density y) := by
  have ht : traceDistance (density x) (density y) = 1 := by
    rw [density, density, traceDistance_vecMulVec_eq hx hy, ho]
    norm_num
  have h := Matrix.traceNorm_add_le (density x - ρ) (ρ - density y)
  rw [sub_add_sub_cancel] at h
  rw [traceDistance_comm ρ (density x)]
  simp only [traceDistance_eq_traceNorm] at ht ⊢
  by_contra! he
  linarith

theorem worst_error {W : Submodule ℂ (EuclideanSpace ℂ T)} (observe : Matrix T T ℂ → B)
    (h : ∃ x ∈ W, ‖x‖ = 1 ∧ ∃ y ∈ W, ‖y‖ = 1 ∧ ⟪x, y⟫_ℂ = 0 ∧
      observe (density x) = observe (density y)) (recover : B → Matrix T T ℂ) :
    ∃ x ∈ W, ‖x‖ = 1 ∧ 1 / 2 ≤ traceDistance (recover (observe (density x))) (density x) := by
  obtain ⟨x, hx, nx, y, hy, ny, ho, he⟩ := h
  rcases half_error nx ny ho (recover (observe (density x))) with hh | hh
  · exact ⟨_, hx, nx, hh⟩
  rw [he] at hh
  exact ⟨_, hy, ny, hh⟩

end ManyBody.Registers

end
