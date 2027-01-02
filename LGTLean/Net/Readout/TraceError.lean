/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Readout.Collision
import QICLean.Analysis.TraceNorm.PureStateTraceDistance

/-!
# The error in reconstructing indistinguishable orthogonal states

Let `density x = |x⟩⟨x|` for a vector `x` of `ℂᵀ`. The trace distance of the states of two
orthogonal unit vectors is one. By the triangle inequality every matrix `ρ` has trace distance at
least `1 / 2` from one of them.

Let `observe` be any function on matrices, such as a partial trace, that takes the same value on
the states of two orthogonal unit vectors of a subspace `W`. Then for every function `recover`
from observed values to matrices, linear or not, there is a unit vector `x ∈ W` for which

    traceDistance (recover (observe (density x))) (density x) ≥ 1 / 2.

The function `recover` may depend on `W`.

## Main results

* `ManyBody.Registers.half_error`: the bound for two orthogonal states.
* `ManyBody.Registers.worst_error`: the bound for a reconstruction.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Registers

variable {T B : Type} [Fintype T] [DecidableEq T] {x y : EuclideanSpace ℂ T}

/-- Every matrix `ρ` has trace distance at least `1 / 2` from `|x⟩⟨x|` or from `|y⟩⟨y|`, if `x`
and `y` are orthogonal unit vectors. -/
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

/-- Let the function `observe` take the same value on the states of two orthogonal unit vectors of
`W`. Then for every function `recover` there is a unit vector `x ∈ W` whose state has trace
distance at least `1 / 2` from its reconstruction `recover (observe (density x))`. -/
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
