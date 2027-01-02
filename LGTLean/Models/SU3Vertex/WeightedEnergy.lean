/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BackwardBands
import LGTLean.Models.SU3Vertex.ProductBound

/-!
# Strict energy estimate and two complex boundary coordinates

Both blocks are rescaled by the same diagonal matrix. The energy is
only tested on vectors whose initial coordinate vanishes. In that
subspace both factors would have to expand a common norm by more
than the spectral bound permits.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

theorem local_energy (i : Fin n) (before : Bool) :
    let h := Q.stepScale n t
    let M := Q.weighted s n t
    let j := if before then i.castSucc else i.succ
    h ^ 2 + |M j j - h ^ 2| + (Q.leftAllowance s n t i + Q.rightAllowance s n t i) / 4 <
      -M i.castSucc i.succ := by
  have he := edge_energy s before (counts_nonneg (rise Q.x i.val))
    (counts_nonneg (rise Q.y (n - i.succ.val))) (Nat.cast_nonneg t)
  have hy : rise Q.y (n - i.val) = rise Q.y (n - i.succ.val) + 1 := by
    rw [show n - i.val = n - i.succ.val + 1 by simp; omega, rise_succ]
  have hx : rise Q.x i.succ.val = rise Q.x i.val + 1 := rise_succ _ _
  have hc : Q.stepScale n t =
      unitScale (counts (rise Q.x i.val) + 1) (counts (rise Q.y (n - i.succ.val))) (t : ℝ) / 2 := by
    rw [Q.stepScale_eq n t (show i.succ.val ≤ n by omega), hx, counts_add_one]
  dsimp only
  rw [Q.weighted_first s _ _ _ _ rfl, Q.weighted_diag, hc, leftAllowance, rightAllowance]
  dsimp only [leftCost, rightCost] at he
  rw [mul_comm (volume _) (edgeValue _ _ _ _), mul_comm (volume _) (edgeValue _ _ _ _)] at he
  cases before <;>
    simp only [Fin.val_castSucc, Bool.false_eq_true, ite_true, ite_false, rise_succ, hy, hx,
      firstEntry, ← edgeValue_counts, ← siteValue_counts, counts_add_one] <;>
    exact he

theorem energy : NegativeEnergy (shifted (Q.weighted s n t)) (Q.stepScale n t ^ 2) := by
  apply EdgeBudget.energy (l := Q.leftAllowance s n t) (u := Q.rightAllowance s n t)
  constructor
  · intro i j h
    rw [weighted, scaled_apply, (Q.fiveZ s n t).far i j h, zero_mul, zero_div]
  · exact Q.weighted_second s n t
  · exact fun _ ↦ firstEntry_nonneg _ _ _ _
  · exact fun _ ↦ firstEntry_nonneg _ _ _ _
  · exact fun i ↦ Q.local_energy s n t i true
  · exact fun i ↦ Q.local_energy s n t i false
  · exact Q.backward_bands s n t

/-- Two boundary values suffice at *every* real spectral parameter. -/
theorem two_boundary (pf : PerronFor (Fin (n + 1))) {r : ℝ} {v : Fin (n + 1) → ℂ}
    (he : (Q.product n t).map Complex.ofRealHom *ᵥ v = (r : ℂ) • v) (h₀ : v 0 = 0)
    (h₁ : ((Q.mat true n t).map Complex.ofRealHom *ᵥ v) 0 = 0) : v = 0 :=
  complex_boundary (Q.weights_pos n t) (Q.energy false n t) (Q.energy true n t)
    (sq_nonneg _) (fun _ ↦ Q.product_bound n t pf) h₀ h₁ he

end LGT.SU3Vertex.LoopChart.LoopChain

end
