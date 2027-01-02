/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.RatioParameters

/-!
# The ratio map on every vertex chain

The same estimates apply in both directions. Missing entries at
the ends correspond to the zero volume of a residual triple.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

def volAt (x : Fin 3 → ℕ) (j : ℕ) : ℝ := volume (counts (rise x j))

def ratioP (i : ℕ) : ℝ := edgeNear (rise Q.y (n - i)) (rise Q.x i) t

def ratioQ (i : ℕ) : ℝ := edgeNear (rise Q.x i) (rise Q.y (n - i)) t

theorem volAt_pos (x : Fin 3 → ℕ) {j : ℕ} (hj : 0 < j) :
    0 < volAt x j := volume_pos _ (rise_pos x hj)

theorem volAt_zero (x : Fin 3 → ℕ) (h : ∃ i, x i = 0) : volAt x 0 = 0 := by
  obtain ⟨i, hi⟩ := h
  rw [volAt, rise_zero, volume_zero _ hi]

theorem small_left {i : ℕ} (hi : i < n) :
    16 * (volAt Q.x (i + 1) * Q.ratioQ n t i) ≤ Q.ratioP n t (i + 1) * Q.ratioP n t i := by
  simp only [volAt, ratioP, ratioQ, show n - i = n - (i + 1) + 1 by omega, rise_succ]
  exact Ratios.small _ _ _

theorem small_right {i : ℕ} (hi : i < n) :
    16 * (volAt Q.y (n + 1 - (i + 1)) * Q.ratioP n t (i + 1)) ≤
      Q.ratioQ n t i * Q.ratioQ n t (i + 1) := by
  simp only [volAt, ratioP, ratioQ, Nat.add_sub_add_right, show n - i = n - (i + 1) + 1 by omega,
    rise_succ]
  exact Ratios.small _ _ _

/-- Parameters for all ratios of the chain with `n+2` kets. -/
def ratioData : RatioData n where
  x := volAt Q.x
  y := fun i ↦ volAt Q.y (n + 1 - i)
  p := Q.ratioP n t
  q := Q.ratioQ n t
  left := volAt_zero _ Q.hx
  right := by rw [Nat.sub_self, volAt_zero _ Q.hy]
  xp i _ := volAt_pos _ (Nat.succ_pos _)
  yp i hi := volAt_pos _ (by omega)
  pp _ _ := edgeNear_pos _ _ _
  qp _ _ := edgeNear_pos _ _ _
  smallX _ := Q.small_left n t
  smallY _ := Q.small_right n t

theorem ratios_regular : (Q.ratioData n t).Regular := by
  intro i hi
  simp only [ratioData, volAt, ratioP, ratioQ,
    show n + 1 - i = n - (i + 1) + 1 + 1 by omega,
    show n + 1 - (i + 1) = n - (i + 1) + 1 by omega,
    show n + 1 - (i + 2) = n - (i + 1) by omega, show n - i = n - (i + 1) + 1 by omega,
    rise_succ]
  exact ⟨Ratios.forward _ _ _, Ratios.forward _ _ _⟩

end LGT.SU3Vertex.LoopChart.LoopChain

end
