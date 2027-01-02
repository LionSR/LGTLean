/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.KetLoops
import LGTLean.Models.SU3Vertex.CubicSpectrum

/-!
# The chain in opposite-vertex coordinates

Removing all complete circuits in either orientation leaves two triples
of counts, each with a zero. A chain of dimension `n+1` distributes
`n` whole circuits between the two orientations.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

/-- The residual counts when the complete circuits have been removed. -/
structure LoopChain where
  x : Fin 3 → ℕ
  y : Fin 3 → ℕ
  hx : ∃ i, x i = 0
  hy : ∃ i, y i = 0

/-- Add whole circuits, in one orientation. -/
def rise (x : Fin 3 → ℕ) (j : ℕ) : Fin 3 → ℕ := fun i ↦ x i + j

@[simp] theorem rise_zero (x : Fin 3 → ℕ) : rise x 0 = x := by funext i; simp [rise]

theorem rise_succ (x : Fin 3 → ℕ) (j : ℕ) : rise x (j + 1) = rise x j + 1 := by
  funext i
  simp [rise, add_assoc]

theorem rise_pred (x : Fin 3 → ℕ) {j : ℕ} (h : 0 < j) : rise x j - 1 = rise x (j - 1) := by
  funext i
  change x i + j - 1 = x i + (j - 1)
  omega

theorem rise_pos (x : Fin 3 → ℕ) {j : ℕ} (h : 0 < j) (i : Fin 3) : 0 < rise x j i :=
  Nat.add_pos_right _ h

namespace LoopChain

variable (Q : LoopChain) (n t : ℕ)

def reverse : LoopChain := ⟨Q.y, Q.x, Q.hy, Q.hx⟩

def orient (s : Bool) := if s then Q.reverse else Q

def state (j : ℕ) := ket (triangle (rise Q.x j) (rise Q.y (n - j))) false t

/-- The sector label. For excess on the other species we use the
reversed chain so that the two labels correspond by a species swap. -/
def weight (s : Bool) :=
  label (triangle (Q.orient s).x (rise (Q.orient s).y n)) s t

theorem zero_prod : Q.x 2 * Q.x 0 * Q.x 1 = 0 := by
  obtain ⟨i, hi⟩ := Q.hx
  fin_cases i
  · rw [show Q.x 0 = 0 from hi, mul_zero, zero_mul]
  · rw [show Q.x 1 = 0 from hi, mul_zero]
  · rw [show Q.x 2 = 0 from hi, zero_mul, zero_mul]

theorem length_eq :
    chainLength (Q.y 2 + n) (Q.y 0 + n) (Q.y 1 + n) = n := by
  obtain ⟨i, hi⟩ := Q.hy
  unfold chainLength
  fin_cases i
  · rw [show Q.y 0 = 0 from hi]; omega
  · rw [show Q.y 1 = 0 from hi]; omega
  · rw [show Q.y 2 = 0 from hi]; omega

theorem state_eq {j : ℕ} (hj : j ≤ n) :
    Q.state n t j = chainKet false t (Q.x 2) (Q.x 0) (Q.x 1)
      (Q.y 2 + n) (Q.y 0 + n) (Q.y 1 + n) j := by
  simp only [state, triangle, rise, chainKet, Nat.add_sub_assoc hj]

theorem state_mem {j : ℕ} (hj : j ≤ n) : Q.state n t j ∈ sector (Q.weight n t false) := by
  rw [Q.state_eq n t hj]
  exact chainKet_mem_sector false t (Q.x 2) (Q.x 0) (Q.x 1) (Q.y 2 + n) (Q.y 0 + n)
    (Q.y 1 + n) (by rw [Q.length_eq]; exact hj)

theorem dimension (s : Bool) : Module.finrank ℂ (sector (Q.weight n t s)) = n + 1 :=
  (finrank_sector s t _ _ _ (Q.orient s).zero_prod).trans
    (congrArg (· + 1) ((Q.orient s).length_eq n))

theorem independent : LinearIndependent ℂ (fun j : Fin (n + 1) ↦ Q.state n t j) := by
  have he := Q.length_eq n
  have h := linearIndependent_chainKet false t (Q.x 2) (Q.x 0) (Q.x 1)
    (Q.y 2 + n) (Q.y 0 + n) (Q.y 1 + n)
  rw [he] at h
  simpa only [fun j : Fin (n + 1) ↦ Q.state_eq n t (Nat.le_of_lt_succ j.isLt)] using h

end LoopChain

end LGT.SU3Vertex.LoopChart

end
