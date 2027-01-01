/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.RectangleHeights
import QICLean.Probability.MTP2Jump

/-!
# The lattice inequality for the electric energy on a rectangle

Pair the lower of two heights at one plaquette with the lower at its
neighbour, and the higher with the higher. This decreases the sum of
the two squared differences, even in a fixed background field. The
boundary contributes with exterior height zero.

Source: [the compact QED problem](../../../docs/conjectures/compact_qed_gap.md),
Section 2, Theorem 2, the electric factor of the lattice inequality.
-/

namespace LGT.Rectangle

variable {m n : ℕ}

private theorem fromAbove_pair (f g : Fin n → ℤ) (op : ℤ → ℤ → ℤ) (h : op 0 0 = 0)
    (b : Fin (n + 1)) :
    fromAbove (fun j ↦ op (f j) (g j)) b = op (fromAbove f b) (fromAbove g b) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) b
  · have hn : ∀ j : Fin n, j.castSucc ≠ Fin.last n := fun j ↦ (Fin.castSucc_lt_last j).ne
    simp [fromAbove, hn, h]
  · simp

private theorem fromBelow_pair (f g : Fin n → ℤ) (op : ℤ → ℤ → ℤ) (h : op 0 0 = 0)
    (b : Fin (n + 1)) :
    fromBelow (fun j ↦ op (f j) (g j)) b = op (fromBelow f b) (fromBelow g b) := by
  refine Fin.cases ?_ (fun j ↦ ?_) b
  · simp [h]
  · simp

/-- Reversing all heights reverses every flux. -/
theorem heightFlux_neg (x : Fin m × Fin n → ℤ) : heightFlux (-x) = -heightFlux x := by
  funext e
  simp [heightFlux, Finset.sum_neg_distrib]

/-- Sorting two height configurations decreases the sum of squared
fluxes at each individual link. The sign of a vertical flux is fixed by
the counterclockwise orientation in `rectanglePlaquette`.
Source: [compact QED, Theorem 2](../../../docs/conjectures/compact_qed_gap.md),
the equal-time factor. This also allows a common background shift. -/
theorem heightFlux_sq_submodular (x y : Fin m × Fin n → ℤ) (e : RectangleLink m n) (s : ℝ) :
    (((heightFlux (x ⊓ y) e : ℤ) : ℝ) + s) ^ 2 + (((heightFlux (x ⊔ y) e : ℤ) : ℝ) + s) ^ 2 ≤
      (((heightFlux x e : ℤ) : ℝ) + s) ^ 2 + (((heightFlux y e : ℤ) : ℝ) + s) ^ 2 := by
  have ha (k : ℕ) (f g : Fin k → ℤ) (b : Fin (k + 1)) :
      ((fromAbove (fun j ↦ f j ⊓ g j) b : ℤ) : ℝ) =
        min ((fromAbove f b : ℤ) : ℝ) (fromAbove g b : ℤ) ∧
      ((fromAbove (fun j ↦ f j ⊔ g j) b : ℤ) : ℝ) =
        max ((fromAbove f b : ℤ) : ℝ) (fromAbove g b : ℤ) := by
    rw [fromAbove_pair f g (· ⊓ ·) (by simp), fromAbove_pair f g (· ⊔ ·) (by simp)]
    constructor
    · exact Int.cast_min ..
    · exact Int.cast_max ..
  have hb (k : ℕ) (f g : Fin k → ℤ) (b : Fin (k + 1)) :
      ((fromBelow (fun j ↦ f j ⊓ g j) b : ℤ) : ℝ) =
        min ((fromBelow f b : ℤ) : ℝ) (fromBelow g b : ℤ) ∧
      ((fromBelow (fun j ↦ f j ⊔ g j) b : ℤ) : ℝ) =
        max ((fromBelow f b : ℤ) : ℝ) (fromBelow g b : ℤ) := by
    rw [fromBelow_pair f g (· ⊓ ·) (by simp), fromBelow_pair f g (· ⊔ ·) (by simp)]
    constructor
    · exact Int.cast_min ..
    · exact Int.cast_max ..
  rcases e with ⟨i, b⟩ | ⟨a, j⟩
  · have A := ha n (fun j ↦ x (i, j)) (fun j ↦ y (i, j)) b
    have B := hb n (fun j ↦ x (i, j)) (fun j ↦ y (i, j)) b
    simp only [heightFlux_inl, Pi.inf_apply, Pi.sup_apply, Int.cast_sub, A.1, A.2, B.1, B.2]
    exact ProbabilityTheory.submodular_sq_difference ..
  · have A := ha m (fun i ↦ x (i, j)) (fun i ↦ y (i, j)) a
    have B := hb m (fun i ↦ x (i, j)) (fun i ↦ y (i, j)) a
    simp only [heightFlux_inr, Pi.inf_apply, Pi.sup_apply, Int.cast_sub, A.1, A.2, B.1, B.2]
    exact ProbabilityTheory.submodular_sq_difference ..

end LGT.Rectangle
