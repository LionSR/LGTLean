/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.TailCut
import LGTLean.Models.SU3Vertex.WindowMargins

/-!
# Identifying the four-site data from the loop matrices

At index zero the formal expression for the predecessor volume
is multiplied by zero. The same polynomial therefore gives the
correct residual all the way to the left endpoint.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

variable {o i j l : Fin (n + 1)}

theorem right_sub (h : i.val + 1 = j.val) :
    Q.rightCounts n i - 1 = Q.rightCounts n j := by
  rw [Q.right_step n h, add_sub_cancel_right]

theorem left_sub (h : i.val + 1 = j.val) :
    Q.leftCounts n j - 1 = Q.leftCounts n i := by
  rw [Q.left_step n h, add_sub_cancel_right]

theorem mass_at (pf : PerronFor (Fin (n + 1))) (i : Fin (n + 1)) :
    backwardMass (Q.mat s n t) i =
      Q.volumeAt n i * (Q.rateAt s n t i + volume (Q.leftCounts n i - 1)) := by
  have ha := Q.first_band s n t pf
  by_cases hi : i = 0
  · rw [hi, ha.zero, zero_mul, backwardMass]
    simp [show Finset.Iio (0 : Fin (n + 1)) = ∅ from Finset.Iio_bot]
  · let o : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    have hh : o.val + 1 = i.val := Nat.sub_add_cancel (Fin.pos_of_ne_zero hi)
    rw [ha.mass hh, Q.left_sub n hh]
    rfl

theorem prior_at (h : o.val + 1 = i.val) :
    Q.mat s n t o o = prior s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [site_at, prior, Q.left_sub n h, Q.right_step n h]

theorem residual_at (pf : PerronFor (Fin (n + 1))) (h : o.val + 1 = i.val) :
    Q.mat (!s) n t o o - backwardMass (Q.mat (!s) n t) o =
      Shooting.remainder s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [Shooting.remainder, Q.prior_at _ n t h, Q.mass_at _ n t pf,
    volumeAt, rateAt, Q.left_sub n h, Q.right_step n h]

theorem front_at (h : i.val + 1 = j.val) (h' : j.val + 1 = l.val) :
    Q.rateAt s n t l = front s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [rateAt, front, Q.right_sub n h, Q.right_sub n h', Q.left_step n h', Q.left_step n h]

theorem opposite_at (h : i.val + 1 = j.val) :
    Q.rateAt (!s) n t j = opposite s (Q.leftCounts n i) (Q.rightCounts n i) (t : ℝ) := by
  rw [rateAt, opposite, Q.right_sub n h, Q.left_step n h]

theorem first_window {σ : ℝ} (hr : σ ≤ Q.stepScale n t ^ 2)
    (h : 1 = j.val) (h' : j.val + 1 = l.val) :
    Q.mat (!s) n t 0 0 + σ < Q.rateAt s n t l * Q.rateAt (!s) n t j := by
  let i : Fin (n + 1) := 0
  have hi : i.val + 1 = j.val := h
  apply lt_of_le_of_lt (add_le_add (le_refl _) hr)
  have hm := Shooting.initial_pos s (x := Q.leftCounts n i) (y := Q.rightCounts n l)
    (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg t)
  change Q.mat (!s) n t i i + _ < _
  rw [Q.site_at, Q.scale_at n t i, rateAt, rateAt, Q.left_step n h', Q.left_step n hi,
    Q.right_step n hi, Q.right_step n h']
  exact hm

end LGT.SU3Vertex.LoopChart.LoopChain

end
