/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactEntries

/-!
# Realizing the scalar first-zero hypotheses on each window

The signed-column residual supplies the two nonnegativity
conditions. All ratios remain in the original chain units.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

variable {o i j l : Fin (n + 1)}

theorem local_contact (pf : PerronFor (Fin (n + 1)))
    (h₀ : o.val + 1 = i.val) (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val)
    {r a b c d e : ℝ}
    (h : Contact (Q.rateAt s n t l) (Q.rateAt (!s) n t j) (Q.rateAt s n t i)
      (Q.rateAt (!s) n t i + Q.volumeAt n o)
      (Q.mat s n t i i) (Q.mat (!s) n t i i) (Q.mat s n t o o)
      (Q.volumeAt n i) (Q.volumeAt n o)
      (Q.mat (!s) n t o o - backwardMass (Q.mat (!s) n t) o) r a b c d e) :
    localContact s (Q.leftCounts n i) (Q.rightCounts n i) t r a b c d e := by
  rw [Q.front_at _ _ _ h₁ h₂, Q.opposite_at s n t h₁, Q.prior_at _ _ _ h₀,
    Q.residual_at s n t pf h₀, Q.site_at, Q.site_at, volumeAt, ← Q.left_sub n h₀] at h
  exact h

theorem local_window (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged)
    (h₀ : o.val + 1 = i.val) (h₁ : i.val + 1 = j.val) (h₂ : j.val + 1 = l.val) :
    localWindow s (Q.leftCounts n i) (Q.rightCounts n i) t ∧
      separation s (Q.leftCounts n i) (Q.rightCounts n i) t ∧
      strength s (Q.leftCounts n i) (Q.rightCounts n i) t := by
  have hm := local_margins s (x := Q.leftCounts n o) (y := Q.rightCounts n l)
    (counts_nonneg _) (counts_nonneg _) (Nat.cast_nonneg t)
    (Q.ordered_left n hq o) (Q.ordered_right n hq l)
  rw [← Q.left_step n h₀, ← Q.right_step n h₂, ← Q.right_step n h₁] at hm
  obtain ⟨hd, hk, hs⟩ := hm
  have ha := Q.first_band s n t pf
  have hb := Q.first_band (!s) n t pf
  have hp := ha.rate l (show 0 < l.val by omega)
  have hq' := hb.rate j (show 0 < j.val by omega)
  rw [Q.front_at s n t h₁ h₂] at hp
  rw [Q.opposite_at s n t h₁] at hq'
  have hK := ha.rate i (show 0 < i.val by omega)
  have hR := add_nonneg (hb.rate i (show 0 < i.val by omega)).le
    (show 0 ≤ volume (Q.leftCounts n i - 1) from by
      rw [Q.left_sub n h₀]; exact volume_nonneg _)
  have hD (b : Bool) (j) := (Q.connected b n t).diag_pos (Q.positiveRoots b n t) pf j
  have hδ := ha.remainder i
  rw [Q.site_at, Q.mass_at _ _ _ pf] at hδ
  refine ⟨⟨hp, hq', hK, hR, ?_, ?_, ?_, volume_nonneg _, ?_, ?_, hδ.le, hd,
    gap_test _ hp hK hR hk hs⟩, hs, hk⟩
  · rw [← Q.site_at]; exact (hD _ _).le
  · rw [← Q.site_at]; exact (hD _ _).le
  · rw [← Q.prior_at _ _ _ h₀]; exact (hD _ _).le
  · rw [Q.left_sub n h₀]; exact volume_nonneg _
  · rw [← Q.residual_at s n t pf h₀]; exact (hb.remainder o).le

end LGT.SU3Vertex.LoopChart.LoopChain

end
