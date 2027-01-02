/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopWindow
import LGTLean.Models.SU3Vertex.TailThreshold
import LGTLean.Models.SU3Vertex.ContactChecks
import LGTLean.Models.SU3Vertex.TailChecks
import LGTLean.Models.SU3Vertex.EndpointChecks

/-!
# The shooting criterion applies at every admissible coupling

A contact at the first site is impossible. An interior contact
forces the current site to be at or beyond the first certified
cut, which is all that the continuation argument requires.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

variable {i k : Fin (n + 1)} {σ : ℝ}

theorem shift_column (h : i ≤ k) :
    Q.columnAt s n t k =
      colMass s (Q.leftCounts n i + fun _ ↦ ((k.val - i.val : ℕ) : ℝ))
        (Q.rightCounts n i - fun _ ↦ ((k.val - i.val : ℕ) : ℝ)) (t : ℝ) := by
  have hl : Q.leftCounts n k = Q.leftCounts n i + fun _ ↦ ((k.val - i.val : ℕ) : ℝ) := by
    funext j
    simp [leftCounts, counts, rise, Nat.cast_sub (show i.val ≤ k.val from h)]
  have hr : Q.rightCounts n k = Q.rightCounts n i - fun _ ↦ ((k.val - i.val : ℕ) : ℝ) := by
    funext j
    simp only [rightCounts, counts, rise, Pi.sub_apply, Nat.cast_add,
      Nat.cast_sub (show k.val ≤ n by omega), Nat.cast_sub (show i.val ≤ n by omega),
      Nat.cast_sub (show i.val ≤ k.val from h)]
    ring
  rw [columnAt, hl, hr]

theorem stops (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged)
    (hs : 0 < σ) (hr : σ ≤ Q.stepScale n t ^ 2)
    (hn : ColumnLimit (Q.mat false n t) (Q.mat true n t) (σ ^ 2)) :
    Stops (Q.mat s n t) (Q.mat (!s) n t) (Q.volumeAt n)
      (Q.rateAt s n t) (Q.rateAt (!s) n t) (Q.stepScale n t) σ := by
  refine ⟨fun _ _ ↦ Q.first_window s n t hr, ?_⟩
  intro o i j l h₀ h₁ h₂ r hle a b c d e he
  have hi : 1 ≤ i.val := by omega
  obtain ⟨u, z, hdata, hx, hy, hu, hf⟩ := Q.chamber_at n t hq i hi (by omega)
  obtain ⟨hw, hm, hk⟩ := Q.local_window s n t pf hq h₀ h₁ h₂
  have hl := Q.local_contact s n t pf h₀ h₁ h₂ he
  have hN : spanSize z = (n : ℝ) := by
    rw [spanSize, show z 4 + z 5 + 2 + 1 = z 4 + 1 + (z 5 + 2) by ring, hu, hf, ← Nat.cast_add,
      Nat.add_sub_of_le (by omega)]
  have hh : 16 * r ≤ 16 * fullBound u z := by
    rw [fullBound, hN]
    exact mul_le_mul_of_nonneg_left (hle.trans (hdata.limit pf hn)) (by norm_num)
  rw [← hx, ← hy, ← hdata.excess] at hw hm hk hl
  have hc := (checked u s).weak hdata.nonneg hs hle hh hw hm hk hl
  apply Q.end_cut s n t pf hq hs hr hi h₁ h₂
  intro b k h
  have hd : ((k.val - i.val : ℕ) : ℝ) ≤ z 5 + 2 := by
    rw [hf]
    exact Nat.cast_le.mpr (by omega)
  apply le_trans _ hc
  have ht' := tail_bound u b hdata.nonneg (Nat.cast_nonneg _) hd
  rw [massAt, hx, hy, hdata.excess] at ht'
  rw [Q.shift_column b n t h]
  exact ht'

theorem start_endpoint (pf : PerronFor (Fin (n + 1))) (hq : Q.Arranged)
    (hn : ColumnLimit (Q.mat false n t) (Q.mat true n t) (σ ^ 2)) :
    StartBound (Q.mat false n t) (Q.rateAt false n t) (Q.rateAt true n t) σ 1 0 := by
  right
  intro j l hj hl
  obtain ⟨c, z, h, hu, _⟩ := Q.represent n t hq (n - 2) 0
  have hu' : z 4 + 2 = (n : ℝ) := by
    rw [hu, Nat.cast_sub (show 2 ≤ n by omega), Nat.cast_ofNat, sub_add_cancel]
  have hb := endpoint_bound c h.nonneg
  dsimp only at hb
  have hx := h.asc 0
  have hy := h.desc 0
  rw [Fin.val_zero, Nat.cast_zero] at hx
  rw [Fin.val_zero, Nat.sub_zero] at hy
  rw [hu', hx, hy, h.excess] at hb
  have he : (0 : Fin (n + 1)).val + 1 = j.val := hj
  rw [Q.front_at false n t he hl, Q.site_at]
  change _ ≤ _ * Q.rateAt (!false) n t j * _
  rw [Q.opposite_at false n t he]
  exact (h.limit pf hn).trans hb

end LGT.SU3Vertex.LoopChart.LoopChain

end
