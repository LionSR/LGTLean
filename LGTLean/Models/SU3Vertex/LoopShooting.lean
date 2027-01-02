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
# The two factors of the seventh Casimir operator satisfy the shooting criterion

A `LoopChain` `Q` consists of two triples `Q.x`, `Q.y` of natural numbers, each with a zero. Ket `j`
of its chain of `n + 1` naive kets has, on the edge opposite the leg `i` of a trivalent `SU(3)`
vertex, `Q.x i + j` links of one cyclic orientation and `Q.y i + n - j` of the other, and `t`
unpaired determinants, `T_A†` for `s = false` and `T_B†` for `s = true`.

Let `A = Q.mat false n t` and `B = Q.mat true n t` be the real five-diagonal matrices of `T_A T_A†`
and `T_B T_B†`, with denominators cleared, in chains of `n + 1` kets with the signs `(-1)^j`, which
have `t` unpaired determinants for `A` and `t + 1` for `B`. Their off-diagonal entries are
nonpositive. In the sector with `n + 2` kets the nonzero eigenvalues of the seventh Casimir operator
`(T_A T_B)† T_A T_B` are those of `A B`, divided by `Q.totalScale n t > 0`.

In column `j` let `X = Q.x + j` and `Y = Q.y + n - j` be the triples of link powers
(`Q.leftCounts n j`, `Q.rightCounts n j`), and `v_j = X₀ X₁ X₂` (`Q.volumeAt n j`). Above the
diagonal `A_{j-1,j} = -v_j p_j` and `A_{j-2,j} = -v_j v_{j-1}` with `p_j = Q.rateAt false n t j`,
and `B` has the same form with `q_j = Q.rateAt true n t j`. Let `T = Q.stepScale n t`. Every
eigenvalue `σ² > 0` of `A B`, `σ > 0`, satisfies `σ ≤ T²`.

To prove that the eigenvalues of `A B` are simple one solves the first rows of `A u + σ z = 0`,
`B z + σ u = 0` from positive values at site `0`, with a coupling that grows from `0` to `σ`. In a
*contact* at `i` one of the two components has its first zero, at the site `i + 1`. The entries of
`A` and `B` near `i` then satisfy the inequalities `ManyBody.InversePositive.Contact`.

A *cut* `k` (`ManyBody.InversePositive.EndCut`) is a site with `k = n`, or with `k ≥ 2`,
`15 v_k ≤ 2 T`, `15 v_{k+1} ≤ 2 T` and small sums `∑ i ≥ k, |·_{ij}|` for `A` and `B`: at most
`9 σ / 20` for columns `j ≥ k` and half as much for `j = k - 1, k - 2`.

In the statements, `PerronFor (Fin (n + 1))` is the Perron–Frobenius theorem for nonnegative
matrices of this order, proved as `perronFor`.

This file verifies the hypotheses `Stops` and `StartBound` of the criterion
`ManyBody.InversePositive.ShootingPair.complex_endpoint` (the others are in `ShootingBands.lean`)
for a chain with nondecreasing triples and `∑ Q.x ≤ ∑ Q.y` (`Q.Arranged`) and `0 < σ ≤ T²`, where
`σ²` is at most the product of any two bounds for the absolute column sums of `A` and `B`:

* `B_{00} + σ < p_2 q_1` if `n ≥ 2`, and the same with `A` and `B` exchanged, which together with
  `StartBound` excludes a contact at site `0`; a contact at a site `i`, `1 ≤ i ≤ n - 2`, implies
  that `i + 1` is a cut (`Stops`);
* `σ² ≤ p_2 q_1 A_{00}` if `n ≥ 2`, which allows the second component to start arbitrarily close to
  zero (`StartBound`).

For the contact the chain is described by one of three chambers of seven nonnegative variables
(`Q.Represents`), and the polynomial comparisons of `ContactChecks.lean` and `TailChecks.lean`
show that the columns from `i` on have absolute sums at most `9 σ / 20`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.stops` — the statement on contacts, for both factors.
* `LGT.SU3Vertex.LoopChart.LoopChain.start_endpoint` — the statement at the left end.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

variable {i k : Fin (n + 1)} {σ : ℝ}

/-- The column bound `Q.columnAt s n t k` at a column `k ≥ i` in terms of the link numbers at column
`i` and the distance `k - i`. -/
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

/-- Let `Q.Arranged` hold, `0 < σ ≤ T²`, and let `σ²` be at most the product of any bounds for the
absolute column sums of `A` and `B`. Let `M_s` be the factor `s` and `M_{s'}` the other one. Then
`M_{s'}(0, 0) + σ` is less than the product of the rates of `M_s` at column `2` and of `M_{s'}` at
column `1`, if `n ≥ 2`, which with `StartBound` excludes a contact at site `0`. A contact at a site
`i`, `1 ≤ i ≤ n - 2`, with squared coupling at most `σ²` implies that `i + 1` is a cut. Both values
of `s` are needed, for the zeros of the two components. -/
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

/-- Let `Q.Arranged` hold and let `σ²` be at most the product of any bounds for the absolute column
sums of `A` and `B`. If `n ≥ 2`, then `σ² ≤ p_2 q_1 A_{00}`. -/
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
