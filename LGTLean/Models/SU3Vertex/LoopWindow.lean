/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.ContactEntries

/-!
# The inequalities at a contact for the two factors of the seventh Casimir operator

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

For a first zero in the component of the factor `s` (`false` for `A`; for `true` exchange `A` and
`B`) they involve `P = p_{i+2}`, `Q' = q_{i+1}`, `K = p_i`, `R = q_i + v_{i-1}`, `d = A_{ii}`,
`D = B_{ii}`, `E = A_{i-1,i-1}` and `β = B_{i-1,i-1} - ∑ j < i - 1, |B_{j,i-1}|`. These are
polynomials in `X`, `Y` at column `i` and in `t`, called `front`, `opposite`, `edgeValue`,
`siteValue`, `prior`, `remainder` (`ContactCoefficients.lean`).

In the statements, `PerronFor (Fin (n + 1))` is the Perron–Frobenius theorem for nonnegative
matrices of this order, proved as `perronFor`.

For `1 ≤ i ≤ n - 2` this file verifies the hypotheses `ManyBody.InversePositive.Window` of the
scalar argument at a contact: signs of these numbers, `P ≤ K`, `(P + R) E < K (P Q' - D)`, and
`d ≥ v_i (K + v_{i-1})`. The signs of `β` and of the last difference follow from the positivity of
the signed column sums of `A` and `B`. Both triples are assumed to be nondecreasing, with
`∑ Q.x ≤ ∑ Q.y` (`Q.Arranged`).

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.local_contact` — a contact for the matrices is a contact for
  the polynomials.
* `LGT.SU3Vertex.LoopChart.LoopChain.local_window` — the hypotheses of the scalar argument.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open Shooting

variable {o i j l : Fin (n + 1)}

/-- A contact at `i`, formulated with the entries of the two matrices, is a contact for the
polynomials `front`, `opposite`, … in the link numbers at column `i`. -/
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

/-- For a chain with `Q.Arranged` and `1 ≤ i ≤ n - 2` the numbers `P, Q', K, R, d, D, E, β` at
column `i` satisfy the sign conditions and inequalities of `ManyBody.InversePositive.Window`, as
well as `6 E < K P` (`strength`) and the inequality `separation`. -/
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
