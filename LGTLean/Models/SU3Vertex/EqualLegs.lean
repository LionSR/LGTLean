/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.GroundConcavity
import LGTLean.Net.Krylov.ReflectedKernel
import LGTLean.Net.LogConcavity.OmittedWeight

/-!
# A lower bound for the number of kets when all three legs are equal

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

On the chain with `N + 1 = n + 2` kets, the zero eigenvector of the seventh Casimir operator has
the coefficients `(-1)^i z_i`, `0 ≤ i ≤ N`, with `z_i > 0` (`Q.amplitude n t i`). If both triples
are zero (`equalLegs`), all three legs carry the representation `(N + t, N)`, when the excess is in
the species `A`.

## Main results

* `LGT.SU3Vertex.LoopChart.LoopChain.equalLegs_profile`: for equal legs, `z_{N-i} = z_i`, the
  sequence `z` is log-concave, and `z_i / C(N, i)³` is log-convex
  (`ManyBody.LogConcavity.Profile`).
* `LGT.SU3Vertex.LoopChart.LoopChain.equalLegs_omission`: for every set `S` of indices with
  `4 |S| ≤ N`,

    Σ_{i ∉ S} z_i ≥ (1/2) exp(-12 |S|²/N) Σ_i z_i.

So a set of indices that leaves out only a small fixed fraction of the total weight has at least of
order `√N` elements, for every `t`. This is the converse of the Gaussian tail bound `ground_tail`.
It concerns the coefficients `z_i`; the kets are not orthogonal, and the consequence for the
fidelity is drawn elsewhere.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm ManyBody.LogConcavity

/-- Reversing the chain reverses the coefficients: `z_{n+1-i}` for `Q.reverse` is `z_i` for `Q`. -/
theorem amplitude_reverse {i : ℕ} (hi : i ≤ n + 1) :
    Q.reverse.amplitude n t (n + 1 - i) = Q.amplitude n t i := by
  unfold amplitude
  congr 1
  apply coefficient_flip (N := n + 1) _ hi
  intro j hj
  simp only [zeroRow, reverse, Row.flip, Nat.add_sub_cancel,
    Nat.sub_sub_self (show j ≤ n by omega), show n - j = 0 ↔ j = n by omega,
    show n - j = n ↔ j = 0 by omega]

/-- The chain with both triples zero, which belongs to three equal legs. -/
def equalLegs : LoopChain := ⟨0, 0, ⟨0, rfl⟩, ⟨0, rfl⟩⟩

/-- For the zero triple, `V(0 + i) = i³`. -/
theorem volAt_zero_triple (i : ℕ) : volAt 0 i = (i : ℝ) ^ 3 := by
  simp [volAt, volume, counts, rise]; ring

/-- For equal legs the sequence `z_0, …, z_N`, `N = n + 1`, is positive, symmetric and log-concave,
and its quotient by the cubes of the binomial coefficients is log-convex. -/
theorem equalLegs_profile :
    Profile (n + 1) (equalLegs.amplitude n t) where
  pos _ := equalLegs.amplitude_pos n t
  symm _ := equalLegs.amplitude_reverse n t
  lc i hi := (equalLegs.amplitude_log_concave n t (by omega)).le
  grow i hi := by
    have h := ((equalLegs.ratios_regular n t).strict
      (equalLegs.amplitude_fits n t).solves i (by omega)).1
    rw [RatioData.raw_ratio _ _ (by omega), RatioData.raw_ratio _ _ (by omega)] at h
    simpa only [ratioData, show equalLegs.x = 0 by rfl, show equalLegs.y = 0 by rfl,
      volAt_zero_triple] using h.le

/-- **Omitted weight.** For equal legs and every set `S` of indices with `4 |S| ≤ N = n + 1`, the
coefficients outside `S` have sum at least `(1/2) exp(-12 |S|²/N)` times the total. -/
theorem equalLegs_omission (S : Finset (Fin (n + 2))) (hs : 4 * S.card ≤ n + 1) :
    Real.exp (-(12 * (S.card : ℝ) ^ 2 / (n + 1))) / 2 *
        ∑ i : Fin (n + 2), equalLegs.amplitude n t i ≤
      ∑ i ∈ Sᶜ, equalLegs.amplitude n t i := by
  simpa only [Nat.cast_add, Nat.cast_one] using (equalLegs_profile n t).omitted S hs

end LGT.SU3Vertex.LoopChart.LoopChain

end
