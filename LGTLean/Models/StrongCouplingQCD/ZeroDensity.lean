/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.NegativeWeight

/-!
# A negative weight of pion exchanges at zero baryon chemical potential

Setting: two-flavor lattice QCD with the gauge group `SU(3)` in the strong coupling, chiral and
continuous time limits, as in `LGTLean/Models/StrongCouplingQCD/NegativeWeight.lean`. A site has a
finite-dimensional space of hadron states for every baryon number `-2, …, 2`. Neighbouring sites
exchange pions: an exchange `⟨x, y, a, b⟩` applies the operator `E_{ab}` at `x` and `E_{ba}` at
`y`, with flavor labels `a, b ∈ {0, 1, 2, 3}`. The weight of a sequence of `n` exchanges with
given baryon numbers is `3^{-n}` times the product over the sites of the traces of the products of
their operators (`weight`), and `summedWeight h` is its sum over the baryon numbers, with
`h = exp(μ_B / T)`.

The file gives eight exchanges on a chain of three sites whose summed weight at `μ_B = 0`, that is
`h = 1`, is `-368/729`. So the weights of the exchanges, with the hadron states and the baryon
numbers of all sites summed, are not all nonnegative.

*Proof.* The traces at a site are integers, computed in the kernel (`chainTraces`). Their sums
over the baryon number are `-3`, `12` and `92`, and `-3 · 12 · 92 / 3^8 = -368/729`.

## Main definitions

* `LGT.StrongCoupling.chainExchanges`

## Main results

* `LGT.StrongCoupling.summedWeight_chain`
-/

open Finset

namespace LGT.StrongCoupling

/-- Eight pion exchanges between the sites `0, 1` and `1, 2` of a chain. The last one of the list is
the first in time. -/
def chainExchanges : List (Exchange (Fin 3)) :=
  [⟨1, 2, 2, 0⟩, ⟨0, 1, 2, 0⟩, ⟨0, 1, 1, 2⟩, ⟨1, 2, 2, 1⟩,
    ⟨1, 2, 1, 2⟩, ⟨0, 1, 3, 1⟩, ⟨0, 1, 0, 3⟩, ⟨1, 2, 0, 2⟩]

/-- Every entry of `chainExchanges` is an exchange of a pion between neighbouring sites: one of
the labels `a`, `b` is in `{0, 1}` and the other in `{2, 3}`. -/
theorem chainExchanges_pion : ∀ e ∈ chainExchanges,
    (e.a < 2) ≠ (e.b < 2) ∧ e.source.val + 1 = e.target.val := by decide

/-- The flavor labels `(a, b)` of the operators `E_{ab}` that act at each of the three sites, the
last one first. -/
def chainOperators : Fin 3 → List (Fin 4 × Fin 4) :=
  ![[(2, 0), (1, 2), (3, 1), (0, 3)],
    [(2, 0), (0, 2), (2, 1), (2, 1), (1, 2), (1, 3), (3, 0), (0, 2)],
    [(0, 2), (1, 2), (2, 1), (2, 0)]]

/-- The operators that the exchanges `chainExchanges` apply at the site `x` are
`chainOperators x`. -/
theorem localOperators_chain (x : Fin 3) :
    localOperators chainExchanges x = chainOperators x := by
  revert x; decide

/-- The traces of the product of the operators at the site `x` on the hadron states with baryon
number `k - 2`, for `k = 0, …, 4`. -/
def chainTraces : Fin 3 → Fin 5 → ℤ :=
  ![![0, 1, -40, 36, 0],
    ![0, 108, -96, 0, 0],
    ![0, 16, 60, 16, 0]]

theorem traceSum_chain_zero_zero : traceSum 0 (chainOperators 0) = 0 := by
  decide +kernel

theorem traceSum_chain_zero_one : traceSum 1 (chainOperators 0) = 1152 := by
  decide +kernel

theorem traceSum_chain_zero_two : traceSum 2 (chainOperators 0) = -46080 := by
  decide +kernel

theorem traceSum_chain_zero_three : traceSum 3 (chainOperators 0) = 41472 := by
  decide +kernel

theorem traceSum_chain_zero_four : traceSum 4 (chainOperators 0) = 0 := by
  decide +kernel

theorem traceSum_chain_one_zero : traceSum 0 (chainOperators 1) = 0 := by
  decide +kernel

theorem traceSum_chain_one_one : traceSum 1 (chainOperators 1) = 124416 := by
  decide +kernel

theorem traceSum_chain_one_two : traceSum 2 (chainOperators 1) = -110592 := by
  decide +kernel

theorem traceSum_chain_one_three : traceSum 3 (chainOperators 1) = 0 := by
  decide +kernel

theorem traceSum_chain_one_four : traceSum 4 (chainOperators 1) = 0 := by
  decide +kernel

theorem traceSum_chain_two_zero : traceSum 0 (chainOperators 2) = 0 := by
  decide +kernel

theorem traceSum_chain_two_one : traceSum 1 (chainOperators 2) = 18432 := by
  decide +kernel

theorem traceSum_chain_two_two : traceSum 2 (chainOperators 2) = 69120 := by
  decide +kernel

theorem traceSum_chain_two_three : traceSum 3 (chainOperators 2) = 18432 := by
  decide +kernel

theorem traceSum_chain_two_four : traceSum 4 (chainOperators 2) = 0 := by
  decide +kernel

/-- The trace of the product of the pion operators at the site `x`, on the states with baryon
number `k - 2`, is the integer `chainTraces x k`. -/
theorem trace_chain (x : Fin 3) (k : Fin 5) :
    LinearMap.trace ℂ _ (pionProduct k (localOperators chainExchanges x)) = chainTraces x k := by
  rw [localOperators_chain]
  fin_cases x <;> fin_cases k
  · refine (trace_pionProduct isSinglet_zero _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_zero_zero)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_one _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_zero_one)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_two _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_zero_two)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_three _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_zero_three)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_four _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_zero_four)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_zero _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_one_zero)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_one _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_one_one)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_two _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_one_two)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_three _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_one_three)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_four _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_one_four)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_zero _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_two_zero)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_one _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_two_one)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_two _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_two_two)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_three _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_two_three)).trans ?_
    norm_num [chainTraces]
  · refine (trace_pionProduct isSinglet_four _).trans ?_
    refine (congrArg _ (congrArg _ traceSum_chain_two_four)).trans ?_
    norm_num [chainTraces]

/-- **A negative weight at zero chemical potential**: after the sum over the hadron states and the
baryon numbers of all three sites the eight exchanges have the weight `-368/729`. -/
theorem summedWeight_chain : summedWeight 1 chainExchanges = -(368 / 729) := by
  have h1 : summedWeight 1 chainExchanges =
      (3 : ℂ)⁻¹ ^ 8 * ∏ x, ∑ k : Fin 5, (chainTraces x k : ℂ) := by
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [weight]
    simp only [trace_chain, Complex.ofReal_one, one_zpow, prod_const_one, one_mul]
    rfl
  rw [h1]
  norm_num [Fin.prod_univ_three, Fin.sum_univ_five, chainTraces]

end LGT.StrongCoupling
