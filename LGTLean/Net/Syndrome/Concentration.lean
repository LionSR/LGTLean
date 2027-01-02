/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Tiles

/-!
# Few joint successes force many violated checks

Let `P q`, for `q` in a finite type `ι`, be commuting orthogonal projections on `ℂⁿ` (`Checks P`),
and let `H = count P = ∑ q, (1 - P q)`, whose eigenvalues are numbers of violated checks. Let
`D j`, for `j` in a finite type `J`, be pairwise disjoint sets of checks, and let `clean P R` be
the subspace on which all checks in `R` are satisfied.

Let `ρ` be a density matrix such that for every `T ⊆ J`

    Re tr (P_{clean P (⋃_{j ∈ T} D j)} ρ) ≤ a ^ |T|.

Then `Re tr (H ρ) ≥ (1 - a) |J|`, and for all natural `k` and all `0 ≤ z ≤ 1`

    z ^ k * Re tr (P_{H ≤ k} ρ) ≤ ((1 - z) a + z) ^ |J|.

With `z = 0` and `k = 0` the second inequality bounds the weight of the kernel of `H` by
`a ^ |J|`.

In a common eigenbasis of the projections the matrix `ρ` defines a probability distribution on
sets of failed checks. The hypothesis bounds the probability that given sets `D j` contain no
failed check, and each of the disjoint sets that does contain one contributes at least one to `H`.

## Main results

* `ManyBody.Syndrome.Checks.concentration`: both inequalities.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {P : ι → Module.End ℂ (EuclideanSpace ℂ n)} {q : ι} {R : Finset ι}

variable [DecidableEq ι] [Fintype J] [DecidableEq J] {D : J → Finset ι}

open LGT
open scoped ComplexOrder

omit [DecidableEq J] in
/-- **Small joint success probabilities force a large number of violated checks.** Let
`H = ∑ q, (1 - P q)` for commuting orthogonal projections `P q`, let `D j`, `j ∈ J`, be pairwise
disjoint sets of checks and let `ρ` be a density matrix in which, for every `T ⊆ J`, all checks in
`⋃_{j ∈ T} D j` are satisfied with probability at most `a ^ |T|`. Then the mean of `H` is at least
`(1 - a) |J|`, and the probability of `H ≤ k`, multiplied by `z ^ k`, is at most
`((1 - z) a + z) ^ |J|` for all `k` and all `0 ≤ z ≤ 1`. -/
theorem Checks.concentration [Fintype ι] (h : Checks P)
    {H : Module.End ℂ ℋ} (he : H = count P)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j))
    (hc : ∀ T : Finset J, ((clean P (T.biUnion D)).starProjectionMatrix * ρ).trace.re ≤
      a ^ T.card) :
    (1 - a) * Fintype.card J ≤ (toEuclideanLin.symm H * ρ).trace.re ∧
      ∀ k : ℕ, ∀ z : ℝ, 0 ≤ z → z ≤ 1 →
      z ^ k * ((spectralSubspace H (Set.Iic (k : ℝ))).starProjectionMatrix * ρ).trace.re ≤
        ((1 - z) * a + z) ^ Fintype.card J := by
  classical
  obtain ⟨y⟩ := h.outcomes
  have hl := y.law h hρ ht hc
  have hp (i) := pays hd (y.bad i)
  rw [y.mean he]
  refine ⟨hl.mean hp, fun k z hz hz' ↦ ?_⟩
  rw [y.cutoff h he]
  exact hl.tail hp hz hz' k

end ManyBody.Syndrome

end
