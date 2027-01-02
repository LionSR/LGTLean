/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Projection

/-!
# The number of violated checks as an operator

Let `P q`, for `q` in a finite type `ι`, be pairwise commuting orthogonal projections on `ℂⁿ`
(`Checks P`). The operator

    count P = ∑ q, (1 - P q)

has an energy cost of one for each violated check. If `y : Outcomes P` is an orthonormal basis of
common eigenvectors and `y.bad i` is the set of the checks failed by the `i`-th vector, then this
vector is an eigenvector of `count P` with eigenvalue `|y.bad i|`. Hence, for every matrix `ρ`,
with `prob y.U ρ i` the probability of the `i`-th vector in the state `ρ`,

* the mean `Re tr (count P ρ)` is `∑ i, |y.bad i| * prob y.U ρ i`;
* the weight of the spectral subspace with eigenvalues at most `k` is the sum of `prob y.U ρ i`
  over the `i` with `|y.bad i| ≤ k`.

The state `ρ` need not be diagonal in the basis.

## Main definitions

* `ManyBody.Syndrome.count`: the sum of the complementary projections.

## Main results

* `ManyBody.Syndrome.Outcomes.eigen`, `ManyBody.Syndrome.Outcomes.mean` and
  `ManyBody.Syndrome.Outcomes.cutoff`: the three statements above.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Syndrome

variable {n ι J : Type*} [Fintype n] [DecidableEq n]
  {U A ρ : Matrix n n ℂ} {v : EuclideanSpace ℂ n} {S : Set ℝ} {a : ℝ}

local notation "ℋ" => EuclideanSpace ℂ n

variable {P : ι → Module.End ℂ (EuclideanSpace ℂ n)} {q : ι} {R : Finset ι}

open LGT

variable [Fintype ι] {H : Module.End ℂ (EuclideanSpace ℂ n)}

/-- The operator `∑ q, (1 - P q)`. For commuting orthogonal projections it counts the violated
checks. -/
def count (P : ι → Module.End ℂ ℋ) := ∑ q, (1 - P q)

omit [DecidableEq n] in
/-- The operator `count P` is symmetric if every `P q` is an orthogonal projection. -/
theorem Checks.symmetric (h : Checks P) : (count P).IsSymmetric :=
  LinearMap.isSymmetric_sum _ fun q _ ↦ LinearMap.IsSymmetric.id.sub (h.projection q).isSymmetric

/-- The `i`-th vector of a common eigenbasis is an eigenvector of `count P`. Its eigenvalue is the
number of checks that it fails. -/
theorem Outcomes.eigen (y : Outcomes P) (i : n) :
    count P (ket y.U i) = (((y.bad i).card : ℝ) : ℂ) • ket y.U i := by
  classical
  have ht (q : ι) : (1 - P q) (ket y.U i) =
      if q ∈ y.bad i then ket y.U i else 0 := by
    rw [LinearMap.sub_apply, one_apply_eq_self]
    split
    · rename_i hi
      rw [y.fails i q hi, sub_zero]
    rename_i hi
    rw [y.passes i q hi, sub_self]
  simp only [count, LinearMap.sum_apply, ht, ← sum_filter]
  simp [Nat.cast_smul_eq_nsmul]

/-- The mean `Re tr (H ρ)` of `H = count P` is the mean number of failed checks,
`∑ i, |y.bad i| * prob y.U ρ i`, for every matrix `ρ`. -/
theorem Outcomes.mean (y : Outcomes P) (hh : H = count P) (ρ : Matrix n n ℂ) :
    (toEuclideanLin.symm H * ρ).trace.re =
      ∑ i, (y.bad i).card * prob y.U ρ i :=
  trace_eq y.unit ρ fun i ↦ by rw [LinearEquiv.apply_symm_apply, hh]; exact y.eigen i

/-- The weight in `ρ` of the span of the eigenvectors of `H = count P` with eigenvalue at most `k`
is the sum of the probabilities of the basis vectors that fail at most `k` checks. -/
theorem Outcomes.cutoff (h : Checks P) (y : Outcomes P) (hh : H = count P)
    (ρ : Matrix n n ℂ) (k : ℕ) :
    ((spectralSubspace H (Set.Iic (k : ℝ))).starProjectionMatrix * ρ).trace.re =
      ∑ i with (y.bad i).card ≤ k, prob y.U ρ i := by
  subst H
  simpa only [Set.mem_Iic, Nat.cast_le] using
    spectral y.unit ρ h.symmetric (y.eigen) (Set.Iic (k : ℝ))

end ManyBody.Syndrome

end
