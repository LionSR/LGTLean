/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Syndrome.Energy
import LGTLean.Net.Syndrome.Laplace

/-!
# Disjoint groups of checks and the number of failed checks

Let `P q`, `q : ι`, be commuting orthogonal projections (`Checks P`), and let `D j`, for `j` in a
finite type `J`, be finite sets of checks, here called patches. For a set `B` of failed checks,
`passed D B` is the set of the patches that contain no failed check. If the patches are pairwise
disjoint, then distinct failed patches contain distinct failed checks, so

    |passed D B| + |B| ≥ |J|.

Checks that belong to no patch are allowed.

Let `y : Outcomes P` be an orthonormal basis of common eigenvectors, with `y.bad i` the set of the
checks failed by the `i`-th vector, and let `ρ` be a density matrix. Suppose that for every set
`T` of patches the probability in `ρ` of the subspace on which all checks in `⋃_{j ∈ T} D j` are
satisfied is at most `a ^ |T|`. Then the distribution of the basis vectors in `ρ` and the sets of
passed patches satisfy the hypothesis `Law` on joint successes, from which mean and tail bounds
follow.

## Main definitions

* `ManyBody.Syndrome.passed`: the patches without a failed check.

## Main results

* `ManyBody.Syndrome.pays`: the counting inequality.
* `ManyBody.Syndrome.Outcomes.law`: bounds on the weights of subspaces give `Law`.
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

/-- The indices `j` for which the set of checks `D j` is disjoint from the set `B` of failed
checks. -/
def passed (D : J → Finset ι) (B : Finset ι) :=
  univ.filter fun j ↦ Disjoint (D j) B

omit [DecidableEq J] in
/-- All sets `D j` with `j ∈ T` are disjoint from `B` exactly when their union is. -/
theorem passed_iff {T : Finset J} {B : Finset ι} :
    T ⊆ passed D B ↔ Disjoint (T.biUnion D) B := by
  rw [disjoint_biUnion_left]
  exact ⟨fun h j hj ↦ (mem_filter.1 (h hj)).2,
    fun h j hj ↦ mem_filter.2 ⟨mem_univ _, h j hj⟩⟩

omit [DecidableEq J] in
/-- If the finite sets `D j` are pairwise disjoint, then for every finite set `B` the number of
the `D j` disjoint from `B` plus the cardinality of `B` is at least the number of sets `D j`. -/
theorem pays (hd : ∀ i j, i ≠ j → Disjoint (D i) (D j)) (B : Finset ι) :
    (passed D B).card + B.card ≥ Fintype.card J := by
  let R := univ.filter fun j ↦ ¬Disjoint (D j) B
  have hc : (passed D B).card + R.card = Fintype.card J :=
    (card_filter_add_card_filter_not (s := univ) _).trans card_univ
  let C (j : J) := D j ∩ B
  have hi : R.biUnion C ⊆ B := by
    intro i h
    obtain ⟨j, _, hj⟩ := mem_biUnion.1 h
    exact (mem_inter.1 hj).2
  have ht := card_le_card hi
  rw [card_biUnion (fun i _ j _ hij ↦ (hd i j hij).mono
    inter_subset_left inter_subset_left)] at ht
  have hh : R.card ≤ ∑ j ∈ R, (C j).card := by
    calc
      _ = ∑ _j ∈ R, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        obtain ⟨i, hi, hb⟩ := not_disjoint_iff.1 (mem_filter.1 hj).2
        exact card_pos.2 ⟨i, mem_inter.2 ⟨hi, hb⟩⟩
  exact hc.symm.le.trans (Nat.add_le_add_left (hh.trans ht) _)

open scoped ComplexOrder in
/-- Let `ρ` be a density matrix, and suppose that for every set `T` of patches the subspace on
which all checks in `⋃_{j ∈ T} D j` are satisfied has weight at most `a ^ |T|` in `ρ`. Then the
probabilities of the vectors of a common eigenbasis, with the sets of patches in which the vector
fails no check, satisfy `Law` with the constant `a`. The patches need not be disjoint. -/
theorem Outcomes.law (y : Outcomes P) (h : Checks P) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hc : ∀ T : Finset J, ((clean P (T.biUnion D)).starProjectionMatrix * ρ).trace.re ≤
      a ^ T.card) :
    Law (prob y.U ρ) (fun i ↦ passed D (y.bad i)) a := by
  refine ⟨prob_nonneg hρ _, prob_total y.unit ht, fun T ↦ ?_⟩
  simpa only [passed_iff, y.clean_weight h] using hc T

end ManyBody.Syndrome

end
