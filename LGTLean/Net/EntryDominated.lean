/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix

/-!
# Matrices dominated in every entry, and time slices

A complex matrix `A` is *dominated* by `B` if `|A_{ij}| ≤ B_{ij}` for all entries
(`LGT.EntryDominated`); the entries of `B` are then real and nonnegative. Sums, products and limits
preserve this relation, and it bounds the trace.

**Time slices** (`LGT.EntryDominated.slices`). Let `P_{ab}`, `a, b ∈ K`, and `P₀` commute with `S`,
`Σ_c P_{ac} P_{cb} = P_{ab}` and `P₀ P₀ = P₀`. If `S P_{ab}` is dominated by `ε S P₀` for all `a`
and `b`, then `S^{m+1} P_{ab}` is dominated by `|K|^m ε^{m+1} S^{m+1} P₀`.

This is the finite-dimensional form of `LGTLean/Reduction/DominatedSlices.lean`, which treats
operators on `L²`; for matrices no measure is needed. This file mentions no gauge theory; it belongs
in QICLean.
-/

open Matrix Finset Filter
open scoped ComplexOrder Topology

noncomputable section

namespace LGT

variable {Y : Type*}

/-- **Domination in every entry**: `|A_{ij}| ≤ B_{ij}`. -/
def EntryDominated (A B : Matrix Y Y ℂ) : Prop := ∀ i j, ((‖A i j‖ : ℝ) : ℂ) ≤ B i j

namespace EntryDominated

variable {A A' B B' : Matrix Y Y ℂ}

theorem nonneg (h : EntryDominated A B) (i j : Y) : 0 ≤ B i j :=
  (Complex.zero_le_real.2 (norm_nonneg _)).trans (h i j)

theorem of_nonneg (h : ∀ i j, 0 ≤ B i j) : EntryDominated B B := fun i j ↦ by
  exact (Complex.eq_coe_norm_of_nonneg (h i j)).ge

theorem mul [Fintype Y] (h : EntryDominated A B) (h' : EntryDominated A' B') :
    EntryDominated (A * A') (B * B') := fun i j ↦ by
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ((‖∑ k, A i k * A' k j‖ : ℝ) : ℂ) ≤ ((∑ k, ‖A i k‖ * ‖A' k j‖ : ℝ) : ℂ) := by
    refine Complex.real_le_real.2 ((norm_sum_le _ _).trans (le_of_eq ?_))
    exact sum_congr rfl fun k _ ↦ norm_mul _ _
  refine h1.trans ?_
  push_cast
  exact sum_le_sum fun k _ ↦ mul_le_mul (h i k) (h' k j)
    (Complex.zero_le_real.2 (norm_nonneg _)) (h.nonneg i k)

theorem sum {K : Type*} (s : Finset K) {A B : K → Matrix Y Y ℂ}
    (h : ∀ k ∈ s, EntryDominated (A k) (B k)) :
    EntryDominated (∑ k ∈ s, A k) (∑ k ∈ s, B k) := fun i j ↦ by
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine (Complex.real_le_real.2 (norm_sum_le _ _)).trans ?_
  push_cast
  exact sum_le_sum fun k hk ↦ h k hk i j

/-- **Domination of traces.** -/
theorem norm_trace_le [Fintype Y] (h : EntryDominated A B) : ‖A.trace‖ ≤ B.trace.re := by
  have h1 : ((‖A.trace‖ : ℝ) : ℂ) ≤ B.trace := by
    refine (Complex.real_le_real.2 (norm_sum_le _ _)).trans ?_
    push_cast
    exact sum_le_sum fun i _ ↦ h i i
  simpa using (Complex.le_def.1 h1).1

/-- **Time slices.** -/
theorem slices [Fintype Y] [DecidableEq Y] {K : Type*} [Fintype K] {S : Matrix Y Y ℂ}
    {P : K → K → Matrix Y Y ℂ} {P₀ : Matrix Y Y ℂ} (hP : ∀ a b, ∑ c, P a c * P c b = P a b)
    (hP₀ : P₀ * P₀ = P₀) (hPS : ∀ a b, P a b * S = S * P a b) (hP₀S : P₀ * S = S * P₀) {ε : ℝ}
    (h : ∀ a b, EntryDominated (S * P a b) ((ε : ℂ) • (S * P₀))) (m : ℕ) (a b : K) :
    EntryDominated (S ^ (m + 1) * P a b)
      ((((Fintype.card K : ℝ) ^ m * ε ^ (m + 1) : ℝ) : ℂ) • (S ^ (m + 1) * P₀)) := by
  induction m generalizing a b with
  | zero => simpa using h a b
  | succ m ih =>
    have hc : ∀ (Q : Matrix Y Y ℂ), Q * S = S * Q → Q * S ^ (m + 1) = S ^ (m + 1) * Q :=
      fun Q hQ ↦ (Commute.pow_right (show Commute Q S from hQ) (m + 1)).eq
    have e2 : S ^ (m + 1 + 1) * P a b = ∑ c, (S * P a c) * (S ^ (m + 1) * P c b) := by
      rw [pow_succ']
      conv_lhs => rw [← hP a b, Matrix.mul_sum]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (P a c), hc _ (hPS a c),
        Matrix.mul_assoc]
    have e3 : ((((Fintype.card K : ℝ) ^ (m + 1) * ε ^ (m + 1 + 1) : ℝ) : ℂ)) •
        (S ^ (m + 1 + 1) * P₀) = ∑ _c : K, ((ε : ℂ) • (S * P₀)) *
          ((((Fintype.card K : ℝ) ^ m * ε ^ (m + 1) : ℝ) : ℂ) • (S ^ (m + 1) * P₀)) := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_mul_smul_comm,
        smul_smul]
      congr 1
      · push_cast
        ring
      · rw [pow_succ', Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P₀, hc _ hP₀S,
          Matrix.mul_assoc, hP₀]
    rw [e2, e3]
    exact sum _ fun c _ ↦ (h a c).mul (ih c b)

end EntryDominated

end LGT

end
