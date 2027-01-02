/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairNorm

/-!
# A Poincaré inequality on the pairs of a finite set

Let `I` be a finite linearly ordered set with `n` elements. The unordered pairs of distinct
elements, the edges of the complete graph on `I`, are represented by `ManyBody.PairIndex I`, the
pairs `(i, j)` with `i < j`. Let `B` be the unsigned incidence matrix of the complete graph,
`B q i = 1` if `i ∈ q` and `0` otherwise (`ManyBody.pairIncidence`). For a function `v` on the
edges, `‖v‖²` is `ManyBody.normSqSum v` and `∑_{p,q} |v p - v q|²` is `ManyBody.spreadSq v`.

The constant function is an eigenvector of `B Bᴴ` with the eigenvalue `2 (n - 1)`. On the functions
with sum zero the quadratic form of `B Bᴴ` is at most `n - 2`, and this is attained for `n ≥ 3`.
Together, with `N = n (n - 1) / 2` edges,

`n ∑_{p,q} |v p - v q|² ≤ 2 N (2 (n - 1) ‖v‖² - ‖Bᴴ v‖²)`.

The proof of the bound `n - 2` passes from `B Bᴴ` to the `n × n` matrix `Bᴴ B`, which is a multiple
of the identity plus a matrix of rank one (`ManyBody.pairFactor_gram`).

## Main results

* `ManyBody.pairIncidence_top`: the eigenvalue `2 (n - 1)` of the constant function.
* `ManyBody.pairIncidence_gap`, `ManyBody.pairIncidence_gap_attained`: the bound `n - 2` on the
  functions with sum zero, and its optimality.
* `ManyBody.pairIncidence_spread`: the Poincaré inequality.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- The unsigned incidence matrix of the complete graph on `I`: the entry at the edge `q` and the
vertex `i` is `1` if `i ∈ q` and `0` otherwise. -/
def pairIncidence (I : Type*) [LinearOrder I] : Matrix (PairIndex I) I ℂ :=
  pairFactor 1 fun _ ↦ 1

/-- Every edge has two ends: `B 1 = 2`. -/
theorem pairIncidence_rows :
    pairIncidence I *ᵥ (fun _ ↦ (1 : ℂ)) = fun _ ↦ 2 := by
  ext q : 1
  simp [mulVec, dotProduct, pairIncidence, pairFactor, sum_add_distrib, one_add_one_eq_two]

/-- Every vertex belongs to `n - 1` edges: `Bᴴ 1 = n - 1`. -/
theorem pairIncidence_cols [Nonempty I] :
    (pairIncidence I)ᴴ *ᵥ (fun _ ↦ (1 : ℂ)) =
      fun _ ↦ ((Fintype.card I : ℂ) - 1) := by
  ext i : 1
  have h (q : PairIndex I) : (pairIncidence I)ᴴ i q * 1 =
      if i = q.val.1 ∨ i = q.val.2 then (1 : ℂ) else 0 := by
    by_cases h : i = q.val.1
    · simp [h, pairIncidence, pairFactor, q.property.ne]
    · simp [h, pairIncidence, pairFactor]
  simp only [mulVec, dotProduct, h, ← sum_filter]
  have hc := sum_incident_pairs i (fun _ ↦ (1 : ℂ))
  simpa [card_erase_of_mem, Nat.cast_sub (Fintype.card_pos (α := I))] using hc

/-- The constant function is an eigenvector of `B Bᴴ` with the eigenvalue `2 (n - 1)`. -/
theorem pairIncidence_top [Nonempty I] :
    (pairIncidence I * (pairIncidence I)ᴴ) *ᵥ (fun _ ↦ (1 : ℂ)) =
      ((2 * (Fintype.card I - 1) : ℝ) : ℂ) • (fun _ ↦ (1 : ℂ)) := by
  rw [← mulVec_mulVec, pairIncidence_cols]
  have h : (fun _ : I ↦ (Fintype.card I : ℂ) - 1) =
      ((Fintype.card I : ℂ) - 1) • (fun _ ↦ (1 : ℂ)) := by ext; simp
  rw [h, mulVec_smul, pairIncidence_rows]
  ext i : 1
  simp [mul_comm]

/-- If `∑ q, v q = 0` and `n ≥ 2`, then `‖Bᴴ v‖² ≤ (n - 2) ‖v‖²`. -/
theorem pairIncidence_gap (h : 2 ≤ Fintype.card I) {v : PairIndex I → ℂ}
    (hv : ∑ q, v q = 0) : normSqSum ((pairIncidence I)ᴴ *ᵥ v) ≤
      (Fintype.card I - 2 : ℝ) * normSqSum v := by
  have hn : 2 ≤ (Fintype.card I : ℝ) := by exact_mod_cast h
  let w := (pairIncidence I)ᴴ *ᵥ v
  have hw : star (fun _ : I ↦ (1 : ℂ)) ⬝ᵥ w = 0 := by
    rw [show w = _ from rfl, dotProduct_mulVec, vecMul_conjTranspose,
      star_star, pairIncidence_rows]
    simp [dotProduct, ← mul_sum, hv]
  refine normSqSum_adjoint_le (sub_nonneg.mpr hn) ?_
  change normSqSum (pairFactor 1 (fun _ : I ↦ 1) *ᵥ w) ≤ _ * normSqSum w
  rw [pairFactor_normSqSum, hw]
  simp [normSqSum, sub_mul]

/-- **The Poincaré inequality on the edges of the complete graph**: for `n ≥ 2` and with `N` the
number of edges, `n ∑_{p,q} |v p - v q|² ≤ 2 N (2 (n - 1) ‖v‖² - ‖Bᴴ v‖²)`. -/
theorem pairIncidence_spread (h : 2 ≤ Fintype.card I) (v : PairIndex I → ℂ) :
    Fintype.card I * spreadSq v ≤ 2 * Fintype.card (PairIndex I) *
      (2 * (Fintype.card I - 1 : ℝ) * normSqSum v - normSqSum ((pairIncidence I)ᴴ *ᵥ v)) := by
  have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  let A : Matrix (PairIndex I) (PairIndex I) ℂ :=
    ((2 * (Fintype.card I - 1) : ℝ) : ℂ) • 1 - pairIncidence I * (pairIncidence I)ᴴ
  have hA : A.IsHermitian := by change Aᴴ = A; simp [A]
  have hone : A *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
    rw [show A = _ from rfl, sub_mulVec, smul_mulVec, one_mulVec, pairIncidence_top, sub_self]
  have hf (w) : formRe A w =
      2 * (Fintype.card I - 1 : ℝ) * normSqSum w - normSqSum ((pairIncidence I)ᴴ *ᵥ w) := by
    rw [show A = _ from rfl, formRe_sub, formRe_scalar, formRe_gram]
  rw [← hf]
  refine spreadSq_le_of_zero_mode hA hone (fun w hw ↦ ?_) v
  rw [hf]
  linarith [pairIncidence_gap h hw]

/-- For `n ≥ 3` there is a nonzero `v` with sum zero and `‖Bᴴ v‖² = (n - 2) ‖v‖²`, so that the
constant in `ManyBody.pairIncidence_gap` is optimal. -/
theorem pairIncidence_gap_attained (h : 3 ≤ Fintype.card I) :
    ∃ v : PairIndex I → ℂ, v ≠ 0 ∧ ∑ q, v q = 0 ∧
      normSqSum ((pairIncidence I)ᴴ *ᵥ v) = (Fintype.card I - 2 : ℝ) * normSqSum v := by
  have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne I
  let u := fun k : I ↦ (if k = i then (1 : ℂ) else 0) - (if k = j then 1 else 0)
  have hu : ∑ k, u k = 0 := by simp [u, sum_sub_distrib]
  have hne : u ≠ 0 := fun e ↦ by simpa [u, hij] using congrFun e i
  let v := pairIncidence I *ᵥ u
  have he : (pairIncidence I)ᴴ *ᵥ v = ((Fintype.card I - 2 : ℝ) : ℂ) • u := by
    unfold v
    rw [mulVec_mulVec, pairIncidence, pairFactor_gram (Or.inl rfl), add_mulVec, vecMulVec_mulVec]
    ext k : 1
    simp [normSqSum, dotProduct, hu, one_add_one_eq_two]
  refine ⟨v, ?_, ?_, ?_⟩
  · have hp : 2 < (Fintype.card I : ℝ) := by exact_mod_cast h
    intro hv
    rw [hv, mulVec_zero] at he
    exact smul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_pos.mpr hp).ne') hne he.symm
  · have hc := congrArg (fun z ↦ star z ⬝ᵥ u) (pairIncidence_cols (I := I))
    simp only [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec] at hc
    simpa [dotProduct, ← mul_sum, hu, ← show v = pairIncidence I *ᵥ u from rfl] using hc
  · rw [← formRe_gram, formRe, ← mulVec_mulVec, he, mulVec_smul, dotProduct_smul,
      smul_eq_mul]
    change (((Fintype.card I - 2 : ℝ) : ℂ) * (star v ⬝ᵥ v)).re = _
    rw [normSqSum_eq, ← Complex.ofReal_mul, Complex.ofReal_re]

end ManyBody

end
