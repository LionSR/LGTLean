/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RankOneDeterminant
import Mathlib.Data.List.Induction
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Evaluating the characteristic polynomial of a rank-one update in one pass

For vectors `d` and `w` over a commutative ring, `ManyBody.secular d w` is the polynomial
`∏ i, (X - d i) - ∑ i, w i ∏_{j ≠ i} (X - d j)`, the characteristic polynomial of `diag d + x yᵀ` if
`w i = x i y i`. Its value at `z` is computed by going once through the list of the indices, with
two numbers `(a, b)` that start as `(1, 0)` and are replaced by

`(a (z - d i), b (z - d i) + a w i)`

at the index `i`. At the end `a = ∏ i, (z - d i)` and `b = ∑ i, w i ∏_{j ≠ i} (z - d j)`, and the
value is `a - b`. No division occurs, so that `z = d i` is allowed.

## Main results

* `ManyBody.secularFold_eq`: the values of `a` and `b` after a list of distinct indices.
* `ManyBody.secularValue_eq`: the value of the polynomial.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

variable {I R : Type*} [CommRing R]

/-- One step: the pair `(a, b)` is replaced by `(a (z - d i), b (z - d i) + a w i)`. -/
def secularStep (d w : I → R) (z : R) (v : R × R) (i : I) : R × R :=
  let x := z - d i
  (v.1 * x, v.2 * x + v.1 * w i)

/-- The difference `a - b` of the two numbers after the steps for all indices in the list `l`. -/
def secularValue (d w : I → R) (z : R) (l : List I) : R :=
  let v := l.foldl (secularStep d w z) (1, 0)
  v.1 - v.2

variable [DecidableEq I]

/-- After the steps for a list of distinct indices, the two numbers are `∏ i, (z - d i)` and
`∑ i, w i ∏_{j ≠ i} (z - d j)`, with products and sums over the indices of the list. -/
theorem secularFold_eq (d w : I → R) (z : R) {l : List I} (h : l.Nodup) :
    l.foldl (secularStep d w z) (1, 0) =
      (∏ i ∈ l.toFinset, (z - d i),
        ∑ i ∈ l.toFinset, w i * ∏ j ∈ l.toFinset.erase i, (z - d j)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp (List.nodup_append_comm.mp h)
    have ha' : a ∉ l.toFinset := by simpa
    have hs : (l ++ [a]).toFinset = insert a l.toFinset := by ext; simp
    rw [hs, List.foldl_append, ih hl, List.foldl_cons, List.foldl_nil, prod_insert ha',
      sum_insert ha', erase_insert ha', secularStep]
    refine Prod.ext (mul_comm _ _) ?_
    simp only [sum_mul]
    rw [add_comm, mul_comm _ (w a)]
    congr 1
    refine sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := fun he ↦ ha' (he.symm ▸ hi)
    rw [erase_insert_of_ne hai, prod_insert (fun h ↦ ha' (mem_of_mem_erase h))]
    ring

/-- **One pass through all indices computes the value of `secular d w` at `z`**, for every `z` and
for `d i` that need not be distinct. -/
theorem secularValue_eq [Fintype I] (d w : I → R) (z : R) {l : List I} (h : l.Nodup)
    (hall : ∀ i, i ∈ l) : secularValue d w z l = (secular d w).eval z := by
  have h₁ : l.toFinset = univ := by ext; simp [hall]
  simp only [secularValue, secularFold_eq d w z h, h₁, secular, eval_sub, eval_prod, eval_finsetSum,
    eval_mul, eval_C, eval_X]

end ManyBody

end
