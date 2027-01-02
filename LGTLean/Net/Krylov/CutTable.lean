/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.FourTerms

/-!
# The kernel vector of a four-term system as an array

The kernel vector `coefficient w N` of the system
`a i z (i-1) + b i z i = c i z (i+1) + d i z (i+2)`, `0 ≤ i < N`, combines at each position the
results of a pass over the rows from the left and of one from the right (`left`, `right`). Here
each pass is executed once, its successive results are stored in a list (`fronts`), and the two
lists are combined position by position into an array `table w N` of size `N + 1`. The theorem
`table_get` identifies the entries of this array with the coordinates `coefficient w N i`.
-/

open Finset

section

namespace ManyBody.FourTerm

variable {R : Type*} [CommRing R] (w : ℕ → Row R) (N : ℕ)

/-- The list of the results of the pass from the left after `0, 1, …, N` rows. -/
def fronts := (List.range N).scanl (fun v i ↦ (w i).step v) (⟨1, 0, 0⟩ : Front R)

@[simp] theorem length_fronts : (fronts w N).length = N + 1 := by simp [fronts]

/-- The `i`th element of the list is `left w i`. -/
theorem fronts_get (i : ℕ) (hi : i < (fronts w N).length) :
    (fronts w N)[i] = left w i := by
  induction i with
  | zero => simp [fronts, left]
  | succ i ih =>
    unfold fronts at hi ⊢
    rw [List.getElem_succ_scanl, List.getElem_range, left]
    exact congrArg (w i).step (ih (by unfold fronts; omega))

/-- The array of the `N + 1` coordinates of the kernel vector, computed by one pass from each
side. -/
def table := (List.zipWith cut (fronts w N) (fronts (reverse w N) N).reverse).toArray

@[simp] theorem table_size : (table w N).size = N + 1 := by simp [table]

/-- The `i`th entry of the array is the coordinate `coefficient w N i`. -/
theorem table_get (i : ℕ) (hi : i < (table w N).size) :
    (table w N)[i] = coefficient w N i := by
  unfold table at hi ⊢
  rw [List.getElem_toArray, List.getElem_zipWith, List.getElem_reverse,
    fronts_get, fronts_get]
  simp [coefficient, right]

/-- The `i`th entry of an array, or zero if the array is shorter. -/
def lookup {T : Type*} [Zero T] (v : Array T) (i : ℕ) := v[i]?.getD 0

/-- For `i ≤ N`, reading the array at `i` gives `coefficient w N i`. -/
theorem lookup_table {i : ℕ} (hi : i ≤ N) : lookup (table w N) i = coefficient w N i := by
  have h : i < (table w N).size := by rw [table_size]; omega
  rw [lookup, Array.getElem?_eq_getElem h, Option.getD_some, table_get]

end ManyBody.FourTerm

end
