/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.FourTerms

/-!
# Executing the two sweeps once

Store the successive fronts in order and zip the two lists
at their common cuts. Each output entry uses one cut.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

variable {R : Type*} [CommRing R] (w : ℕ → Row R) (N : ℕ)

/-- One forward pass over the N rows. -/
def fronts := (List.range N).scanl (fun v i ↦ (w i).step v) (⟨1, 0, 0⟩ : Front R)

@[simp] theorem length_fronts : (fronts w N).length = N + 1 := by simp [fronts]

theorem fronts_get (i : ℕ) (hi : i < (fronts w N).length) :
    (fronts w N)[i] = left w i := by
  induction i with
  | zero => simp [fronts, left]
  | succ i ih =>
    unfold fronts at hi ⊢
    rw [List.getElem_succ_scanl, List.getElem_range, left]
    exact congrArg (w i).step (ih (by unfold fronts; omega))

/-- All N+1 kernel coefficients in order. -/
def table := (List.zipWith cut (fronts w N) (fronts (reverse w N) N).reverse).toArray

@[simp] theorem table_size : (table w N).size = N + 1 := by simp [table]

theorem table_get (i : ℕ) (hi : i < (table w N).size) :
    (table w N)[i] = coefficient w N i := by
  unfold table at hi ⊢
  rw [List.getElem_toArray, List.getElem_zipWith, List.getElem_reverse,
    fronts_get, fronts_get]
  simp [coefficient, right]

def lookup {T : Type*} [Zero T] (v : Array T) (i : ℕ) := v[i]?.getD 0

theorem lookup_table {i : ℕ} (hi : i ≤ N) : lookup (table w N) i = coefficient w N i := by
  have h : i < (table w N).size := by rw [table_size]; omega
  rw [lookup, Array.getElem?_eq_getElem h, Option.getD_some, table_get]

end ManyBody.FourTerm

end
