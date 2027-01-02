/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.CutTable

/-!
# Transport of kernel tables along ring homomorphisms

Only the rows actually read have to agree. In particular
the formulas for the extra rows need never be specified.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

def Row.map (u : Row R) : Row S := ⟨f u.a, f u.b, f u.c, f u.d⟩

def Front.map (v : Front R) : Front S := ⟨f v.p, f v.q, f v.r⟩

theorem Row.map_step (u : Row R) (v : Front R) :
    (u.step v).map f = (u.map f).step (v.map f) := by
  simp [step, map, Front.map]

variable {N : ℕ} {w : ℕ → Row R} {v : ℕ → Row S}

theorem map_left (h : ∀ i, i < N → (w i).map f = v i) {j : ℕ} (hj : j ≤ N) :
    (left w j).map f = left v j := by
  induction j with
  | zero => simp [left, Front.map]
  | succ j ih => rw [left, left, Row.map_step, h _ hj, ih (by omega)]

theorem map_coefficient (h : ∀ i, i < N → (w i).map f = v i) {j : ℕ} (hj : j ≤ N) :
    f (coefficient w N j) = coefficient v N j := by
  have hh : ∀ i, i < N → (reverse w N i).map f = reverse v N i := by
    intro i hi
    rw [reverse, reverse, ← h _ (by omega)]
    rfl
  have hu := map_left f h hj
  have hv := map_left f hh (Nat.sub_le N j)
  rw [coefficient, coefficient, right, right, ← hu, ← hv]
  simp [cut, Front.map]

theorem map_table (h : ∀ i, i < N → (w i).map f = v i) {j : ℕ} (hj : j ≤ N) :
    f (lookup (table w N) j) = coefficient v N j := by
  rw [lookup_table _ _ hj]
  exact map_coefficient f h hj

end ManyBody.FourTerm

end
