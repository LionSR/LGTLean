/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.CutTable

/-!
# The four-term kernel vector under ring homomorphisms

Let `f : R →+* S` be a homomorphism of commutative rings, and let `w` and `v` be the coefficients
of four-term systems over `R` and `S` with `f (w i) = v i` for the rows `i < N`. Then `f` maps the
numbers carried in the two passes over the rows (`left`, `right`), the kernel vector
`coefficient w N` and the array `table w N` of its coordinates to those of `v`. Nothing is assumed
about the rows `i ≥ N`, which do not enter. This is used to compute with integers and to interpret
the result over the reals.

## Main results

* `ManyBody.FourTerm.map_coefficient`, `ManyBody.FourTerm.map_table`.
-/

open Finset

section

namespace ManyBody.FourTerm

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)

/-- The image of the coefficients of a row under a ring homomorphism. -/
def Row.map (u : Row R) : Row S := ⟨f u.a, f u.b, f u.c, f u.d⟩

/-- The image of the three numbers of a pass under a ring homomorphism. -/
def Front.map (v : Front R) : Front S := ⟨f v.p, f v.q, f v.r⟩

theorem Row.map_step (u : Row R) (v : Front R) :
    (u.step v).map f = (u.map f).step (v.map f) := by
  simp [step, map, Front.map]

variable {N : ℕ} {w : ℕ → Row R} {v : ℕ → Row S}

/-- The pass from the left commutes with a ring homomorphism. -/
theorem map_left (h : ∀ i, i < N → (w i).map f = v i) {j : ℕ} (hj : j ≤ N) :
    (left w j).map f = left v j := by
  induction j with
  | zero => simp [left, Front.map]
  | succ j ih => rw [left, left, Row.map_step, h _ hj, ih (by omega)]

/-- The kernel vector commutes with a ring homomorphism. -/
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

/-- The entries of the array `table w N` are mapped to the coordinates of the kernel vector over
`S`. -/
theorem map_table (h : ∀ i, i < N → (w i).map f = v i) {j : ℕ} (hj : j ≤ N) :
    f (lookup (table w N) j) = coefficient v N j := by
  rw [lookup_table _ _ hj]
  exact map_coefficient f h hj

end ManyBody.FourTerm

end
