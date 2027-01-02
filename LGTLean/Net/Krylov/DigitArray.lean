/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioPass

/-!
# Assembling the integer approximation in one array

The integer approximation of a positive sequence on `0, …, N` is computed outwards from a site `j`,
in a pass to the left and one to the right, using ratios from a table of local kernel vectors
`T : Tables`. `T.emit N j w k S` joins the results into one array for the sites within distance
`w + 1` of `j`. The array has at most `min (N + 1) (2 w + 3)` entries; no array of length `N` is
formed.

If the table gives the real ratios `R : Rates` (`T.Gives N j w k R`), the entries are the numbers
`R.digits N j S i`, that is, the integer parts of the values obtained from `S / R.divisor N j` at
`j` by multiplication with the ratios `R` and rounding down after each step.

## Main definitions

* `ManyBody.FourTerm.DigitArray`: natural numbers on an interval of sites, extended by zero.
* `ManyBody.FourTerm.Tables.emit`: the array of the results.

## Main results

* `ManyBody.FourTerm.Tables.emit_bound`: its size.
* `ManyBody.FourTerm.Tables.Gives.emit`: its entries.
-/

open Finset

section

namespace ManyBody.FourTerm

/-- Natural numbers on an interval of sites, given by the first site and an array of values. -/
structure DigitArray where
  /-- The first site of the interval. -/
  first : ℕ
  /-- The values at consecutive sites. -/
  values : Array ℕ
deriving Repr

/-- The value at the site `i`, which is zero outside the interval. -/
def DigitArray.atSite (A : DigitArray) (i : ℕ) :=
  if A.first ≤ i then lookup A.values (i - A.first) else 0

namespace Tables

open ManyBody.LogConcavity

variable (T : Tables) (N j w k S : ℕ)

/-- The results of the two passes at the sites of `0, …, N` within distance `w + 1` of `j`. -/
def emit :=
  let l := T.side N j w k S true
  let r := T.side N j w k S false
  let a := j - (w + 1)
  let m := min N (j + (w + 1)) + 1 - a
  let v := Array.ofFn fun u : Fin m ↦
    let i := a + u.val
    if i < j then lookup l (j - i) else lookup r (i - j)
  (⟨a, v⟩ : DigitArray)

/-- The number of sites of `0, …, N` within distance `w + 1` of `j`, for `j - (w + 1) ≤ N`. -/
theorem emit_size :
    (T.emit N j w k S).values.size = min N (j + (w + 1)) + 1 - (j - (w + 1)) :=
  Array.size_ofFn

/-- The array has at most `min (N + 1) (2 w + 3)` entries. -/
theorem emit_bound :
    (T.emit N j w k S).values.size ≤ min (N + 1) (2 * w + 3) := by
  rw [emit_size]
  omega

/-- At a site of the window, the array contains the result of the pass on the corresponding side. -/
theorem emit_at (i : ℕ) (hl : j ≤ i + (w + 1)) (hr : i ≤ j + (w + 1)) (hi : i ≤ N) :
    (T.emit N j w k S).atSite i =
      if i < j then lookup (T.side N j w k S true) (j - i)
      else lookup (T.side N j w k S false) (i - j) := by
  have hh : (T.emit N j w k S).first = j - (w + 1) := rfl
  have ht : i - (j - (w + 1)) < (T.emit N j w k S).values.size := by rw [emit_size]; omega
  rw [DigitArray.atSite, hh, ite_eq_left (by omega), lookup, Array.getElem?_eq_getElem ht,
    Option.getD_some]
  dsimp only [emit] at ht ⊢
  rw [Array.getElem_ofFn]
  dsimp only
  rw [Nat.add_sub_of_le (by omega : j - (w + 1) ≤ i)]

/-- The value at a site outside the window is zero. -/
theorem emit_out {i : Fin (N + 1)} (hi : i ∉ window N j (w + 1)) :
    (T.emit N j w k S).atSite i = 0 := by
  have hh : (T.emit N j w k S).first = j - (w + 1) := rfl
  rw [DigitArray.atSite, hh]
  rw [mem_window] at hi
  split
  · have ht : (T.emit N j w k S).values.size ≤ i.val - (j - (w + 1)) := by rw [emit_size]; omega
    rw [lookup, Array.getElem?_eq_none ht]
    rfl
  · rfl

variable {T N j w k S} {R : Rates} (h : T.Gives N j w k R)

include h

/-- If the table gives the ratios `R`, the value at a site `i` of the window is
`R.digits N j S i`. -/
theorem Gives.emit (S : ℕ) {i : Fin (N + 1)} (hi : i ∈ window N j (w + 1)) :
    (T.emit N j w k S).atSite i = R.digits N j S i := by
  obtain ⟨hr, hl⟩ := mem_window.mp hi
  rw [emit_at _ _ _ _ _ _ _ hl hr (by omega), Rates.digits]
  dsimp only
  split
  next ht =>
    simp only [decide_eq_true ht, ↓reduceIte]
    exact h.side_eq S true _ (by simp [steps, Rates.length]; omega)
  next ht =>
    simp only [decide_eq_false ht, Bool.false_eq_true, ↓reduceIte]
    exact h.side_eq S false _ (by simp [steps, Rates.length]; omega)

end Tables

end ManyBody.FourTerm

end
