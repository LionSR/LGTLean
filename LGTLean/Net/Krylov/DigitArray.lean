/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioPass

/-!
# Assembling the output window

The left and right scans run only to the requested endpoints.
No array indexed by the full length of the chain is created.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

/-- An interval of magnitudes with zero extension. -/
structure DigitArray where
  first : ℕ
  values : Array ℕ
deriving Repr

def DigitArray.atSite (A : DigitArray) (i : ℕ) :=
  if A.first ≤ i then lookup A.values (i - A.first) else 0

namespace Tables

open ManyBody.LogConcavity

variable (T : Tables) (N j w k S : ℕ)

def emit :=
  let l := T.side N j w k S true
  let r := T.side N j w k S false
  let a := j - (w + 1)
  let m := min N (j + (w + 1)) + 1 - a
  let v := Array.ofFn fun u : Fin m ↦
    let i := a + u.val
    if i < j then lookup l (j - i) else lookup r (i - j)
  (⟨a, v⟩ : DigitArray)

theorem emit_size :
    (T.emit N j w k S).values.size = min N (j + (w + 1)) + 1 - (j - (w + 1)) :=
  Array.size_ofFn

theorem emit_bound :
    (T.emit N j w k S).values.size ≤ min (N + 1) (2 * w + 3) := by
  rw [emit_size]
  omega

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
