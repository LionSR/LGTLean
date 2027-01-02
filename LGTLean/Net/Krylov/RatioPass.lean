/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.InitialRatio

/-!
# Linear scans of the ratio tables

Each transition is one exact multiply-and-floor. Once a
fraction has been consumed, all further carries on this side
are natural numbers with denominator one.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

namespace Tables

open ManyBody.LogConcavity

variable (T : Tables) (N j w k S : ℕ)

def passes (b : Bool) :=
  (List.range (steps N j w b)).scanl
    (fun v i ↦ (T.step k j b i).advance v) (T.seed N j k S)

def side (b : Bool) := ((T.passes N j w k S b).map Fraction.whole).toArray

@[simp] theorem passes_length (b : Bool) :
    (T.passes N j w k S b).length = steps N j w b + 1 := by simp [passes]

@[simp] theorem side_size (b : Bool) :
    (T.side N j w k S b).size = steps N j w b + 1 := by simp [side]

variable {T N j w k S} {R : Rates} (h : T.Gives N j w k R)

include h

theorem Gives.carry_eq (S : ℕ) (b : Bool) (i : ℕ)
    (hi : i < (T.passes N j w k S b).length) :
    (T.passes N j w k S b)[i].value = carry (S / R.divisor N j) (R.next j b) i := by
  induction i with
  | zero =>
    simp [passes, carry, h.seed]
  | succ i ih =>
    have ht : i < steps N j w b := by simpa using hi
    specialize ih (by omega)
    unfold passes at hi ih ⊢
    rw [List.getElem_succ_scanl, List.getElem_range, Fraction.advance_value, h b i ht, ih, carry]

theorem Gives.side_eq (S : ℕ) (b : Bool) (i : ℕ) (hi : i ≤ steps N j w b) :
    lookup (T.side N j w k S b) i = ⌊carry (S / R.divisor N j) (R.next j b) i⌋₊ := by
  have ht : i < (T.side N j w k S b).size := by rw [side_size]; omega
  rw [lookup, Array.getElem?_eq_getElem ht, Option.getD_some]
  unfold side at ht ⊢
  rw [List.getElem_toArray, List.getElem_map, Fraction.whole_value, h.carry_eq]

end Tables

end ManyBody.FourTerm

end
