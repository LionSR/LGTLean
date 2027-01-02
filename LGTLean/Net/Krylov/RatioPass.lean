/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.InitialRatio

/-!
# The two outward passes with integer arithmetic

Starting from the fraction `S / M` at a site `j`, multiply successively by the ratios read from a
table of local kernel vectors `T : Tables` and round down after each step, once to the left and once
to the right. After the first step all values are natural numbers. `T.passes` is the list of the
values on one side and `T.side` the array of their integer parts.

If the fractions of the table have the values of real ratios `R : Rates` in all steps up to distance
`w + 1` from `j` (`T.Gives N j w k R`), the values are those of the recursion
`carry (S / R.divisor N j) (R.next j b)` over the reals. Here `carry A r` is the sequence `y 0 = A`,
`y (i+1) = ⌊r i * y i⌋`, and `R.next j b i` is the ratio for the step from distance `i` to `i + 1`.

## Main results

* `ManyBody.FourTerm.Tables.Gives.carry_eq`: the values of the passes.
* `ManyBody.FourTerm.Tables.Gives.side_eq`: their integer parts.
-/

open Finset

section

namespace ManyBody.FourTerm

namespace Tables

open ManyBody.LogConcavity

variable (T : Tables) (N j w k S : ℕ)

/-- The values on the left (`b = true`) or right (`b = false`) of `j`, starting with the one at
`j`. -/
def passes (b : Bool) :=
  (List.range (steps N j w b)).scanl
    (fun v i ↦ (T.step k j b i).advance v) (T.seed N j k S)

/-- The integer parts of the values on one side of `j`. -/
def side (b : Bool) := ((T.passes N j w k S b).map Fraction.whole).toArray

@[simp] theorem passes_length (b : Bool) :
    (T.passes N j w k S b).length = steps N j w b + 1 := by simp [passes]

@[simp] theorem side_size (b : Bool) :
    (T.side N j w k S b).size = steps N j w b + 1 := by simp [side]

variable {T N j w k S} {R : Rates} (h : T.Gives N j w k R)

include h

/-- The values of a pass are those of the recursion `carry` for the real ratios. -/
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

/-- The array contains the integer parts of the values of the recursion `carry` for the real
ratios. -/
theorem Gives.side_eq (S : ℕ) (b : Bool) (i : ℕ) (hi : i ≤ steps N j w b) :
    lookup (T.side N j w k S b) i = ⌊carry (S / R.divisor N j) (R.next j b) i⌋₊ := by
  have ht : i < (T.side N j w k S b).size := by rw [side_size]; omega
  rw [lookup, Array.getElem?_eq_getElem ht, Option.getD_some]
  unfold side at ht ⊢
  rw [List.getElem_toArray, List.getElem_map, Fraction.whole_value, h.carry_eq]

end Tables

end ManyBody.FourTerm

end
