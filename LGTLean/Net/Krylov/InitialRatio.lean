/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioTable

/-!
# The starting value of the integer computation

Natural numbers approximating a positive sequence `x 0, …, x N` are computed outwards from a site
`j`, by repeated multiplication with approximate ratios and rounding down. To keep them at most `S`,
the starting value is `S / M`, where `M` is the largest of `1` and the ratios of the first step to
the left and to the right. This file reads the ratios from a table of local kernel vectors
`T : Tables` and computes `S / M` as a fraction.

`T.Gives N j w k R` says that the fractions in the table have the values of the real ratios
`R : Rates` in all steps up to distance `w + 1` from `j`. In this case the starting value is
`S / R.divisor N j`. For the table of an integer system with the coefficients of `D : RatioData n`
and a site `j ≤ n + 1`, the condition holds with `N = n + 1` and `R = D.rates k`.

## Main results

* `ManyBody.FourTerm.Tables.Gives.seed`: the value of the starting fraction.
* `ManyBody.FourTerm.IntegerChain.Models.gives`: the condition for the table of an integer system.
-/

open Finset

section

namespace ManyBody.FourTerm

namespace Tables

open ManyBody.LogConcavity

variable (T : Tables) (N j w k S : ℕ)

/-- The number of steps from `j` to the left (`b = true`) or right (`b = false`), at most `w + 1`,
that stay in `0, …, N`. -/
def steps (N j w : ℕ) (b : Bool) := min (w + 1) (Rates.length N j b)

/-- The ratio for the step from distance `i` to distance `i + 1` of `j`, on the left or on the
right. -/
def step (k j : ℕ) (b : Bool) (i : ℕ) :=
  T.rate k b (if b then j - (i + 1) else j + i)

/-- The ratio for the first step on one side, or zero if there is no site on this side. -/
def initial (b : Bool) :=
  if 0 < Rates.length N j b then T.step k j b 0 else (⟨0, 1⟩ : Fraction)

/-- The fraction `S / M`, with `M` the largest of `1` and the two ratios of the first steps. -/
def seed :=
  let one : Fraction := ⟨1, 1⟩
  let m := (T.initial N j k false).greater (T.initial N j k true)
  (one.greater m).seed S

/-- The fractions in the table have the values of the ratios `R` in all steps up to distance
`w + 1` from `j`. -/
def Gives (R : Rates) :=
  ∀ b i, i < steps N j w b → (T.step k j b i).value = R.next j b i

variable {T N j w k S} {R : Rates} (h : T.Gives N j w k R)

include h

/-- The ratio of the first step has the value given by `R`. -/
theorem Gives.initial (b : Bool) :
    (T.initial N j k b).value = R.initial N j b := by
  rw [Tables.initial, Rates.initial]
  split
  next hp => exact h b 0 (by rw [steps]; omega)
  · simp [Fraction.value]

/-- The starting fraction has the value `S / R.divisor N j`. -/
theorem Gives.seed (S : ℕ) : (T.seed N j k S).value = S / R.divisor N j := by
  simp only [Tables.seed, Fraction.seed_value, Fraction.greater_value, h.initial, Rates.divisor]
  simp [Fraction.value]

end Tables

open ManyBody.LogConcavity RatioData

/-- If the integer coefficients are those of `D`, the table of kernel vectors around `j ≤ n + 1`
gives the ratios `D.rates k`. -/
theorem IntegerChain.Models.gives {n : ℕ} {Z : IntegerChain n} {D : RatioData n}
    (h : Z.Models D) {j : ℕ} (hj : j ≤ n + 1) (w k : ℕ) :
    (Z.tables j w k).Gives (n + 1) j w k (D.rates k) := by
  intro b i hi
  obtain ⟨hw, hb⟩ := lt_min_iff.mp hi
  have hm := edge_mem hj b hw hb k
  apply h.rate _ hm b
  cases b <;> simp [Rates.length] at hb ⊢ <;> omega

end ManyBody.FourTerm

end
