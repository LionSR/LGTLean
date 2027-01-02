/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.DigitArray
import LGTLean.Net.Krylov.IntegerVector

/-!
# An integer algorithm for the large coordinates of a positive solution

Let `Z` be a four-term system with integer coefficients in the rows `0, …, n`. `Z.run w k S`
computes natural numbers that are intended to approximate, up to a common factor, the coordinates of
a positive solution near its maximum. It consists of three steps:

* a bisection that finds the centre, a site next to the maximum (`search`);
* the computation of the kernel vectors of the blocks of rows around the centre, with margin `k`
  (`tables`);
* two passes outwards from the centre, multiplying by ratios and rounding down (`emit`).

It also returns the total number of entries of the local vectors used. If the coefficients are those
of `D : RatioData n`, the centre is `D.seek` and the count is `D.totalWork w k`; if moreover
`D.seek ≤ n + 1`, the numbers are `D.integers k S` on the sites within distance `w + 1` of `D.seek`
and zero elsewhere. The accuracy of `D.integers` and the bound on `D.totalWork` are proved for real
coefficients.

## Main definitions

* `ManyBody.FourTerm.IntegerChain.run`: the algorithm.

## Main results

* `ManyBody.FourTerm.IntegerChain.Models.center`, `ManyBody.FourTerm.IntegerChain.Models.get`,
  `ManyBody.FourTerm.IntegerChain.Models.work`: the three parts of its result.
-/

open Finset

section

namespace ManyBody.FourTerm

/-- The result of the algorithm. -/
structure Report where
  /-- The site found by the bisection. -/
  center : ℕ
  /-- The integers at the sites near the centre. -/
  array : DigitArray
  /-- The total number of entries of the local kernel vectors that were computed. -/
  work : ℕ
deriving Repr

namespace IntegerChain

open ManyBody.LogConcavity RatioData

variable {n : ℕ} (Z : IntegerChain n) (w k S : ℕ)

/-- The bisection, the local kernel vectors around the centre and the two passes, for sites within
distance `w + 1` of the centre, margin `k` and largest value `S`. -/
def run :=
  let p := Z.search
  let T := Z.tables p.1 w k
  let a := T.emit (n + 1) p.1 w k S
  let m := ∑ b ∈ blocks n p.1 w k, (T.fetch b).entries.size
  (⟨p.1, a, p.2 + m⟩ : Report)

/-- The output has at most `min (n + 2) (2 w + 3)` entries. -/
theorem size_le : (Z.run w k S).array.values.size ≤ min (n + 2) (2 * w + 3) :=
  Tables.emit_bound _ _ _ _ _ _

variable {Z} {D : RatioData n} (h : Z.Models D)

include h

/-- If the coefficients are those of `D`, the centre is `D.seek`. -/
theorem Models.center : (Z.run w k S).center = D.seek := h.search.1

/-- If the coefficients are those of `D`, the count is `D.totalWork w k`. -/
theorem Models.work : (Z.run w k S).work = D.totalWork w k := by
  simp only [run, tables_work, totalWork, h.search.1]
  rw [IntegerChain.search, h.scan_eq _ _ _ le_rfl]

/-- If the coefficients are those of `D` and `D.seek ≤ n + 1`, the output is `D.integers k S` on
the sites within distance `w + 1` of `D.seek` and zero elsewhere. -/
theorem Models.get (hj : D.seek ≤ n + 1) (i : Fin (n + 2)) :
    (Z.run w k S).array.atSite i = if i ∈ D.selected w then D.integers k S i else 0 := by
  simp only [run, h.search.1]
  split
  next hi => exact (h.gives hj w k).emit S hi
  next hi => exact Tables.emit_out _ _ _ _ _ _ hi

end IntegerChain

end ManyBody.FourTerm

end
