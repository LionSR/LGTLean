/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.DigitArray
import LGTLean.Net.Krylov.IntegerVector

/-!
# A certified array computation for the four-term equation

Run the search once, allocate one table per occupied block,
then form the window. The count is the sum of lengths of
the tables, including the comparisons.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

/-- A sparse coefficient vector and its work count. -/
structure Report where
  center : ℕ
  array : DigitArray
  work : ℕ
deriving Repr

namespace IntegerChain

open ManyBody.LogConcavity RatioData

variable {n : ℕ} (Z : IntegerChain n) (w k S : ℕ)

/-- Evaluate the compression and count the sizes of the tables used. -/
def run :=
  let p := Z.search
  let T := Z.tables p.1 w k
  let a := T.emit (n + 1) p.1 w k S
  let m := ∑ b ∈ blocks n p.1 w k, (T.fetch b).entries.size
  (⟨p.1, a, p.2 + m⟩ : Report)

theorem size_le : (Z.run w k S).array.values.size ≤ min (n + 2) (2 * w + 3) :=
  Tables.emit_bound _ _ _ _ _ _

variable {Z} {D : RatioData n} (h : Z.Models D)

include h

theorem Models.center : (Z.run w k S).center = D.seek := h.search.1

theorem Models.work : (Z.run w k S).work = D.totalWork w k := by
  simp only [run, tables_work, totalWork, h.search.1]
  rw [IntegerChain.search, h.scan_eq _ _ _ le_rfl]

theorem Models.get (hj : D.seek ≤ n + 1) (i : Fin (n + 2)) :
    (Z.run w k S).array.atSite i = if i ∈ D.selected w then D.integers k S i else 0 := by
  simp only [run, h.search.1]
  split
  next hi => exact (h.gives hj w k).emit S hi
  next hi => exact Tables.emit_out _ _ _ _ _ _ hi

end IntegerChain

end ManyBody.FourTerm

end
