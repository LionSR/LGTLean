/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Pentadiagonal.Entries
import Mathlib.Tactic.IntervalCases

/-!
# An example with two nonzero outer diagonals

Two nonsymmetric matrices of order four with all permitted displacements present.
The calculation below concerns these two matrices alone.
-/

noncomputable section

namespace ManyBody.Pentadiagonal

namespace Four

/-- Two sets of coefficients in the convention of `Row`. -/
def rows (b : Bool) (i : ℤ) : Row :=
  if b = false ∧ i = -1 then ⟨39616, 1728, 0, 0, 1⟩ else
  if b = false ∧ i = 0 then ⟨23274, 216, 0, 0, 23952⟩ else
  if b = false ∧ i = 1 then ⟨8744, 8, 1330, 0, 23664⟩ else
  if b = false ∧ i = 2 then ⟨1330, 0, 8744, 8, 23664⟩ else
  if b = false ∧ i = 3 then ⟨0, 0, 23274, 216, 23952⟩ else
  if b = true ∧ i = -1 then ⟨56896, 1728, 0, 0, 1⟩ else
  if b = true ∧ i = 0 then ⟨32022, 216, 0, 0, 32916⟩ else
  if b = true ∧ i = 1 then ⟨11768, 8, 1762, 0, 31980⟩ else
  if b = true ∧ i = 2 then ⟨1762, 0, 11768, 8, 31980⟩ else
  if b = true ∧ i = 3 then ⟨0, 0, 32022, 216, 32916⟩ else
  ⟨0, 0, 0, 0, 1⟩

/-- Bounds for the absolute row sums. -/
def bound (b : Bool) : ℝ := if b then 96960 else 70500

theorem regular (b : Bool) : IsRegular 3 (rows b) := by
  constructor
  all_goals first
    | (intro i hi hin; interval_cases i <;> cases b <;> norm_num [rows])
    | (cases b <;> norm_num [rows])

theorem localBounds (b : Bool) : LocalBounds 3 83000 (rows b) (rows (!b)) := by
  constructor <;> intro i hi hin
  all_goals have hi' : i ≤ 1 := by omega
  all_goals interval_cases i <;> cases b <;>
    norm_num [Test.h, Test.K, Test.N, Test.T, Test.W, Test.m, Test.u, Row.diag, rows]

theorem estimates : ProductBounds 3 rows (fun _ ↦ 1) bound 83000 := by
  refine ⟨fun _ ↦ zero_lt_one, ?_, ?_, by norm_num, by norm_num [bound],
    regular, localBounds, ?_⟩
  · intro b
    cases b <;> norm_num [bound]
  · intro b
    apply RowBound.of_diag (regular b)
    intro i hi hin
    interval_cases i <;> cases b <;> norm_num [rows, Row.diag, bound]
  · intro b i hi hin
    obtain rfl : i = 1 := by omega
    left
    cases b <;>
      norm_num [Test.S, Test.U, Test.h, Test.K, Test.N, Test.T, Test.W, Test.u, Row.diag, rows]

end Four

end ManyBody.Pentadiagonal
