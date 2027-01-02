/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RowMap
import LGTLean.Net.Krylov.SegmentBounds

/-!
# Local four-term systems over the integers

An `IntegerChain n` is a four-term system with integer coefficients, in the rows `0, …, n` and the
unknowns `0, …, n + 1`. Its restriction to the rows `l, …, l + m`, without the terms leading out of
this interval, has a kernel vector with integer coordinates, computed by two passes over the rows
(`solve`). The result is a `Segment`: an array with the index of its first site.

Let `D : RatioData n` be real coefficients. If the integers are the coefficients of `D` in the rows
`0, …, n` (`Z.Models D`), then the integer coordinates are those of the real kernel vector
`D.part l m` (`Models.value`).
-/

open Finset

section

namespace ManyBody.FourTerm

/-- An array of integers together with the site of its first entry. -/
structure Segment where
  /-- The site of the first entry. -/
  offset : ℕ
  /-- The entries, for consecutive sites. -/
  entries : Array ℤ
deriving Inhabited

/-- The entry at the site `i`, for `i` at least the offset, as a natural number: negative entries
and sites beyond the array give zero. -/
def Segment.atSite (s : Segment) (i : ℕ) :=
  (lookup s.entries (i - s.offset)).toNat

/-- A four-term system with integer coefficients, in the rows `0, …, n`. -/
structure IntegerChain (n : ℕ) where
  /-- The coefficients of each row. Only the rows `i ≤ n` are used. -/
  row : ℕ → Row ℤ

namespace IntegerChain

variable {n : ℕ} (Z : IntegerChain n)

/-- The rows `l, …, l + m`, with the coefficient of `z (l-1)` in the first and that of `z (l+m+2)`
in the last set to zero. -/
def clip (l m i : ℕ) : Row ℤ :=
  let u := Z.row (l + i)
  ⟨if i = 0 then 0 else u.a, u.b, u.c, if i = m then 0 else u.d⟩

/-- The kernel vector of the system restricted to the rows `l, …, l + m`, for the sites
`l, …, l + m + 1`. -/
def solve (l m : ℕ) : Segment := ⟨l, table (Z.clip l m) (m + 1)⟩

@[simp] theorem solve_size (l m : ℕ) : (Z.solve l m).entries.size = m + 2 := table_size _ _

/-- The integer coefficients are those of the real system `D` in the rows `0, …, n`. -/
def Models (D : RatioData n) :=
  ∀ i, i ≤ n → (Z.row i).map (Int.castRingHom ℝ) = D.row i

variable {Z} {D : RatioData n} (h : Z.Models D) {l m i : ℕ}

include h

/-- If the integer coefficients are those of `D`, so are those of the restrictions to an interval
of rows. -/
theorem Models.clip (hs : l + m ≤ n) (hi : i ≤ m) :
    (Z.clip l m i).map (Int.castRingHom ℝ) = (D.segment l m hs).row i := by
  have he := h (l + i) (by omega)
  have hb := congrArg Row.b he
  have hc := congrArg Row.c he
  have ha := congrArg Row.a he
  have hd := congrArg Row.d he
  simp only [Row.map, RatioData.row, Int.coe_castRingHom] at ha hb hc hd
  simp only [IntegerChain.clip, Row.map, RatioData.row, RatioData.segment,
    Int.coe_castRingHom, hb, hc, ite_eq_right (show i ≠ m + 1 by omega),
    ite_eq_right (Nat.succ_ne_zero _), ← Nat.add_assoc]
  rw [Row.mk.injEq]
  refine ⟨?_, rfl, rfl, ?_⟩
  · by_cases hz : i = 0
    · simp [hz]
    · simp only [ite_eq_right hz, ha, ite_eq_right (show l + i ≠ 0 by omega),
        ite_eq_right (show i - 1 ≠ m + 1 by omega), show l + (i - 1) = l + i - 1 by omega]
  · by_cases ht : i = m
    · simp [ht]
    · simp only [ite_eq_right ht, hd, ite_eq_right (show l + i ≠ n by omega)]

/-- If the integer coefficients are those of `D`, the integer kernel vector of an interval of rows
equals the real one. -/
theorem Models.value (hs : l + m ≤ n) (hi : i ≤ l + m + 1) :
    ((Z.solve l m).atSite i : ℝ) = D.part l m hs i := by
  have hx := map_table (Int.castRingHom ℝ) (N := m + 1)
    (w := Z.clip l m) (v := (D.segment l m hs).row)
    (fun _ hj ↦ h.clip hs (Nat.le_of_lt_succ hj)) (j := i - l) (by omega)
  rw [Int.coe_castRingHom] at hx
  change _ = D.part l m hs i at hx
  have hp := Int.cast_pos (R := ℝ) |>.mp (hx.trans_gt (RatioData.part_pos hs hi))
  rw [← hx]
  unfold solve Segment.atSite
  dsimp only
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hp.le]

end IntegerChain

end ManyBody.FourTerm

end
