/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RowMap
import LGTLean.Net.Krylov.SegmentBounds

/-!
# Solving an integer segment

Construct the clipped list of rows directly in the integer
ring. Each array lookup in the physical range agrees with
the real-valued ratio model.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

/-- A short table with global indexing. -/
structure Segment where
  offset : ℕ
  entries : Array ℤ
deriving Inhabited

def Segment.atSite (s : Segment) (i : ℕ) :=
  (lookup s.entries (i - s.offset)).toNat

/-- A chain with n+1 rows and n+2 unknowns. -/
structure IntegerChain (n : ℕ) where
  row : ℕ → Row ℤ

namespace IntegerChain

variable {n : ℕ} (Z : IntegerChain n)

/-- Suppress the connections to the two sites just outside a segment. -/
def clip (l m i : ℕ) : Row ℤ :=
  let u := Z.row (l + i)
  ⟨if i = 0 then 0 else u.a, u.b, u.c, if i = m then 0 else u.d⟩

def solve (l m : ℕ) : Segment := ⟨l, table (Z.clip l m) (m + 1)⟩

@[simp] theorem solve_size (l m : ℕ) : (Z.solve l m).entries.size = m + 2 := table_size _ _

def Models (D : RatioData n) :=
  ∀ i, i ≤ n → (Z.row i).map (Int.castRingHom ℝ) = D.row i

variable {Z} {D : RatioData n} (h : Z.Models D) {l m i : ℕ}

include h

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
