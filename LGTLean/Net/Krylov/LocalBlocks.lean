/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LogConcavity.TwoSides
import LGTLean.Net.Krylov.LocalVector

/-!
# Overlapping blocks supply ratios for the integer passes

For margin k, one solve of size at most 3k+2 supplies k+1
consecutive ratios in both directions. Only one block has
to be held at a time.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace RatioData

open ManyBody.LogConcavity

variable {n : ℕ} (D : RatioData n)

/-- The block starting at edge (k+1)b, with k extra edges on each side. -/
def beginRow (n k b : ℕ) := min n ((k + 1) * b) - k

def extent (n k b : ℕ) := min n ((k + 1) * b + 2 * k) - beginRow n k b

theorem begin_add_extent (n k b : ℕ) :
    beginRow n k b + extent n k b = min n ((k + 1) * b + 2 * k) := by
  unfold extent beginRow
  omega

theorem extent_bound (n k b : ℕ) :
    extent n k b + 2 ≤ min (n + 2) (3 * k + 2) := by
  unfold extent beginRow
  omega

theorem block_le (n k b : ℕ) : beginRow n k b + extent n k b ≤ n := by
  rw [begin_add_extent]; exact min_le_left _ _

def block (k b : ℕ) := D.part _ _ (block_le n k b)

/-- Either orientation uses the very same two positive integers. -/
def rates (k : ℕ) : Rates where
  get dir i :=
    let v := D.block k (i / (k + 1))
    if dir then (1 - precision k) * v i / v (i + 1) else
      (1 - precision k) * v (i + 1) / v i

variable {D} {z : ℕ → ℝ} (h : D.Fits z)

theorem block_inside (k i : ℕ) (hi : i ≤ n) :
    Inside n (beginRow n k (i / (k + 1))) (extent n k (i / (k + 1))) k i := by
  have he := Nat.div_add_mod i (k + 1)
  have hm : i % (k + 1) < k + 1 := Nat.mod_lt i (by omega)
  constructor <;> simp only [extent, beginRow] <;> omega

theorem precision_le_one (k : ℕ) : precision k ≤ 1 :=
  pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 7) (by norm_num)

include h

theorem Fits.block_edge (k i : ℕ) (hi : i ≤ n) :
    Edge (precision k) z (D.block k (i / (k + 1))) i :=
  h.edge _ (block_inside k i hi)

theorem Fits.rates (hc : Curvature (n + 1) (1 / ((n + 1 : ℕ) + 2 : ℝ)) z) (k : ℕ) :
    (D.rates k).Valid (n + 1) D.seek (precision k) z := by
  obtain ⟨m, hm⟩ := exists_mode (n + 1) z
  obtain ⟨hj, hl, hr⟩ := h.seek hc hm
  apply Rates.valid_of_near hc hm hj hl hr (precision_pos k).le
  · intro i hi
    exact (h.block_edge k i (by omega)).forward (precision_le_one k)
      (hc.pos _ hi.le) (hc.pos _ hi)
  · intro i hi
    exact (h.block_edge k i (by omega)).backward (precision_le_one k)
      (hc.pos _ hi.le) (hc.pos _ hi)

end RatioData

end ManyBody.FourTerm

end
