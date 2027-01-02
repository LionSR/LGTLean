/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.IntegerProbe
import LGTLean.Net.Krylov.IntegerRatio
import LGTLean.Net.Krylov.BlockSize

/-!
# One table per block of requested edges

Allocate a compact interval of blocks around the center.
Both passes read from these same arrays. The number of
blocks and the individual table sizes are explicit.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

section

namespace ManyBody.FourTerm

/-- Consecutive blocks, indexed from the first occupied block. -/
structure Tables where
  start : ℕ
  data : Array Segment

def Tables.fetch (T : Tables) (b : ℕ) := T.data[b - T.start]?.getD default

def Tables.rate (T : Tables) (k : ℕ) (b : Bool) (i : ℕ) :=
  let t := T.fetch (i / (k + 1))
  if b then Fraction.discount k (t.atSite i) (t.atSite (i + 1))
    else Fraction.discount k (t.atSite (i + 1)) (t.atSite i)

namespace IntegerChain

open ManyBody.LogConcavity RatioData

variable {n : ℕ} (Z : IntegerChain n) (j w k : ℕ)

def chunk (k b : ℕ) := Z.solve (beginRow n k b) (extent n k b)

def tables :=
  let start := (j - (w + 1)) / (k + 1)
  let stop := min n (j + w) / (k + 1)
  (⟨start, Array.ofFn fun i : Fin (stop + 1 - start) ↦ Z.chunk k (start + i.val)⟩ : Tables)

theorem tables_size :
    (Z.tables j w k).data.size = (blocks n j w k).card := by
  rw [blocks, Nat.card_Icc]
  exact Array.size_ofFn

theorem fetch_eq {b : ℕ} (hb : b ∈ blocks n j w k) :
    (Z.tables j w k).fetch b = Z.chunk k b := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hb
  have ht : b - (Z.tables j w k).start < (Z.tables j w k).data.size := by
    rw [tables_size, blocks, Nat.card_Icc]
    dsimp only [tables]
    omega
  rw [Tables.fetch, Array.getElem?_eq_getElem ht, Option.getD_some]
  unfold tables at *
  rw [Array.getElem_ofFn]
  dsimp only
  rw [Nat.add_sub_of_le hl]

/-- The array implementation realizes exactly the block cost in `totalWork`. -/
theorem tables_work :
    ∑ b ∈ blocks n j w k, ((Z.tables j w k).fetch b).entries.size = blockWork n j w k := by
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [fetch_eq _ _ _ _ hb, chunk, solve_size]

variable {Z j w k} {D : RatioData n} (h : Z.Models D)

include h

theorem Models.rate {i : ℕ} (hi : i ≤ n) (hm : i / (k + 1) ∈ blocks n j w k) (b : Bool) :
    ((Z.tables j w k).rate k b i).value = (D.rates k).get b i := by
  have ht := (block_inside k i hi).hi
  have he (u : ℕ) (hu : u ≤ i + 1) :
      ((Z.chunk k (i / (k + 1))).atSite u : ℝ) = D.block k (i / (k + 1)) u :=
    h.value (block_le _ _ _) (by omega)
  cases b <;> simp only [Tables.rate, fetch_eq _ _ _ _ hm, RatioData.rates, Bool.false_eq_true,
    ↓reduceIte, Fraction.discount_value, he i (by omega), he (i + 1) le_rfl, precision]

end IntegerChain

end ManyBody.FourTerm

end
