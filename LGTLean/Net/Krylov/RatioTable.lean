/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.IntegerProbe
import LGTLean.Net.Krylov.IntegerRatio
import LGTLean.Net.Krylov.BlockSize

/-!
# A table of local kernel vectors for the ratios in a window

Let `Z` be a four-term system with integer coefficients and rows `0, …, n`, let `j` be a site, `w`
a radius and `k` a margin. The ratios at the rows between `j - (w + 1)` and `min n (j + w)` are
read from kernel vectors of blocks, where block `b` serves the rows `i` with `i / (k + 1) = b`.
`Z.tables j w k` contains the kernel vectors of these blocks, one for each `b`, as a structure
`Tables`. From it, `Tables.rate` reads the fractions `(1 - 7^(-k-1)) v (i+1) / v i` and
`(1 - 7^(-k-1)) v i / v (i+1)`.

If the integer coefficients are those of `D : RatioData n`, these fractions are the numbers
`D.rates k` (`Models.rate`). The total number of entries of the table is `blockWork n j w k`
(`tables_work`).
-/

open Finset

section

namespace ManyBody.FourTerm

/-- The kernel vectors of consecutive blocks, with the number of the first block. -/
structure Tables where
  /-- The number of the first block. -/
  start : ℕ
  /-- The kernel vectors of the blocks. -/
  data : Array Segment

/-- The kernel vector of block `b`, for `b ≥ start`, or an empty one if it is not in the table. -/
def Tables.fetch (T : Tables) (b : ℕ) := T.data[b - T.start]?.getD default

/-- The ratio at row `i`, reduced by the factor `1 - 7^(-k-1)`: for `b = true` from `i + 1` to `i`,
and for `b = false` from `i` to `i + 1`, read from the block containing row `i`. -/
def Tables.rate (T : Tables) (k : ℕ) (b : Bool) (i : ℕ) :=
  let t := T.fetch (i / (k + 1))
  if b then Fraction.discount k (t.atSite i) (t.atSite (i + 1))
    else Fraction.discount k (t.atSite (i + 1)) (t.atSite i)

namespace IntegerChain

open ManyBody.LogConcavity RatioData

variable {n : ℕ} (Z : IntegerChain n) (j w k : ℕ)

/-- The kernel vector of block `b`, with margin `k`. -/
def chunk (k b : ℕ) := Z.solve (beginRow n k b) (extent n k b)

/-- The kernel vectors of all blocks needed for the rows between `j - (w + 1)` and
`min n (j + w)`. -/
def tables :=
  let start := (j - (w + 1)) / (k + 1)
  let stop := min n (j + w) / (k + 1)
  (⟨start, Array.ofFn fun i : Fin (stop + 1 - start) ↦ Z.chunk k (start + i.val)⟩ : Tables)

/-- The number of kernel vectors in the table is the number of blocks needed. -/
theorem tables_size :
    (Z.tables j w k).data.size = (blocks n j w k).card := by
  rw [blocks, Nat.card_Icc]
  exact Array.size_ofFn

/-- For a block that is needed, the table contains its kernel vector. -/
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

/-- The entries of all kernel vectors in the table number `blockWork n j w k`. -/
theorem tables_work :
    ∑ b ∈ blocks n j w k, ((Z.tables j w k).fetch b).entries.size = blockWork n j w k := by
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [fetch_eq _ _ _ _ hb, chunk, solve_size]

variable {Z j w k} {D : RatioData n} (h : Z.Models D)

include h

/-- If the integer coefficients are those of `D`, the fraction read from the table at a row whose
block is present has the value `(D.rates k).get b i`. -/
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
