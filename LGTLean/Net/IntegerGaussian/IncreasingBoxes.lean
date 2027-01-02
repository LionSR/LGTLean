/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Rows

/-!
# The infinite-volume two-point function of integer heights in three dimensions

Let `twoPoint β i j` be the mean of `x_i x_j` for the integer height field on a box
`Fin l × Fin m × Fin n` with weight `exp (-β · energy x x)`, where `energy x x` is the sum of the
squared nearest-neighbour differences with zero heights outside. We write it as a function of the
displacement `z ∈ ℤ³` from `i` to `j`: `row β i z = twoPoint β i (i + z)`, and zero if `i + z` is
outside the box.

For the centre of the cube of side `2r + 1` this function increases with `r`, because the
two-point function increases with the box (`ManyBody.IntegerGaussian.Box.twoPoint_le_shift`). Its
limit is `correlation β z`, the infinite-volume two-point function. For `β > 0`:

* `row β i z ≤ correlation β z` for every box and every site `i`, as any box fits into a large
  cube with `i` at the centre;
* `correlation β` is summable with `∑_z correlation β z ≤ boundAt β`, the constant in the bound
  `∑_j twoPoint β i j ≤ boundAt β` of `ManyBody.IntegerGaussian.Box.row_le`.

## Main definitions

* `ManyBody.IntegerGaussian.Box.row`: the two-point function in terms of the displacement.
* `ManyBody.IntegerGaussian.Box.correlation`: its infinite-volume limit.

## Main results

* `ManyBody.IntegerGaussian.Box.centre_tendsto`,
  `ManyBody.IntegerGaussian.Box.row_le_correlation`,
  `ManyBody.IntegerGaussian.Box.summable_correlation`.
-/

open Filter Topology
open Finset Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}
variable {β : ℝ}

/-- Displacements between sites, as elements of `ℤ³`. -/
abbrev Displacement := ℤ × ℤ × ℤ

/-- The displacement `j - i` between two sites of the box. -/
def offset (i j : Sites l m n) : Displacement :=
  ((j.1.val : ℤ) - i.1.val, (j.2.1.val : ℤ) - i.2.1.val, (j.2.2.val : ℤ) - i.2.2.val)

theorem offset_injective (i : Sites l m n) : Function.Injective (offset i) := by
  intro j j'
  simp [offset, Sites, Prod.ext_iff, Fin.ext_iff]

/-- The two-point function from the site `i` as a function of the displacement `z`: the value
`twoPoint β i j` if `j = i + z` lies in the box, and zero otherwise. -/
def row (β : ℝ) (i : Sites l m n) (z : Displacement) : ℝ :=
  ∑ j, if offset i j = z then twoPoint β i j else 0

/-- At the displacement from `i` to `j`, the function `row β i` is `twoPoint β i j`. -/
theorem row_offset (β : ℝ) (i j : Sites l m n) :
    row β i (offset i j) = twoPoint β i j := by
  simp [row, (offset_injective i).eq_iff]

theorem row_nonneg (hβ : 0 < β) (i : Sites l m n) (z : Displacement) :
    0 ≤ row β i z :=
  sum_nonneg fun j _ ↦ ite_nonneg (twoPoint_nonneg hβ i j) le_rfl

/-- For `β > 0` every finite partial sum of `row β i` is at most `boundAt β`. -/
theorem sum_row_le (hβ : 0 < β) (i : Sites l m n) (s : Finset Displacement) :
    ∑ z ∈ s, row β i z ≤ boundAt β := by
  simp only [row]
  rw [sum_comm]
  refine le_trans (sum_le_sum ?_) (row_le hβ i)
  intro j _
  simp only [sum_ite_eq]
  split
  · exact le_rfl
  exact twoPoint_nonneg hβ _ _

/-- For `β > 0` and every displacement, `row β i z` increases when the box is translated into a
larger one. -/
theorem row_le_translated {a b c u v w : ℕ} (ha : a + l ≤ u) (hb : b + m ≤ v)
    (hc : c + n ≤ w) (hβ : 0 < β) (i : Sites l m n) (z : Displacement) :
    row β i z ≤ row β (shift ha hb hc i) z := by
  by_cases h : ∃ j, offset i j = z
  · obtain ⟨j, rfl⟩ := h
    have he : offset (shift ha hb hc i) (shift ha hb hc j) = offset i j := by
      simp [offset, shift]
    rw [row_offset, ← he, row_offset]
    exact twoPoint_le_shift ha hb hc hβ i j
  push Not at h
  have he : row β i z = 0 := sum_eq_zero fun j _ ↦ ite_eq_right (h j)
  rw [he]
  exact row_nonneg hβ _ _

/-- The central site of the cube with side length `2r + 1`. -/
def centre (r : ℕ) : Sites (2 * r + 1) (2 * r + 1) (2 * r + 1) :=
  (⟨r, by omega⟩, ⟨r, by omega⟩, ⟨r, by omega⟩)

/-- For `β > 0` the two-point function at a fixed displacement from the centre of the cube of side
`2r + 1` increases with `r`. -/
theorem monotone_centre (hβ : 0 < β) (z : Displacement) :
    Monotone fun r ↦ row β (centre r) z := by
  intro r s hrs
  have h : s - r + (2 * r + 1) ≤ 2 * s + 1 := by omega
  have he : shift h h h (centre r) = centre s := by
    simp [shift, centre, Nat.sub_add_cancel hrs]
  simpa only [he] using row_le_translated h h h hβ (centre r) z

/-- A box with sides at most `r` and a site `i` in it: the two-point function from `i` is bounded
by the one from the centre of the cube of side `2r + 1`, at each displacement. -/
theorem row_le_centre (hβ : 0 < β) (i : Sites l m n) {r : ℕ}
    (hl : l ≤ r) (hm : m ≤ r) (hn : n ≤ r) (z : Displacement) :
    row β i z ≤ row β (centre r) z := by
  have ha : r - i.1.val + l ≤ 2 * r + 1 := by omega
  have hb : r - i.2.1.val + m ≤ 2 * r + 1 := by omega
  have hc : r - i.2.2.val + n ≤ 2 * r + 1 := by omega
  have he : shift ha hb hc i = centre r := by
    simp [shift, centre, Nat.sub_add_cancel (i.1.isLt.le.trans hl),
      Nat.sub_add_cancel (i.2.1.isLt.le.trans hm), Nat.sub_add_cancel (i.2.2.isLt.le.trans hn)]
  simpa only [he] using row_le_translated ha hb hc hβ i z

/-- The infinite-volume two-point function with zero boundary heights at the displacement `z`: the
supremum over `r` of the two-point function from the centre of the cube of side `2r + 1`. -/
def correlation (β : ℝ) (z : Displacement) : ℝ :=
  ⨆ r, row β (centre r) z

/-- For `β > 0` the two-point functions from the centres of the cubes converge to `correlation β`.
-/
theorem centre_tendsto (hβ : 0 < β) (z : Displacement) :
    Tendsto (fun r ↦ row β (centre r) z) atTop (𝓝 (correlation β z)) := by
  refine tendsto_atTop_ciSup (monotone_centre hβ z) ⟨boundAt β, ?_⟩
  rintro _ ⟨r, rfl⟩
  simpa using sum_row_le hβ (centre r) {z}

/-- For `β > 0` the two-point function of every box, from every site, is at most `correlation β z`
at the displacement `z`. -/
theorem row_le_correlation (hβ : 0 < β) (i : Sites l m n) (z : Displacement) :
    row β i z ≤ correlation β z := by
  refine ge_of_tendsto (centre_tendsto hβ z) ?_
  filter_upwards [eventually_ge_atTop l, eventually_ge_atTop m, eventually_ge_atTop n]
    with r hl hm hn
  exact row_le_centre hβ i hl hm hn z

/-- For `β > 0`, `twoPoint β i j ≤ correlation β (j - i)` in every box. -/
theorem twoPoint_le_correlation (hβ : 0 < β) (i j : Sites l m n) :
    twoPoint β i j ≤ correlation β (offset i j) := by
  simpa only [row_offset] using row_le_correlation hβ i (offset i j)

theorem correlation_nonneg (hβ : 0 < β) : 0 ≤ correlation β :=
  fun z ↦ (row_nonneg hβ (centre 0) z).trans (row_le_correlation hβ (centre 0) z)

theorem sum_correlation_le (hβ : 0 < β) (s : Finset Displacement) :
    ∑ z ∈ s, correlation β z ≤ boundAt β := by
  refine le_of_tendsto (tendsto_finsetSum s (fun z _ ↦ centre_tendsto hβ z)) ?_
  exact Eventually.of_forall fun r ↦ sum_row_le hβ (centre r) s

/-- For `β > 0` the infinite-volume two-point function is summable over `ℤ³` with sum at most
`boundAt β`. -/
theorem summable_correlation (hβ : 0 < β) :
    Summable (correlation β) ∧ ∑' z, correlation β z ≤ boundAt β :=
  ⟨summable_of_sum_le (correlation_nonneg hβ) (sum_correlation_le hβ),
    Real.tsum_le_of_sum_le (correlation_nonneg hβ) (sum_correlation_le hβ)⟩

end ManyBody.IntegerGaussian.Box
