/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Rows

/-!
# A single summable bound for two-point functions

For each displacement take the increasing limit of the correlations
measured from the centres of cubes. Any box can be translated into
such a cube with a specified site at the centre. Thus the limit is
the least translation-invariant majorant for the entire collection
of finite-volume correlations.
-/

open Filter Topology
open Finset Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}
variable {β : ℝ}

/-- Displacements are measured in lattice spacings. -/
abbrev Displacement := ℤ × ℤ × ℤ

def offset (i j : Sites l m n) : Displacement :=
  ((j.1.val : ℤ) - i.1.val, (j.2.1.val : ℤ) - i.2.1.val, (j.2.2.val : ℤ) - i.2.2.val)

theorem offset_injective (i : Sites l m n) : Function.Injective (offset i) := by
  intro j j'
  simp [offset, Sites, Prod.ext_iff, Fin.ext_iff]

/-- Row indexed by displacement and extended by zero off the box. -/
def row (β : ℝ) (i : Sites l m n) (z : Displacement) : ℝ :=
  ∑ j, if offset i j = z then twoPoint β i j else 0

theorem row_offset (β : ℝ) (i j : Sites l m n) :
    row β i (offset i j) = twoPoint β i j := by
  simp [row, (offset_injective i).eq_iff]

theorem row_nonneg (hβ : 0 < β) (i : Sites l m n) (z : Displacement) :
    0 ≤ row β i z :=
  sum_nonneg fun j _ ↦ ite_nonneg (twoPoint_nonneg hβ i j) le_rfl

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

/-- Centre of the integer cube of radius `r` in the maximum norm. -/
def centre (r : ℕ) : Sites (2 * r + 1) (2 * r + 1) (2 * r + 1) :=
  (⟨r, by omega⟩, ⟨r, by omega⟩, ⟨r, by omega⟩)

theorem monotone_centre (hβ : 0 < β) (z : Displacement) :
    Monotone fun r ↦ row β (centre r) z := by
  intro r s hrs
  have h : s - r + (2 * r + 1) ≤ 2 * s + 1 := by omega
  have he : shift h h h (centre r) = centre s := by
    simp [shift, centre, Nat.sub_add_cancel hrs]
  simpa only [he] using row_le_translated h h h hβ (centre r) z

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

/-- Infinite-volume two-point function with zero Dirichlet boundary
conditions, specified by its separation. -/
def correlation (β : ℝ) (z : Displacement) : ℝ :=
  ⨆ r, row β (centre r) z

theorem centre_tendsto (hβ : 0 < β) (z : Displacement) :
    Tendsto (fun r ↦ row β (centre r) z) atTop (𝓝 (correlation β z)) := by
  refine tendsto_atTop_ciSup (monotone_centre hβ z) ⟨boundAt β, ?_⟩
  rintro _ ⟨r, rfl⟩
  simpa using sum_row_le hβ (centre r) {z}

theorem row_le_correlation (hβ : 0 < β) (i : Sites l m n) (z : Displacement) :
    row β i z ≤ correlation β z := by
  refine ge_of_tendsto (centre_tendsto hβ z) ?_
  filter_upwards [eventually_ge_atTop l, eventually_ge_atTop m, eventually_ge_atTop n]
    with r hl hm hn
  exact row_le_centre hβ i hl hm hn z

theorem twoPoint_le_correlation (hβ : 0 < β) (i j : Sites l m n) :
    twoPoint β i j ≤ correlation β (offset i j) := by
  simpa only [row_offset] using row_le_correlation hβ i (offset i j)

theorem correlation_nonneg (hβ : 0 < β) : 0 ≤ correlation β :=
  fun z ↦ (row_nonneg hβ (centre 0) z).trans (row_le_correlation hβ (centre 0) z)

theorem sum_correlation_le (hβ : 0 < β) (s : Finset Displacement) :
    ∑ z ∈ s, correlation β z ≤ boundAt β := by
  refine le_of_tendsto (tendsto_finsetSum s (fun z _ ↦ centre_tendsto hβ z)) ?_
  exact Eventually.of_forall fun r ↦ sum_row_le hβ (centre r) s

/-- All boxes, sites and boundary distances share the same summable
majorant, and its sum obeys the bound for the spatial average. -/
theorem summable_correlation (hβ : 0 < β) :
    Summable (correlation β) ∧ ∑' z, correlation β z ≤ boundAt β :=
  ⟨summable_of_sum_le (correlation_nonneg hβ) (sum_correlation_le hβ),
    Real.tsum_le_of_sum_le (correlation_nonneg hβ) (sum_correlation_le hβ)⟩

end ManyBody.IntegerGaussian.Box
