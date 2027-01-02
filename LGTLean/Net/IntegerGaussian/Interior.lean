/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.IncreasingBoxes
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Susceptibility in the interior

A row in any box containing a cube about its base point lies between
the row of the cube and its infinite-volume limit. Summing the difference
gives convergence in ℓ¹, uniformly in the shape of the surrounding box.
-/

open Filter Topology
open Finset Matrix
open scoped Real

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}
variable {β : ℝ}

/-- Every site at maximum distance at most `r` from `i` lies in the box. -/
def Interior (i : Sites l m n) (r : ℕ) : Prop :=
  r ≤ i.1.val ∧ r ≤ i.2.1.val ∧ r ≤ i.2.2.val ∧
  i.1.val + r < l ∧ i.2.1.val + r < m ∧ i.2.2.val + r < n

theorem Interior.centre_le {i : Sites l m n} {r : ℕ} (hi : Interior i r)
    (hβ : 0 < β) (z : Displacement) : row β (centre r) z ≤ row β i z := by
  obtain ⟨hl, hm, hn, hu, hv, hw⟩ := hi
  have ha : i.1.val - r + (2 * r + 1) ≤ l := by omega
  have hb : i.2.1.val - r + (2 * r + 1) ≤ m := by omega
  have hc : i.2.2.val - r + (2 * r + 1) ≤ n := by omega
  have he : shift ha hb hc (centre r) = i := by
    simp [shift, centre, Nat.sub_add_cancel hl, Nat.sub_add_cancel hm, Nat.sub_add_cancel hn]
  simpa only [he] using row_le_translated ha hb hc hβ (centre r) z

theorem summable_row (hβ : 0 < β) (i : Sites l m n) : Summable (row β i) :=
  summable_of_sum_le (row_nonneg hβ i) (sum_row_le hβ i)

theorem tsum_row (β : ℝ) (i : Sites l m n) :
    ∑' z, row β i z = ∑ j, twoPoint β i j := by
  rw [← (offset_injective i).tsum_eq, tsum_fintype]
  · simp only [row_offset]
  rw [Function.support_subset_iff]
  intro z hz
  by_contra hn
  exact hz (sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hn ⟨j, h⟩))

/-- Susceptibility of the infinite-volume two-point function. -/
def susceptibility (β : ℝ) := ∑' z, correlation β z

theorem row_le_susceptibility (hβ : 0 < β) (i : Sites l m n) :
    ∑ j, twoPoint β i j ≤ susceptibility β := by
  rw [← tsum_row]
  exact (summable_row hβ i).tsum_le_tsum (row_le_correlation hβ i) (summable_correlation hβ).1

theorem tendsto_susceptibility (hβ : 0 < β) :
    Tendsto (fun r ↦ ∑ j, twoPoint β (centre r) j) atTop (𝓝 (susceptibility β)) := by
  simp only [← tsum_row]
  apply tendsto_tsum_of_dominated_convergence (f := fun r ↦ row β (centre r))
    (summable_correlation hβ).1 (centre_tendsto hβ)
  refine Eventually.of_forall fun r z ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (row_nonneg hβ _ _)]
  exact row_le_correlation hβ _ _

theorem row_distance (hβ : 0 < β) (i : Sites l m n) :
    ∑' z, |correlation β z - row β i z| =
      susceptibility β - ∑ j, twoPoint β i j := by
  simp only [abs_of_nonneg (sub_nonneg.mpr (row_le_correlation hβ i _)),
    (summable_correlation hβ).1.tsum_sub (summable_row hβ i), tsum_row, susceptibility]

/-- Uniform convergence of the two-point function in ℓ¹ as the distance
to the complement of the box tends to infinity. -/
theorem exists_interior (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ {l m n : ℕ} (i : Sites l m n), Interior i r →
      Summable (fun z ↦ |correlation β z - row β i z|) ∧
        ∑' z, |correlation β z - row β i z| < ε := by
  obtain ⟨r, hr⟩ := ((tendsto_susceptibility hβ).eventually
    (lt_mem_nhds (sub_lt_self (susceptibility β) hε))).exists
  refine ⟨r, fun {l m n} i hi ↦
    ⟨((summable_correlation hβ).1.sub (summable_row hβ i)).abs, ?_⟩⟩
  rw [row_distance hβ]
  have h := (summable_row hβ (centre r)).tsum_le_tsum (hi.centre_le hβ) (summable_row hβ i)
  rw [tsum_row, tsum_row] at h
  exact sub_lt_comm.mp (lt_of_lt_of_le hr h)

/-- The infinite-volume susceptibility is the optimal constant in the
second moment inequality, uniformly over all boxes and real probes.
Constant probes already force this value. -/
theorem isLeast_susceptibility (hβ : 0 < β) :
    IsLeast {C : ℝ | ∀ l m n : ℕ, ∀ v : Sites l m n → ℝ,
      (∑' x, (embed x ⬝ᵥ v) ^ 2 * weight β x) /
        (∑' x : Sites l m n → ℤ, weight β x) ≤ C * ∑ i, v i ^ 2}
      (susceptibility β) := by
  constructor
  · intro l m n v
    rw [weight_eq]
    exact moment_le_of_rows (precision_pos (div_pos hβ Real.pi_pos) l m n)
      (twoPoint_nonneg hβ) (row_le_susceptibility hβ) v
  intro C hC
  have ha (l m n : ℕ) :
      (∑ i : Sites l m n, ∑ j, twoPoint β i j) ≤ C * (l * (m * (n : ℝ))) := by
    rw [sum_twoPoint hβ]
    simpa [dotProduct, embed, Sites] using hC l m n (fun _ ↦ 1)
  exact le_of_tendsto (tendsto_susceptibility hβ)
    (Eventually.of_forall fun r ↦ row_le_of_average hβ ha (centre r))

end ManyBody.IntegerGaussian.Box
