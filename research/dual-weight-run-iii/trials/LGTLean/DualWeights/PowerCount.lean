/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Leading terms from cumulative counts on a finite poset

Suppose the nonnegative entries below each point sum to a pure power of
the dimension. An entry vanishes identically if a strictly smaller point
already accounts for the same power. Otherwise its leading coefficient is
one. No explicit inversion or estimate of a Möbius function is needed.
-/

open Filter Finset Topology

noncomputable section

namespace LGT.PowerCount

variable {α : Type*} [Fintype α] [PartialOrder α] [DecidableLE α]

/-- Does the exponent strictly exceed all exponents below this point? -/
def strictBelow (r : α → ℕ) (x : α) := ∀ y, y < x → r y < r x

variable (Z : ℕ → α → ℝ) (r : α → ℕ)
  (hpos : ∀ N, 2 ≤ N → ∀ x, 0 ≤ Z N x)
  (hsum : ∀ N, 2 ≤ N → ∀ x, ∑ y with y ≤ x, Z N y = (N : ℝ) ^ r x)

include hpos hsum in
theorem le_power {N : ℕ} (hN : 2 ≤ N) (x : α) :
    Z N x ≤ (N : ℝ) ^ r x := by
  rw [← hsum N hN]
  exact single_le_sum (fun y _ ↦ hpos N hN y) (by simp)

include hpos hsum in
theorem eq_zero {N : ℕ} (hN : 2 ≤ N) (x : α) (hx : ¬strictBelow r x) :
    Z N x = 0 := by
  classical
  unfold strictBelow at hx
  push Not at hx
  obtain ⟨y, hy, he⟩ := hx
  have h : ({u | u ≤ y} : Finset α) ⊆ ({u | u ≤ x} : Finset α).erase x := by
    intro u hu
    have hu' := lt_of_le_of_lt (mem_filter.mp hu).2 hy
    exact mem_erase.mpr ⟨hu'.ne, mem_filter.mpr ⟨mem_univ _, hu'.le⟩⟩
  have hle := sum_le_sum_of_subset_of_nonneg h (fun z _ _ ↦ hpos N hN z)
  rw [hsum N hN] at hle
  have hk := sum_erase_add ({u | u ≤ x} : Finset α) (Z N) (show x ∈ _ by simp)
  rw [hsum N hN] at hk
  have hpow := pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ N by omega) : (1 : ℝ) ≤ N) he
  linarith [hpos N hN x]

theorem tendsto_power_ratio {a b : ℕ} (h : a < b) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ a / N ^ b) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (b - a)
  rw [zero_pow (by omega : b - a ≠ 0)] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n : ℝ) ≠ 0 := by positivity
  rw [div_pow, one_pow, show (n : ℝ) ^ b = n ^ a * (n : ℝ) ^ (b - a) by
    rw [← pow_add, Nat.add_sub_of_le h.le]]
  field_simp

include hpos hsum in
theorem tendsto_strict (x : α) (hx : strictBelow r x) :
    Tendsto (fun N ↦ Z N x / (N : ℝ) ^ r x) atTop (𝓝 1) := by
  classical
  let s := ({u | u ≤ x} : Finset α).erase x
  have h := tendsto_finsetSum (f := fun y N ↦ Z N y / (N : ℝ) ^ r x)
    (a := fun _ ↦ (0 : ℝ)) s fun y hy ↦ by
      obtain ⟨hne, hmem⟩ := mem_erase.mp hy
      have hlt := hx y (lt_of_le_of_ne (mem_filter.mp hmem).2 hne)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_power_ratio hlt)
      · filter_upwards [eventually_ge_atTop 2] with n hn
        exact div_nonneg (hpos n hn y) (by positivity)
      · filter_upwards [eventually_ge_atTop 2] with n hn
        exact div_le_div_of_nonneg_right (le_power Z r hpos hsum hn y) (by positivity)
  have hu := tendsto_const_nhds (x := (1 : ℝ)) |>.sub h
  rw [sum_const_zero, sub_zero] at hu
  apply hu.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hk := sum_erase_add ({u | u ≤ x} : Finset α) (Z n) (show x ∈ _ by simp)
  rw [hsum n hn] at hk
  have hp : (n : ℝ) ^ r x ≠ 0 := by positivity
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul, sub_eq_iff_eq_add, ← add_mul, add_comm, hk, mul_inv_cancel₀ hp]

end LGT.PowerCount
