/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.EastModel.Average
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The freezing transition of the particle-conserving East model

In the particle-conserving East model with the range `r ≥ 1`, let `n_c = 1 / (r + 1)`. The fraction
of frozen sites, averaged over all configurations with `N` particles on `L` sites, converges for
`L → ∞` and `N / L → n < 1` to
```
1 - (n / n_c)²  for  n ≤ n_c,    0  for  n ≥ n_c
```
(`tendsto_frozenFraction`). In particular the critical density is `n_c`, and the fraction vanishes
linearly at `n_c` from below, with the slope `2 / n_c` (`tendsto_frozenLimit_div`).

The source, arXiv:2307.01993v1, `main.tex`, line 121, defines this average over a charge sector and
finds from samples with `L = 10³` that it "is zero for `n > 0.5` (thermal phase) and becomes nonzero
for `n < 0.5` (frozen phase)" for `r = 1`, and that near the transition it behaves as `(n_c - n)^β`
with `β = 1`. It derives the value of `n_c` from the size of the largest Krylov sector (line 126).
The picture of a random walk for the growth of the active regions is in arXiv:2004.00096, for an
approximate model of a chain with conserved dipole moment. -/

open Finset Filter Topology

namespace LGT.EastModel

/-- The fraction of frozen sites, averaged over the configurations of `N` particles on `L` sites. -/
noncomputable def frozenFraction (r L N : ℕ) : ℝ := avg L N (fun S ↦ (numFrozen r L S : ℝ)) / L

/-- The limit of the fraction of frozen sites at the density `n`. -/
noncomputable def frozenLimit (r : ℕ) (n : ℝ) : ℝ := max 0 (1 - ((r + 1) * n) ^ 2)

variable {r L N : ℕ}

/-- The average number of frozen sites in terms of the average number of records. -/
theorem abs_avg_numFrozen_sub_le (hr : 1 ≤ r) (h : N ≤ L) (hN : (N : ℝ) / L < 1) :
    |avg L N (fun S ↦ (numFrozen r L S : ℝ)) -
      (1 + (r + 1) * (N / L)) * avg L N (fun S ↦ (numRecords r S L : ℝ))| ≤
        (r + 1) * (2 * √(L : ℝ) + 1) + r + 2 * √(L : ℝ) / (1 - N / L) := by
  have h1 : avg L N (fun S ↦ (numRecords r S L : ℝ) + (r + 1) * numStarts r L S) ≤
      avg L N fun S ↦ (numFrozen r L S : ℝ) + r := avg_mono fun S _ ↦ by
    exact_mod_cast le_numFrozen_add (r := r) (L := L) (S := S)
  have h2 : avg L N (fun S ↦ (numFrozen r L S : ℝ)) ≤
      avg L N fun S ↦ ((numRecords r S L : ℝ) + (r + 1) * numStarts r L S) + (r + tail L S) :=
    avg_mono fun S hS ↦ by
      have := numFrozen_le hr (mem_configs.1 hS).1
      have h3 : (numFrozen r L S : ℝ) ≤
          numRecords r S L + (r + 1) * numStarts r L S + r + tail L S := by exact_mod_cast this
      linarith
  rw [avg_add, avg_add, avg_const_mul, avg_const h] at h1
  rw [avg_add, avg_add, avg_add, avg_const_mul, avg_const h] at h2
  have h3 := avg_numStarts (r := r) h
  have h4 := avg_tail_le h hN
  have h5 : 0 ≤ avg L N (fun S ↦ (tail L S : ℝ)) := avg_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  rw [abs_le] at h3 ⊢
  have h7 := mul_le_mul_of_nonneg_left h3.1 (show (0 : ℝ) ≤ r + 1 by positivity)
  have h8 := mul_le_mul_of_nonneg_left h3.2 (show (0 : ℝ) ≤ r + 1 by positivity)
  constructor <;> linarith

theorem tendsto_sqrt_div : Tendsto (fun L : ℕ ↦ √(L : ℝ) / L) atTop (𝓝 0) := by
  have h : Tendsto (fun L : ℕ ↦ (√(L : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine h.congr fun L ↦ ?_
  rw [Real.sqrt_div_self', one_div]

/-- The average number of records for each site. -/
theorem tendsto_avg_numRecords {N : ℕ → ℕ} {n : ℝ} (hN : ∀ L, N L ≤ L)
    (hn : Tendsto (fun L ↦ (N L : ℝ) / L) atTop (𝓝 n)) :
    Tendsto (fun L ↦ avg L (N L) (fun S ↦ (numRecords r S L : ℝ)) / L) atTop
      (𝓝 (max 0 (1 - (r + 1) * n))) := by
  have hmain : Tendsto (fun L ↦ max 0 (1 - (r + 1) * ((N L : ℝ) / L))) atTop
      (𝓝 (max 0 (1 - (r + 1) * n))) :=
    tendsto_const_nhds.max (tendsto_const_nhds.sub (hn.const_mul _))
  have hdiv {L : ℕ} (hL : 0 < L) : max 0 ((L : ℝ) - (r + 1) * N L) / L =
      max 0 (1 - (r + 1) * ((N L : ℝ) / L)) := by
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    rw [← max_div_div_right hL'.le, zero_div]
    congr 1
    field_simp
  have hr0 : (0 : ℝ) < r + 1 := by positivity
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [(tendsto_order.1 hmain).1 c hc, eventually_gt_atTop 0] with L h1 hL
    refine h1.trans_le ?_
    rw [← hdiv hL]
    have h2 : max 0 ((L : ℝ) - (r + 1) * N L) ≤ avg L (N L) fun S ↦ (numRecords r S L : ℝ) := by
      rw [← avg_const (hN L) (max 0 ((L : ℝ) - (r + 1) * N L))]
      exact avg_mono fun S hS ↦ max_le (Nat.cast_nonneg _) (le_numRecords hS)
    gcongr
  · -- a grid with the distance `δ L` between its points
    set m := max 0 (1 - ((r : ℝ) + 1) * n)
    let δ := (c - m) / (2 * (r + 1))
    have hδ : 0 < δ := div_pos (sub_pos.2 hc) (by positivity)
    have hB : Tendsto (fun L : ℕ ↦ max 0 (1 - (r + 1) * ((N L : ℝ) / L)) +
        (r + 1) * ((1 / δ + 1) * (√(L : ℝ) / L) + (δ + 1 / L))) atTop
        (𝓝 (m + (r + 1) * ((1 / δ + 1) * 0 + (δ + 0)))) :=
      hmain.add (((tendsto_sqrt_div.const_mul _).add
        (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)).const_mul _)
    have hlt : m + (r + 1) * ((1 / δ + 1) * 0 + (δ + 0)) < c := by
      have : ((r : ℝ) + 1) * δ = (c - m) / 2 := by
        simp only [δ]
        field_simp
      rw [mul_zero, zero_add, add_zero, this]
      linarith
    filter_upwards [(tendsto_order.1 hB).2 c hlt, eventually_gt_atTop 0] with L h1 hL
    refine lt_of_le_of_lt ?_ h1
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hs : 0 < ⌈δ * L⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 := avg_numRecords_le (r := r) (hN L) hs
    have h3 : ((L / ⌈δ * L⌉₊ : ℕ) : ℝ) ≤ 1 / δ := by
      refine Nat.cast_div_le.trans ?_
      rw [div_le_div_iff₀ (by exact_mod_cast hs) hδ, one_mul, mul_comm]
      exact Nat.le_ceil _
    have h4 : ((⌈δ * L⌉₊ : ℕ) : ℝ) ≤ δ * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h5 : avg L (N L) (fun S ↦ (numRecords r S L : ℝ)) ≤ max 0 ((L : ℝ) - (r + 1) * N L) +
        (r + 1) * ((1 / δ + 1) * √(L : ℝ) + (δ * L + 1)) := by
      refine h2.trans ?_
      gcongr
    calc avg L (N L) (fun S ↦ (numRecords r S L : ℝ)) / L ≤ (max 0 ((L : ℝ) - (r + 1) * N L) +
          (r + 1) * ((1 / δ + 1) * √(L : ℝ) + (δ * L + 1))) / L := by gcongr
      _ = _ := by
        rw [add_div, hdiv hL]
        congr 1
        field_simp

/-- **The freezing transition.** For `N_L / L → n < 1`, the fraction of frozen sites, averaged over
all configurations with `N_L` particles on `L` sites, converges to `max 0 (1 - (n / n_c)²)`, where
`n_c = 1 / (r + 1)`. -/
theorem tendsto_frozenFraction (hr : 1 ≤ r) {N : ℕ → ℕ} {n : ℝ} (hN : ∀ L, N L ≤ L)
    (hn : Tendsto (fun L ↦ (N L : ℝ) / L) atTop (𝓝 n)) (hn1 : n < 1) :
    Tendsto (fun L ↦ frozenFraction r L (N L)) atTop (𝓝 (frozenLimit r n)) := by
  have hn0 : 0 ≤ n := ge_of_tendsto' hn fun L ↦ by positivity
  have h1 := ((hn.const_mul ((r : ℝ) + 1)).const_add 1).mul (tendsto_avg_numRecords (r := r) hN hn)
  have e : (1 + ((r : ℝ) + 1) * n) * max 0 (1 - (r + 1) * n) = frozenLimit r n := by
    have ha : 0 ≤ 1 + ((r : ℝ) + 1) * n := by positivity
    rw [frozenLimit, mul_max_of_nonneg _ _ ha, mul_zero]
    congr 1
    ring
  rw [e] at h1
  have hinv := tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
  have herr : Tendsto (fun L : ℕ ↦ ((r : ℝ) + 1) * (2 * (√(L : ℝ) / L) + 1 / L) + r * (1 / L) +
      2 * (√(L : ℝ) / L) / (1 - (N L : ℝ) / L)) atTop
      (𝓝 (((r : ℝ) + 1) * (2 * 0 + 0) + r * 0 + 2 * 0 / (1 - n))) :=
    ((((tendsto_sqrt_div.const_mul 2).add hinv).const_mul _).add (hinv.const_mul _)).add
      ((tendsto_sqrt_div.const_mul 2).div (tendsto_const_nhds.sub hn) (by linarith))
  simp only [mul_zero, add_zero, zero_div] at herr
  have hdiff : Tendsto (fun L ↦ frozenFraction r L (N L) -
      (1 + (r + 1) * ((N L : ℝ) / L)) *
        (avg L (N L) (fun S ↦ (numRecords r S L : ℝ)) / L)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ ↦ abs_nonneg _) ?_ herr
    filter_upwards [(tendsto_order.1 hn).2 1 hn1, eventually_gt_atTop 0] with L h2 hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have h3 := abs_avg_numFrozen_sub_le hr (hN L) h2
    have h4 : 0 < 1 - (N L : ℝ) / L := by linarith
    rw [Function.comp_apply, frozenFraction, ← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hL']
    refine (div_le_div_of_nonneg_right h3 hL'.le).trans (le_of_eq ?_)
    generalize 1 - (N L : ℝ) / L = x at h4
    field_simp
  have h5 := hdiff.add h1
  rw [zero_add] at h5
  exact h5.congr fun L ↦ sub_add_cancel _ _

/-! ### The critical density and the exponent -/

/-- The critical density is `1 / (r + 1)`. -/
theorem frozenLimit_eq_zero_iff {n : ℝ} (hn : 0 ≤ n) :
    frozenLimit r n = 0 ↔ 1 / ((r : ℝ) + 1) ≤ n := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  rw [frozenLimit, max_eq_left_iff, sub_nonpos, one_le_sq_iff₀ (by positivity), div_le_iff₀ hr,
    mul_comm]

/-- Below the critical density the limit is `1 - (n / n_c)²`. -/
theorem frozenLimit_of_le {n : ℝ} (hn : 0 ≤ n) (h : n ≤ 1 / ((r : ℝ) + 1)) :
    frozenLimit r n = 1 - (n / (1 / ((r : ℝ) + 1))) ^ 2 := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have h1 : ((r : ℝ) + 1) * n ≤ 1 := by rwa [le_div_iff₀ hr, mul_comm] at h
  rw [frozenLimit, max_eq_right (sub_nonneg.2 (pow_le_one₀ (by positivity) h1)), div_div_eq_mul_div,
    div_one, mul_comm n]

/-- **The exponent `β = 1`**: below the critical density `n_c = 1 / (r + 1)` the limit vanishes as
`(2 / n_c) (n_c - n)`. -/
theorem tendsto_frozenLimit_div (r : ℕ) :
    Tendsto (fun n ↦ frozenLimit r n / (1 / ((r : ℝ) + 1) - n)) (𝓝[<] (1 / ((r : ℝ) + 1)))
      (𝓝 (2 * (r + 1))) := by
  have hr : (0 : ℝ) < r + 1 := by positivity
  have h1 : Tendsto (fun n : ℝ ↦ ((r : ℝ) + 1) * (1 + (r + 1) * n)) (𝓝[<] (1 / ((r : ℝ) + 1)))
      (𝓝 (((r : ℝ) + 1) * (1 + (r + 1) * (1 / ((r : ℝ) + 1))))) :=
    ((by fun_prop : Continuous fun n : ℝ ↦ ((r : ℝ) + 1) * (1 + (r + 1) * n)).tendsto _).mono_left
      nhdsWithin_le_nhds
  have e : ((r : ℝ) + 1) * (1 + (r + 1) * (1 / ((r : ℝ) + 1))) = 2 * (r + 1) := by
    field_simp
    ring
  rw [e] at h1
  refine h1.congr' ?_
  have h0 : (0 : ℝ) < 1 / ((r : ℝ) + 1) := by positivity
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h0)] with n hn hn0
  have hn' : n < 1 / ((r : ℝ) + 1) := hn
  have h2 : (0 : ℝ) < 1 / ((r : ℝ) + 1) - n := sub_pos.2 hn'
  rw [frozenLimit_of_le (le_of_lt hn0) hn'.le, eq_div_iff h2.ne']
  field_simp
  ring

end LGT.EastModel
