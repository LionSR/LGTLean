/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Krylov.RatioIteration
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Length-independent error in the ratio iteration

The output and its reciprocal satisfy the same error estimate.
The proof uses the joint distance in those two coordinates, so
inverting the argument costs no extra factor.

Move this ratio calculation to QICLean once the interface for the
four-term equations has settled.
-/

open Finset

noncomputable section

namespace ManyBody.FourTerm

namespace Interaction

variable {n : ℕ} {A : Interaction n} {x y : ℕ → ℝ} {e : ℝ}

/-- Use both orientations of each edge. -/
def Close (n : ℕ) (e : ℝ) (x y : ℕ → ℝ) : Prop :=
  ∀ i, i ≤ n → |x i - y i| ≤ e ∧ |(x i)⁻¹ - (y i)⁻¹| ≤ e

theorem fraction_sub {a b u v s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : 16 * a ≤ 1) (hb' : 16 * b ≤ 1) (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (hs' : s ≤ 16 / 15) (hu : |u - s| ≤ e) (hw : |v - t| ≤ e) :
    |fraction a b u v - fraction a b s t| ≤ 31 / 240 * e := by
  have hd : 0 < 1 + b * v := by positivity
  have hd' : 0 < 1 + b * t := by positivity
  have he : 0 ≤ e := le_trans (abs_nonneg _) hu
  have hf : fraction a b s t ≤ 16 / 15 :=
    (fraction_le ha hb ha' hs ht).trans (by linarith only [hs'])
  have hm := fraction_pos ha hb hs ht
  have h₁ : a * |u - s| ≤ 1 / 16 * e := mul_le_mul (by linarith only [ha']) hu
    (abs_nonneg _) (by norm_num)
  have h₂ : b * |v - t| ≤ 1 / 16 * e := mul_le_mul (by linarith only [hb']) hw
    (abs_nonneg _) (by norm_num)
  have hi : (fraction a b u v - fraction a b s t) * (1 + b * v) =
      a * (u - s) - fraction a b s t * (b * (v - t)) := by
    rw [fraction, fraction]
    field_simp
    ring
  calc
    _ ≤ |fraction a b u v - fraction a b s t| * (1 + b * v) :=
      le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (mul_nonneg hb hv.le))
    _ = |a * (u - s) - fraction a b s t * (b * (v - t))| := by
      rw [← hi, abs_mul, abs_of_pos hd]
    _ ≤ |a * (u - s)| + |fraction a b s t * (b * (v - t))| := abs_sub _ _
    _ ≤ 1 / 16 * e + 16 / 15 * (1 / 16 * e) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, abs_of_pos hm]
      exact add_le_add h₁ (mul_le_mul hf h₂ (by positivity) (by norm_num))
    _ = _ := by ring

theorem improves (hx : Balanced n x) (hy : Balanced n y) (h : Close n e x y) :
    Close n (31 / 240 * e) (A.update x) (A.update y) := by
  intro i hi
  obtain ⟨ha, ha'⟩ := A.prev i hi
  obtain ⟨hb, hb'⟩ := A.next i hi
  have hi' : i - 1 ≤ n := by omega
  have hj := min_le_right (i + 1) n
  obtain ⟨hs, _, hs'⟩ := hy _ hi'
  obtain ⟨ht, ht', _⟩ := hy _ hj
  have hu := (h _ hi').2
  have hv := (h _ hj).1
  rw [update, update, flip_fraction, flip_fraction]
  exact ⟨fraction_sub ha hb ha' hb' (hx _ hj).1 (inv_pos.mpr hs) ht hs' hu hv,
    fraction_sub hb ha hb' ha' (inv_pos.mpr (hx _ hi').1) ht (inv_pos.mpr hs) ht' hv hu⟩

/-- No initial error estimate depending on the solution is needed. -/
theorem initial_close (hx : Balanced n x) : Close n (1 / 15) x (A.iterate 0) := by
  intro i hi
  obtain ⟨hp, h, h'⟩ := hx i hi
  have lower {u : ℝ} (hu : 0 < u) (h : u⁻¹ ≤ 16 / 15) (h' : u ≤ 16 / 15) :
      |u - 1| ≤ 1 / 15 := by
    have ht := (inv_le_iff_one_le_mul₀ hu).mp h
    rw [abs_le]
    constructor <;> linarith
  simp only [iterate, inv_one]
  exact ⟨lower hp h' h, lower (inv_pos.mpr hp) (by rwa [inv_inv]) h'⟩

/-- A simultaneous rigorous error bound, independent of the number of sites. -/
theorem Solves.error (h : A.Solves x) (k : ℕ) :
    Close n ((31 / 240) ^ k * (1 / 15)) x (A.iterate k) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact initial_close h.balanced
  | succ k ih =>
    have hh := improves (A := A) h.balanced (A.iterate_balanced k) ih
    rw [pow_succ', mul_assoc]
    intro i hi
    specialize hh i hi
    rw [← h.eq _ hi] at hh
    exact hh

theorem Solves.tendsto (h : A.Solves x) {i : ℕ} (hi : i ≤ n) :
    Filter.Tendsto (fun k ↦ A.iterate k i) Filter.atTop (nhds (x i)) := by
  have hh := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 31 / 240)
    (by norm_num)).mul_const (1 / 15)
  rw [zero_mul] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ by
    rw [dist_comm, Real.dist_eq]; exact (h.error k i hi).1) hh

end Interaction

end ManyBody.FourTerm

end
