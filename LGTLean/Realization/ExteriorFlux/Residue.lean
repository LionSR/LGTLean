/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpecialUnitaryGap
import LGTLean.Realization.AntisymmetricFlux

/-!
# The minimum Casimir number at prescribed central character

Write a dominant weight of `SU(N)` as `rᵢ = zᵢ - k/N` with decreasing integers
of sum `k`, where `0 ≤ k < N`. The first `k` integers have sum at least `k`.
Testing the pairwise differences against the indicator of the first `k` indices
then gives the sharp bound for the linear part of the Casimir. The quadratic
part controls the squared distance to the unique minimizing weight.

The normalization is that of arXiv:hep-lat/0107007v2, (56)–(59).
-/

open Finset

noncomputable section

namespace LGT.RepFunctions

/-- The Casimir number of the `k`-th exterior power in the normalization of the
electric generators, as in arXiv:hep-lat/0107007v2, lines 2831–2853.
**Local fix.** See `docs/paper-gaps/lt01_antisymmetric_casimir.tex`. -/
def exteriorCasimir (N k : ℕ) : ℝ := ((N : ℝ) + 1) * k * (N - k : ℝ) / (2 * N)

variable {N k : ℕ}

theorem exteriorCasimir_one (N : ℕ) :
    exteriorCasimir N 1 = fundamentalCasimir (Fin N) := by
  simp only [exteriorCasimir, fundamentalCasimir, Fintype.card_fin, Nat.cast_one]
  ring

theorem exteriorCasimir_two (N : ℕ) :
    exteriorCasimir N 2 = antisymmetricCasimir N := by
  simp only [exteriorCasimir, antisymmetricCasimir, Nat.cast_ofNat]
  ring

theorem exteriorCasimir_zero (N : ℕ) : exteriorCasimir N 0 = 0 := by
  simp [exteriorCasimir]

/-- The indicator of the first `k` indices. -/
def firstRows (k : ℕ) (i : Fin N) : ℝ := if i.val < k then 1 else 0

theorem firstRows_antitone (N k : ℕ) : Antitone (@firstRows N k) := by
  intro i j hij
  unfold firstRows
  split_ifs <;> norm_num
  omega

theorem sum_firstRows (hk : k < N) : ∑ i : Fin N, firstRows k i = k := by
  simp only [firstRows, sum_boole]
  have h : univ.filter (fun i : Fin N ↦ i.val < k) = Iio (⟨k, hk⟩ : Fin N) := by
    ext i
    simp [Fin.lt_def]
  rw [h, Fin.card_Iio]

private theorem prefix_ge {z : Fin N → ℝ} (hk : k < N) (hz : Antitone z)
    (hs : ∑ i, z i = k) (hi : ∀ i, z i ≤ 0 ∨ 1 ≤ z i) :
    (k : ℝ) ≤ ∑ i, firstRows k i * z i := by
  rcases hi ⟨k, hk⟩ with hn | hp
  · rw [← hs]
    refine sum_le_sum fun i _ ↦ ?_
    unfold firstRows
    split_ifs with h
    · simp
    rw [zero_mul]
    exact (hz (show (⟨k, hk⟩ : Fin N) ≤ i from le_of_not_gt h)).trans hn
  · calc
      (k : ℝ) = ∑ i : Fin N, firstRows k i := (sum_firstRows hk).symm
      _ ≤ _ := sum_le_sum fun i _ ↦ by
        unfold firstRows
        split_ifs with h
        · rw [one_mul]
          exact hp.trans (hz (show i ≤ (⟨k, hk⟩ : Fin N) from (Fin.lt_def.mpr h).le))
        · simp

private theorem pair_sum (u z : Fin N → ℝ) :
    ∑ i, ∑ j, (u i - u j) * (z i - z j) =
       2 * N * ∑ i, u i * z i - 2 * (∑ i, u i) * (∑ i, z i) := by
  simp only [sub_mul, mul_sub, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, ← sum_mul]
  ring

private theorem abs_pair_le (z : Fin N → ℝ) (i j : Fin N) :
    (firstRows k i - firstRows k j) * (z i - z j) ≤ |z i - z j| := by
  unfold firstRows
  split_ifs <;> linarith [le_abs_self (z i - z j), neg_le_abs (z i - z j)]

/-- The weight formula for the electric energy in the traceless normalization. -/
def weightNumber (r : Fin N → ℝ) : ℝ :=
  (2 * ∑ i, r i ^ 2 + ∑ i, ∑ j, |r i - r j|) / 4

private theorem four_mul_weightNumber {z : Fin N → ℝ} (hn : 0 < N) (hs : ∑ i, z i = k) :
    4 * weightNumber (fun i ↦ z i - k / (N : ℝ)) =
      2 * ((∑ i, z i ^ 2) - (k : ℝ) ^ 2 / N) + ∑ i, ∑ j, |z i - z j| := by
  have hn' : (N : ℝ) ≠ 0 := by positivity
  simp only [weightNumber, sub_sub_sub_cancel_right,
    sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul, ← mul_sum, hs]
  field_simp
  ring

/-- The traceless weight of an exterior power. -/
def exteriorWeight (k : ℕ) (i : Fin N) : ℝ := firstRows k i - k / (N : ℝ)

private theorem sum_firstRows_sq (hk : k < N) : ∑ i : Fin N, firstRows k i ^ 2 = k := by
  refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) (sum_firstRows hk)
  unfold firstRows
  split_ifs <;> norm_num

/-- The minimizing value is the antisymmetric Casimir in
arXiv:hep-lat/0107007v2, (56)–(59). -/
theorem weightNumber_exteriorWeight (hk : k < N) :
    weightNumber (@exteriorWeight N k) = exteriorCasimir N k := by
  have hn : 0 < N := by omega
  have h : ∀ i j : Fin N, |firstRows k i - firstRows k j| =
      (firstRows k i - firstRows k j) * (firstRows k i - firstRows k j) := by
    intro i j
    unfold firstRows
    split_ifs <;> norm_num
  have hq : ∑ i : Fin N, firstRows k i * firstRows k i = k := by
    simpa only [sq] using sum_firstRows_sq hk
  unfold exteriorWeight
  apply mul_left_cancel₀ (show (4 : ℝ) ≠ 0 by norm_num)
  rw [four_mul_weightNumber hn (sum_firstRows hk), sum_firstRows_sq hk]
  simp only [h, pair_sum, sum_firstRows hk, hq, exteriorCasimir]
  field_simp
  ring

/-- Stability of the minimum in a prescribed central character. The proof uses
only the absence of an integer strictly between zero and one. -/
theorem exteriorCasimir_stability {z : Fin N → ℝ} (hk : k < N) (hz : Antitone z)
    (hs : ∑ i, z i = k) (hi : ∀ i, z i ≤ 0 ∨ 1 ≤ z i) :
    exteriorCasimir N k + (∑ i, (z i - firstRows k i) ^ 2) / 2 ≤
      weightNumber (fun i ↦ z i - k / (N : ℝ)) := by
  have hn : 0 < N := by omega
  have hmin := prefix_ge hk hz hs hi
  have hpair := sum_le_sum (s := univ) fun i _ ↦
    sum_le_sum (s := univ) fun j _ ↦ abs_pair_le (k := k) z i j
  rw [pair_sum, sum_firstRows hk, hs] at hpair
  have hquad : ∑ i, (z i - firstRows k i) ^ 2 =
      (∑ i, z i ^ 2) - 2 * (∑ i, firstRows k i * z i) + k := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_firstRows_sq hk,
      mul_comm (firstRows k _) (z _), ← mul_sum, mul_assoc]
  have hid : 4 * exteriorCasimir N k =
      2 * (k - (k : ℝ) ^ 2 / N) + 2 * N * k - 2 * (k : ℝ) * k := by
    unfold exteriorCasimir
    field_simp
    ring
  have hx := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ (2 : ℝ) * N)
  rw [hquad]
  linarith only [four_mul_weightNumber hn hs, hid, hpair, hx, hmin]

/-- Equality in the minimum forces the one dominant weight of the exterior power. -/
theorem eq_firstRows_of_weightNumber_le {z : Fin N → ℝ} (hk : k < N) (hz : Antitone z)
    (hs : ∑ i, z i = k) (hi : ∀ i, z i ≤ 0 ∨ 1 ≤ z i)
    (h : weightNumber (fun i ↦ z i - k / (N : ℝ)) ≤ exteriorCasimir N k) :
    z = firstRows k := by
  have he : ∑ i, (z i - firstRows k i) ^ 2 = 0 := by
    have hh := exteriorCasimir_stability hk hz hs hi
    have hnn : 0 ≤ ∑ i, (z i - firstRows k i) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  funext i
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp he i (mem_univ i)))

end LGT.RepFunctions

end
