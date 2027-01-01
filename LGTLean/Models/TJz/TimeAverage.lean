/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TJz.Correlations
import LGTLean.Net.Leakage.MazurBound

/-!
# Time averages of the spin correlations of the `t-J_z` chain

For the open `t-J_z` chain of arXiv:1910.06341v2, `sliom_0220.tex`, the time averages of the spin
correlations at infinite temperature are bounded below, as a quadratic form, by the contribution
`conjectured L i j` of the conserved spins `q_k` of the fermions, plus a further nonnegative
contribution (`exists_timeAverage`). The source conjectures (lines 994-998) that the first part is
the time average in the limit `L → ∞`.

The further part comes from the conserved quantities `q_k (N - m_k)`, where `N` is the number of
fermions and `m_k` its mean over the configurations with more than `k` fermions. They are orthogonal
to each other and to all `q_l`.
-/

open Finset Matrix Filter Topology LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

namespace LGT.TJz

variable {L : ℕ}

/-- The probability at infinite temperature that the site `j` holds the fermion `k`. With the
numbers `j + 1`, `k + 1` this is `3^{-j} 2^k binom (j-1) (k-1)` of `eq:mazur` of the source. -/
noncomputable def siteProb (j k : ℕ) : ℝ := 2 / 3 * occ j k

/-- The probability at infinite temperature of more than `k` fermions on `L` sites. -/
noncomputable def aboveProb (L k : ℕ) : ℝ :=
  ∑ n ∈ range (L + 1), occ L n * if k < n then 1 else 0

/-- The conjectured value of the time average of the correlation of the spins on the sites `i` and
`j`, the contribution of the spins `q_k` of the fermions (lines 994-998 of the source). -/
noncomputable def conjectured (L i j : ℕ) : ℝ :=
  ∑ k ∈ range L, siteProb i k * siteProb j k / aboveProb L k

/-- The mean of the deviation of the number of fermions over the configurations with more than `k`
fermions. -/
noncomputable def shift (L k : ℕ) : ℝ :=
  (∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * dev L n)) / aboveProb L k

/-- The overlap of the spin on the site `j` with the further conserved quantity for the fermion
`k`. -/
noncomputable def extra (L j k : ℕ) : ℝ := siteProb j k * (dev j k + 1 / 3 - shift L k)

/-- The mean over the time `[0, T]` of the correlation of the spins on the sites `i` and `j` at
infinite temperature, `(1 / T) ∫ tr (Sᶻ_i(τ) Sᶻ_j) dτ / 3^L`. -/
noncomputable def timeMean (t J T : ℝ) (i j : Fin L) : ℝ :=
  (1 / T) * ∫ τ in (0 : ℝ)..T,
    (trace (flow (hamiltonian L t J) τ (spinZ i) * spinZ j)).re / 3 ^ L

theorem trace_spinZ_mul_charge (j : Fin L) (k : ℕ) (f : ℕ → ℝ) :
    (trace (spinZ j * charge L k f)).re = 3 ^ L * avg fun s ↦ holds k j s * f (count s L) := by
  rw [← avg_spin_mul_fermionSpin, spinZ, charge, diagonal_mul_diagonal, trace_diagonal,
    Complex.re_sum, avg, mul_div_cancel₀ _ (by positivity)]
  exact sum_congr rfl fun s _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]

theorem trace_charge_mul_charge (k l : ℕ) (f g : ℕ → ℝ) :
    (trace (charge L k f * charge L l g)).re = 3 ^ L * if k = l then
      ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * (f n * g n)) else 0 := by
  have h := avg_fermionSpin_mul (L := L) k l fun n ↦ f n * g n
  rw [avg_count L le_rfl fun n ↦ (if k < n then 1 else 0) * (f n * g n)] at h
  rw [← h, charge, charge, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum, avg,
    mul_div_cancel₀ _ (by positivity)]
  exact sum_congr rfl fun s _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring

theorem aboveProb_nonneg (L k : ℕ) : 0 ≤ aboveProb L k :=
  sum_nonneg fun n _ ↦ mul_nonneg (occ_nonneg L n) (by split_ifs <;> simp)

theorem aboveProb_pos {k : ℕ} (hk : k < L) : 0 < aboveProb L k := by
  refine sum_pos' (fun n _ ↦ mul_nonneg (occ_nonneg L n) (by split_ifs <;> simp))
    ⟨L, mem_range.2 (Nat.lt_succ_self L), ?_⟩
  rw [ite_eq_left hk, mul_one, occ, Nat.choose_self]
  positivity

theorem sum_above_mul_shift {k : ℕ} (hk : k < L) :
    ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * (dev L n - shift L k)) = 0 := by
  have h : ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * (dev L n - shift L k)) =
      ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * dev L n) -
        shift L k * aboveProb L k := by
    rw [aboveProb, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ ↦ by ring
  rw [h, shift, div_mul_cancel₀ _ (aboveProb_pos hk).ne', sub_self]

/-- The variance of the number of fermions over the configurations with more than `k` fermions. -/
theorem sum_above_sq_le {k : ℕ} (hk : k < L) :
    ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) *
      ((dev L n - shift L k) * (dev L n - shift L k))) ≤ 2 / 9 * L := by
  have h1 : ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) *
      ((dev L n - shift L k) * (dev L n - shift L k))) =
      ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * dev L n ^ 2) -
        shift L k ^ 2 * aboveProb L k := by
    have h2 : ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * dev L n ^ 2) -
        shift L k ^ 2 * aboveProb L k = ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) *
          ((dev L n - shift L k) * (dev L n - shift L k))) + 2 * shift L k *
        ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * (dev L n - shift L k)) := by
      rw [aboveProb, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun n _ ↦ by ring
    rw [h2, sum_above_mul_shift hk, mul_zero, add_zero]
  rw [h1, ← sum_occ_mul_dev_sq]
  have h3 : 0 ≤ shift L k ^ 2 * aboveProb L k := mul_nonneg (sq_nonneg _) (aboveProb_nonneg L k)
  have h4 : ∑ n ∈ range (L + 1), occ L n * ((if k < n then 1 else 0) * dev L n ^ 2) ≤
      ∑ n ∈ range (L + 1), occ L n * dev L n ^ 2 := by
    refine sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (occ_nonneg L n)
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]; positivity
  linarith

theorem avg_holds_mul_shift (k : ℕ) (j : Fin L) :
    avg (fun s ↦ holds k j s * (dev L (count s L) - shift L k)) = extra L j k := by
  have h (s : Config L) : holds k j s * (dev L (count s L) - shift L k) =
      holds k j s * dev L (count s L) + -shift L k * holds k j s := by ring
  simp only [h]
  rw [avg_add, avg_mul_left, avg_holds_mul_dev, avg_holds, extra, siteProb]
  ring

/-- **The time averages of the spin correlations.** At infinite temperature the means of the
correlations over the time `[0, T]` converge for `T → ∞`, for all `t` and `J_z`. The matrix of the
limits exceeds the conjectured one, as a quadratic form, at least by the contribution of the
conserved quantities `q_k (N - m_k)`. -/
theorem exists_timeAverage (L : ℕ) (t J : ℝ) : ∃ A : Fin L → Fin L → ℝ,
    (∀ i j, Tendsto (fun T ↦ timeMean t J T i j) atTop (𝓝 (A i j))) ∧
    ∀ v : Fin L → ℝ,
      9 / (2 * L) * ∑ k ∈ range L, (∑ j, v j * extra L j k) ^ 2 ≤
        ∑ i, ∑ j, v i * v j * (A i j - conjectured L i j) := by
  obtain ⟨A, hA, hM⟩ := ManyBody.exists_tendsto_mean_trace
    (isHermitian_hamiltonian (L := L) t J) (X := spinZ) isHermitian_spinZ
  refine ⟨fun i j ↦ A i j / 3 ^ L, fun i j ↦ ?_, fun v ↦ ?_⟩
  · refine ((hA i j).div_const (3 ^ L)).congr fun T ↦ ?_
    rw [timeMean, intervalIntegral.integral_div, mul_div_assoc]
  have h3 : (0 : ℝ) < 3 ^ L := by positivity
  let g : Bool → ℕ → ℕ → ℝ := fun b k n ↦ if b then dev L n - shift L k else 1
  let I : Bool × ℕ → Matrix (Config L) (Config L) ℂ := fun a ↦ charge L a.2 (g a.1 a.2)
  have key := hM (univ ×ˢ range L) (I := I) (fun a _ ↦ isHermitian_charge _ _)
    (fun a _ ↦ commute_charge t J _ _) (fun a ha b _ hab ↦ by
      simp only [I]
      rw [trace_charge_mul_charge]
      split_ifs with h
      · have hk := mem_range.1 (mem_product.1 ha).2
        have h1 := sum_above_mul_shift hk
        obtain ⟨a1, k⟩ := a
        obtain ⟨b1, l⟩ := b
        simp only at h h1 hk
        subst h
        cases a1 <;> cases b1
        · exact absurd rfl hab
        · simp only [g, Bool.false_eq_true, ite_false, ite_true, one_mul]
          rw [h1, mul_zero]
        · simp only [g, Bool.false_eq_true, ite_false, ite_true, mul_one]
          rw [h1, mul_zero]
        · exact absurd rfl hab
      · rw [mul_zero]) v
  rw [sum_product, Fintype.sum_bool] at key
  -- the contribution of the spins of the fermions
  have hfalse : ∑ k ∈ range L, (∑ i, v i * (trace (spinZ i * I (false, k))).re) ^ 2 /
      (trace (I (false, k) * I (false, k))).re =
      3 ^ L * ∑ i, ∑ j, v i * v j * conjectured L i j := by
    have h1 : ∀ k ∈ range L, (∑ i, v i * (trace (spinZ i * I (false, k))).re) ^ 2 /
        (trace (I (false, k) * I (false, k))).re =
        3 ^ L * ∑ i, ∑ j, v i * v j * (siteProb i k * siteProb j k / aboveProb L k) := by
      intro k hk
      have hpos := aboveProb_pos (mem_range.1 hk)
      have e1 (i : Fin L) : (trace (spinZ i * I (false, k))).re = 3 ^ L * siteProb i k := by
        simp only [I, trace_spinZ_mul_charge, g, Bool.false_eq_true, ite_false, mul_one]
        rw [siteProb, ← avg_holds]
      have e2 : (trace (I (false, k) * I (false, k))).re = 3 ^ L * aboveProb L k := by
        simp only [I, trace_charge_mul_charge, g, Bool.false_eq_true, ite_false, ite_true, mul_one,
          aboveProb]
      have e3 : ∑ i, v i * (3 ^ L * siteProb i k) = 3 ^ L * ∑ i : Fin L, v i * siteProb i k := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ ↦ by ring
      have e4 : ∑ i : Fin L, ∑ j : Fin L,
          v i * v j * (siteProb i k * siteProb j k / aboveProb L k) =
          (∑ i : Fin L, v i * siteProb i k) ^ 2 / aboveProb L k := by
        rw [sq, sum_mul_sum, sum_div]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_div]
        exact sum_congr rfl fun j _ ↦ by ring
      simp only [e1]
      rw [e2, e3, e4]
      field_simp
    rw [sum_congr rfl h1, ← mul_sum, sum_comm]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ by rw [conjectured, mul_sum]
  -- the further contribution
  have htrue : 3 ^ L * (9 / (2 * L) * ∑ k ∈ range L, (∑ j, v j * extra L j k) ^ 2) ≤
      ∑ k ∈ range L, (∑ i, v i * (trace (spinZ i * I (true, k))).re) ^ 2 /
        (trace (I (true, k) * I (true, k))).re := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun k hk ↦ ?_
    have hkL := mem_range.1 hk
    have hL : (0 : ℝ) < L := by exact_mod_cast (Nat.zero_le k).trans_lt hkL
    have e1 (i : Fin L) : (trace (spinZ i * I (true, k))).re = 3 ^ L * extra L i k := by
      simp only [I, trace_spinZ_mul_charge, g, ite_true]
      rw [avg_holds_mul_shift]
    have e3 : ∑ i, v i * (3 ^ L * extra L i k) = 3 ^ L * ∑ i : Fin L, v i * extra L i k := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ by ring
    have hle : (trace (I (true, k) * I (true, k))).re ≤ 3 ^ L * (2 / 9 * L) := by
      simp only [I, trace_charge_mul_charge, g, ite_true]
      exact mul_le_mul_of_nonneg_left (sum_above_sq_le hkL) h3.le
    simp only [e1]
    rw [e3]
    have h0 := ManyBody.trace_mul_self_nonneg (isHermitian_charge (L := L) k (g true k))
    rcases h0.eq_or_lt with h0 | h0
    · -- the conserved quantity vanishes, and so do its overlaps
      have hz : ∀ i : Fin L, extra L i k = 0 := by
        intro i
        have hs : ∀ s : Config L, fermionSpin s k * g true k (count s L) = 0 := by
          have h1 : ∑ s : Config L, (fermionSpin s k * g true k (count s L)) ^ 2 = 0 := by
            rw [h0, charge, diagonal_mul_diagonal, trace_diagonal, Complex.re_sum]
            exact sum_congr rfl fun s _ ↦ by rw [← Complex.ofReal_mul, Complex.ofReal_re, sq]
          intro s
          exact pow_eq_zero_iff two_ne_zero |>.1
            ((sum_eq_zero_iff_of_nonneg fun s _ ↦ sq_nonneg _).1 h1 s (mem_univ s))
        rw [← avg_holds_mul_shift, ← avg_spin_mul_fermionSpin i k fun n ↦ dev L n - shift L k]
        simp only [g, ite_true] at hs
        simp [hs, avg]
      simp [hz]
    · have h1 : (3 ^ L * ∑ i : Fin L, v i * extra L i k) ^ 2 / (3 ^ L * (2 / 9 * L)) ≤
          (3 ^ L * ∑ i : Fin L, v i * extra L i k) ^ 2 / (trace (I (true, k) * I (true, k))).re :=
        div_le_div_of_nonneg_left (sq_nonneg _) h0 hle
      refine le_trans (le_of_eq ?_) h1
      field_simp
  rw [hfalse] at key
  have h4 : ∑ i, ∑ j, v i * v j * (A i j / 3 ^ L - conjectured L i j) =
      (∑ i, ∑ j, v i * v j * A i j) / 3 ^ L - ∑ i, ∑ j, v i * v j * conjectured L i j := by
    rw [sum_div, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_div, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [h4, le_sub_iff_add_le, le_div_iff₀ h3]
  linarith

/-- The lower bound of `exists_timeAverage` for the limits of the means over the time. -/
theorem le_sum_timeAverage {t J : ℝ} {A : Fin L → Fin L → ℝ}
    (hA : ∀ i j, Tendsto (fun T ↦ timeMean t J T i j) atTop (𝓝 (A i j))) (v : Fin L → ℝ) :
    9 / (2 * L) * ∑ k ∈ range L, (∑ j, v j * extra L j k) ^ 2 ≤
      ∑ i, ∑ j, v i * v j * (A i j - conjectured L i j) := by
  obtain ⟨A', hA', h⟩ := exists_timeAverage L t J
  obtain rfl : A = A' := by
    ext i j
    exact tendsto_nhds_unique (hA i j) (hA' i j)
  exact h v

/-- The site `j` can only hold the fermion `k` if there are more than `k` fermions. -/
theorem siteProb_le_aboveProb (j : Fin L) (k : ℕ) : siteProb j k ≤ aboveProb L k := by
  rw [siteProb, ← avg_holds, aboveProb, ← avg_count L le_rfl fun n ↦ if k < n then 1 else 0]
  refine avg_mono fun s ↦ ?_
  rw [← sum_holds]
  refine single_le_sum (f := fun j ↦ holds k j s) (fun i _ ↦ ?_) (mem_univ j)
  unfold holds
  split_ifs <;> simp

end LGT.TJz
