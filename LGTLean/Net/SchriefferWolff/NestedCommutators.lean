/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.AdjointSeries

/-!
# Nested commutators of power series, with majorants

Let `S(ε) = Σ_n εⁿ S_n` and `X(ε) = Σ_n εⁿ X_n` be power series with coefficients in a ring. The
coefficient of `εᵐ` in `(ad S)^k (X)` is the sum of `[S_{n_1}, … [S_{n_k}, X_j]]` over
`n_1 + … + n_k + j = m` (`ManyBody.nestedLie`). In a Banach algebra the partial sums of the norms
satisfy the bounds that hold for numbers: if `Σ_{n < M} ‖S_n‖ ρⁿ ≤ σ` and
`Σ_{n < M} ‖X_n‖ ρⁿ ≤ x`, then `Σ_{n < M} ‖(ad S)^k (X)_n‖ ρⁿ ≤ (2 σ)^k x`
(`ManyBody.sum_norm_nestedLie_le`). A power series with coefficients defined by recursion is
estimated from such bounds of its partial sums by induction on `M`, without counting terms.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `Seq3` (line 971), for the notation and for a constant `X`. The bounds are not
in the source.

## Main definitions

* `ManyBody.nestedLie` — `(ad S)^k (X)_m`.

## Main results

* `ManyBody.sum_norm_nestedLie_le`, `ManyBody.sum_norm_sum_smul_nestedLie_le` — the majorants.
* `ManyBody.norm_tsum_sub_sum_le_of_partial_sums`, `ManyBody.norm_tsum_sub_sum_le_mul_pow` — the
  remainder of a power series.
* `ManyBody.eq_of_tsum_smul_eq` — the identity theorem.
* `ManyBody.hasSum_nestedLie`, `ManyBody.hasSum_sum_smul_nestedLie` — the sum of the series.
-/

open PowerSeries Finset
open scoped Nat

namespace ManyBody

/-! ### The coefficients -/

section Def

variable {R : Type*} [Ring R]

/-- The coefficient of `εᵐ` in `(ad S)^k (X)` for `S = Σ_n εⁿ S_n` and `X = Σ_n εⁿ X_n`: the sum
of `[S_{n_1}, … [S_{n_k}, X_j]]` over `n_1 + … + n_k + j = m`. Source: arXiv:1105.0675, `Seq3`,
line 971, for a constant `X`. -/
def nestedLie (S X : ℕ → R) : ℕ → ℕ → R
  | 0, m => X m
  | k + 1, m => ∑ ij ∈ antidiagonal m, ⁅S ij.1, nestedLie S X k ij.2⁆

theorem nestedLie_zero (S X : ℕ → R) (m : ℕ) : nestedLie S X 0 m = X m := rfl

/-- `(ad S)^k (X)_m` depends on `S_0, …, S_m` and `X_0, …, X_m` only. -/
theorem nestedLie_congr {S S' X X' : ℕ → R} {m : ℕ} (h : ∀ i ≤ m, S i = S' i)
    (hX : ∀ i ≤ m, X i = X' i) (k : ℕ) : nestedLie S X k m = nestedLie S' X' k m := by
  induction k generalizing m with
  | zero => exact hX m le_rfl
  | succ k ih =>
    refine sum_congr rfl fun ij hij ↦ ?_
    have h1 := mem_antidiagonal.mp hij
    rw [h _ (by omega), ih (fun i hi ↦ h i (by omega)) fun i hi ↦ hX i (by omega)]

/-- For `S_0 = 0` the coefficient of order `m` contains at most `m` commutators. -/
theorem nestedLie_eq_zero {S : ℕ → R} (h0 : S 0 = 0) (X : ℕ → R) {k m : ℕ} (h : m < k) :
    nestedLie S X k m = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    refine sum_eq_zero fun ij hij ↦ ?_
    have h1 := mem_antidiagonal.mp hij
    rcases Nat.eq_zero_or_pos ij.1 with h2 | h2
    · rw [h2, h0, Ring.lie_def, zero_mul, mul_zero, sub_zero]
    · rw [ih (by omega), Ring.lie_def, zero_mul, mul_zero, sub_zero]

/-- For `S_0 = 0` and `X_0 = 0` the coefficient of order `m` with at least one commutator depends on
the coefficients of order less than `m` only. -/
theorem nestedLie_congr_of_lt {S S' X X' : ℕ → R} {m : ℕ} (h0 : S 0 = 0) (h0' : S' 0 = 0)
    (hX0 : X 0 = 0) (hX0' : X' 0 = 0) (h : ∀ i < m, S i = S' i) (hX : ∀ i < m, X i = X' i)
    (k : ℕ) : nestedLie S X (k + 1) m = nestedLie S' X' (k + 1) m := by
  have hz : ∀ {S X : ℕ → R}, S 0 = 0 → X 0 = 0 → ∀ k, nestedLie S X k 0 = 0 := by
    intro S X h0 hX0 k
    rcases k with _ | k
    · exact hX0
    · exact nestedLie_eq_zero h0 X (Nat.succ_pos k)
  refine sum_congr rfl fun ij hij ↦ ?_
  have h1 := mem_antidiagonal.mp hij
  rcases Nat.eq_zero_or_pos ij.1 with h2 | h2
  · rw [h2, h0, h0', Ring.lie_def, Ring.lie_def]
    simp only [zero_mul, mul_zero]
  · rcases Nat.eq_zero_or_pos ij.2 with h3 | h3
    · rw [h3, hz h0 hX0, hz h0' hX0', Ring.lie_def, Ring.lie_def]
      simp only [zero_mul, mul_zero]
    · rw [h _ (by omega), nestedLie_congr (fun i hi ↦ h i (by omega)) fun i hi ↦ hX i (by omega)]

end Def

variable {A : Type*}

/-! ### Majorants -/

/-- The partial sums of a Cauchy product of nonnegative sequences. -/
private theorem sum_antidiagonal_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hg : ∀ n, 0 ≤ g n)
    (M : ℕ) : ∑ n ∈ range M, ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2 ≤
      (∑ i ∈ range M, f i) * ∑ j ∈ range M, g j := by
  set s := {x ∈ range M ×ˢ range M | x.1 + x.2 < M}
  have h1 : ∑ n ∈ range M, ∑ ij ∈ antidiagonal n, f ij.1 * g ij.2 =
      ∑ ij ∈ s, f ij.1 * g ij.2 := by
    rw [← sum_fiberwise_of_maps_to (s := s) (t := range M) (g := fun x ↦ x.1 + x.2)
      fun x hx ↦ mem_range.mpr (mem_filter.mp hx).2]
    refine sum_congr rfl fun n hn ↦ sum_congr ?_ fun _ _ ↦ rfl
    ext x
    have := mem_range.mp hn
    simp only [s, mem_antidiagonal, mem_filter, mem_product, mem_range]
    omega
  rw [h1, sum_mul_sum, ← sum_product']
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    fun x _ _ ↦ mul_nonneg (hf _) (hg _)

section Majorant

variable [NormedRing A] {S X : ℕ → A} {ρ σ x : ℝ} {M : ℕ}

/-- The majorant of `(ad S)^k (X)`: if the partial sums of `‖S_n‖ ρⁿ` are at most `σ` and
those of `‖X_n‖ ρⁿ` at most `x`, those of `‖(ad S)^k (X)_n‖ ρⁿ` are at most `(2 σ)^k x`. -/
theorem sum_norm_nestedLie_le (hρ : 0 ≤ ρ) (hσ : ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ)
    (hx : ∑ n ∈ range M, ‖X n‖ * ρ ^ n ≤ x) (k : ℕ) :
    ∑ n ∈ range M, ‖nestedLie S X k n‖ * ρ ^ n ≤ (2 * σ) ^ k * x := by
  have hσ0 : 0 ≤ σ := (sum_nonneg fun n _ ↦ by positivity).trans hσ
  induction k with
  | zero => simpa only [pow_zero, one_mul, nestedLie_zero] using hx
  | succ k ih =>
    calc ∑ n ∈ range M, ‖nestedLie S X (k + 1) n‖ * ρ ^ n
        ≤ ∑ n ∈ range M, ∑ ij ∈ antidiagonal n,
            2 * (‖S ij.1‖ * ρ ^ ij.1) * (‖nestedLie S X k ij.2‖ * ρ ^ ij.2) := by
          refine sum_le_sum fun n _ ↦ ?_
          rw [nestedLie]
          refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
          rw [sum_mul]
          refine sum_le_sum fun ij hij ↦ ?_
          rw [← mem_antidiagonal.mp hij, pow_add]
          refine (mul_le_mul_of_nonneg_right (norm_lie_le _ _) (by positivity)).trans_eq ?_
          ring
      _ ≤ (∑ i ∈ range M, 2 * (‖S i‖ * ρ ^ i)) *
            ∑ j ∈ range M, ‖nestedLie S X k j‖ * ρ ^ j :=
          sum_antidiagonal_le (f := fun i ↦ 2 * (‖S i‖ * ρ ^ i))
            (g := fun j ↦ ‖nestedLie S X k j‖ * ρ ^ j) (fun _ ↦ by positivity)
            (fun _ ↦ by positivity) M
      _ ≤ 2 * σ * ((2 * σ) ^ k * x) := by
          rw [← mul_sum]
          gcongr
      _ = (2 * σ) ^ (k + 1) * x := by ring

/-- The majorant of `Σ_k c_k (ad S)^k (X)`, for a bound `B` of the sums `Σ_k |c_k| (2 σ)^k`. -/
theorem sum_norm_sum_smul_nestedLie_le [NormedAlgebra ℂ A] (hρ : 0 ≤ ρ)
    (hσ : ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ) (hx : ∑ n ∈ range M, ‖X n‖ * ρ ^ n ≤ x) {c : ℕ → ℝ}
    {B : ℝ} (hc : ∑ k ∈ range M, |c k| * (2 * σ) ^ k ≤ B) :
    ∑ n ∈ range M, ‖∑ k ∈ range (n + 1), (c k : ℂ) • nestedLie S X k n‖ * ρ ^ n ≤ B * x := by
  have hx0 : 0 ≤ x := (sum_nonneg fun n _ ↦ by positivity).trans hx
  calc ∑ n ∈ range M, ‖∑ k ∈ range (n + 1), (c k : ℂ) • nestedLie S X k n‖ * ρ ^ n
      ≤ ∑ n ∈ range M, ∑ k ∈ range M, |c k| * (‖nestedLie S X k n‖ * ρ ^ n) := by
        refine sum_le_sum fun n hn ↦ ?_
        have h1 : ‖∑ k ∈ range (n + 1), (c k : ℂ) • nestedLie S X k n‖ ≤
            ∑ k ∈ range M, |c k| * ‖nestedLie S X k n‖ := by
          refine (norm_sum_le _ _).trans ?_
          refine (sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hn))
            fun _ _ _ ↦ norm_nonneg _).trans_eq (sum_congr rfl fun k _ ↦ ?_)
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq ?_
        rw [sum_mul]
        exact sum_congr rfl fun k _ ↦ mul_assoc _ _ _
    _ = ∑ k ∈ range M, |c k| * ∑ n ∈ range M, ‖nestedLie S X k n‖ * ρ ^ n := by
        rw [sum_comm]
        exact sum_congr rfl fun k _ ↦ (mul_sum _ _ _).symm
    _ ≤ ∑ k ∈ range M, |c k| * ((2 * σ) ^ k * x) :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (sum_norm_nestedLie_le hρ hσ hx k)
          (abs_nonneg _)
    _ = (∑ k ∈ range M, |c k| * (2 * σ) ^ k) * x := by
        rw [sum_mul]
        exact sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
    _ ≤ B * x := by gcongr

/-- The partial sums of the majorant of a series `Σ_k c_k x^k` with `0 ≤ x ≤ 1` are at most
`Σ_k |c_k|`. -/
theorem sum_abs_mul_pow_le_tsum {c : ℕ → ℝ} {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hc : Summable fun k ↦ |c k|) (M : ℕ) : ∑ k ∈ range M, |c k| * x ^ k ≤ ∑' k, |c k| :=
  (sum_le_sum fun _ _ ↦ mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ h0 h1)).trans
    (hc.sum_le_tsum _ fun _ _ ↦ abs_nonneg _)

/-- The partial sums of the norms of a constant power series `X`. -/
theorem sum_norm_single_le (hρ : 0 ≤ ρ) (Y : A) (M : ℕ) :
    ∑ n ∈ range M, ‖(Pi.single 0 Y : ℕ → A) n‖ * ρ ^ n ≤ ‖Y‖ := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ M))
    fun _ _ _ ↦ by positivity).trans_eq ?_
  rw [sum_range_succ', Pi.single_eq_same, pow_zero, mul_one,
    sum_eq_zero fun n _ ↦ by rw [Pi.single_eq_of_ne (Nat.succ_ne_zero n), norm_zero, zero_mul],
    zero_add]

/-- The value of a constant power series. -/
theorem tsum_smul_single [NormedAlgebra ℂ A] (ε : ℂ) (Y : A) :
    ∑' n, ε ^ n • (Pi.single 0 Y : ℕ → A) n = Y := by
  rw [tsum_eq_single 0 fun n hn ↦ by rw [Pi.single_eq_of_ne hn, smul_zero], Pi.single_eq_same,
    pow_zero, one_smul]

end Majorant

/-! ### Sums of the series -/

section Tail

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : ℕ → E} {ε : ℂ} {ρ C c : ℝ}

private theorem pow_le_tail {t : ℝ} (ht : 0 ≤ t) (htρ : t ≤ ρ) {N n : ℕ} (hn : N ≤ n) :
    t ^ n ≤ (t / ρ) ^ N * ρ ^ n := by
  rcases ht.eq_or_lt with rfl | ht'
  · rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [Nat.le_zero.mp hn]
    · rw [zero_pow h.ne']
      positivity
  · have hρ : 0 < ρ := ht'.trans_le htρ
    have h1 : t ^ n = (t / ρ) ^ n * ρ ^ n := by rw [← mul_pow, div_mul_cancel₀ _ hρ.ne']
    rw [h1]
    gcongr ?_ * _
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one hρ).mpr htρ) hn

variable (hx : ∀ M, ∑ n ∈ range M, ‖x n‖ * ρ ^ n ≤ C)
include hx

theorem summable_norm_smul_of_partial_sums (hε : ‖ε‖ ≤ ρ) : Summable fun n ↦ ‖ε ^ n • x n‖ := by
  have hρ := (norm_nonneg ε).trans hε
  refine (summable_of_sum_range_le (fun n ↦ by positivity) hx).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [norm_smul, norm_pow, mul_comm]
  gcongr

variable [CompleteSpace E]

/-- The remainder of a power series after `N` terms, from a bound of the partial sums at `ρ`. -/
theorem norm_tsum_sub_sum_le_of_partial_sums (hε : ‖ε‖ ≤ ρ) (N : ℕ) :
    ‖∑' n, ε ^ n • x n - ∑ n ∈ range N, ε ^ n • x n‖ ≤ (‖ε‖ / ρ) ^ N * C := by
  have hρ := (norm_nonneg ε).trans hε
  have h1 := (summable_norm_smul_of_partial_sums hx hε).of_norm
  rw [← h1.sum_add_tsum_nat_add N, add_sub_cancel_left]
  have h2 : ∀ M, ∑ n ∈ range M, ‖x (n + N)‖ * ρ ^ (n + N) ≤ C := fun M ↦ by
    refine le_trans ?_ (hx (N + M))
    rw [sum_range_add]
    simp only [add_comm N]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ ↦ by positivity)
  have h3 := summable_of_sum_range_le (fun n ↦ by positivity) h2
  refine (tsum_of_norm_bounded (h3.hasSum.mul_left ((‖ε‖ / ρ) ^ N)) fun n ↦ ?_).trans ?_
  · rw [norm_smul, norm_pow, mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_tail (norm_nonneg ε) hε (Nat.le_add_left N n))
      (norm_nonneg _)
  · gcongr
    exact h3.tsum_le_of_sum_range_le h2

omit hx in
/-- The remainder after `N` terms, when the partial sums are bounded by `C` for every `ρ` with
`c ρ ≤ 1`. -/
theorem norm_tsum_sub_sum_le_mul_pow (hc : 0 ≤ c)
    (hx : ∀ ρ, 0 ≤ ρ → c * ρ ≤ 1 → ∀ M, ∑ n ∈ range M, ‖x n‖ * ρ ^ n ≤ C)
    (hε : c * ‖ε‖ ≤ 1) (N : ℕ) :
    ‖∑' n, ε ^ n • x n - ∑ n ∈ range N, ε ^ n • x n‖ ≤ (c * ‖ε‖) ^ N * C := by
  rcases hc.eq_or_lt with rfl | hc'
  · have h1 : Filter.Tendsto (fun ρ : ℝ ↦ (‖ε‖ / ρ) ^ N * C) Filter.atTop
        (nhds (0 ^ N * C)) :=
      ((tendsto_const_nhds.div_atTop Filter.tendsto_id).pow N).mul_const C
    rw [zero_mul]
    refine ge_of_tendsto h1 ?_
    filter_upwards [Filter.eventually_ge_atTop ‖ε‖] with ρ hρ
    exact norm_tsum_sub_sum_le_of_partial_sums
      (hx ρ ((norm_nonneg ε).trans hρ) (by simp)) hρ N
  · have h1 : ‖ε‖ ≤ c⁻¹ := by
      rw [← one_div, le_div_iff₀ hc', mul_comm]
      exact hε
    have h2 := norm_tsum_sub_sum_le_of_partial_sums
      (hx c⁻¹ (by positivity) (mul_inv_cancel₀ hc'.ne').le) h1 N
    rwa [div_inv_eq_mul, mul_comm ‖ε‖] at h2

/-- **Identity theorem**: two power series with bounded partial sums of the norms at some `ρ > 0`
and equal sums for `|ε| ≤ ρ` have equal coefficients. -/
theorem eq_of_tsum_smul_eq {y : ℕ → E} {C' : ℝ} (hρ : 0 < ρ)
    (hy : ∀ M, ∑ n ∈ range M, ‖y n‖ * ρ ^ n ≤ C')
    (h : ∀ ε : ℂ, ‖ε‖ ≤ ρ → ∑' n, ε ^ n • x n = ∑' n, ε ^ n • y n) : x = y := by
  set z : ℕ → E := fun n ↦ x n - y n with hz
  have hzs : ∀ M, ∑ n ∈ range M, ‖z n‖ * ρ ^ n ≤ C + C' := fun M ↦ by
    refine le_trans ?_ (add_le_add (hx M) (hy M))
    rw [← sum_add_distrib]
    refine sum_le_sum fun n _ ↦ ?_
    rw [← add_mul]
    gcongr
    exact norm_sub_le _ _
  have hC : 0 ≤ C + C' := by simpa using hzs 0
  have hz0 : ∀ ε : ℂ, ‖ε‖ ≤ ρ → ∑' n, ε ^ n • z n = 0 := fun ε hε ↦ by
    simp only [hz, smul_sub]
    rw [(summable_norm_smul_of_partial_sums hx hε).of_norm.tsum_sub
      (summable_norm_smul_of_partial_sums hy hε).of_norm, h ε hε, sub_self]
  have key : ∀ n, z n = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have h1 : ∀ t : ℝ, 0 < t → t ≤ ρ → ‖z n‖ ≤ t * ((C + C') / ρ ^ (n + 1)) := fun t ht htρ ↦ by
        have hεn : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
        have h2 := norm_tsum_sub_sum_le_of_partial_sums hzs (ε := t) (hεn.trans_le htρ) (n + 1)
        rw [hz0 _ (hεn.trans_le htρ), sum_range_succ, sum_eq_zero fun i hi ↦ by
          rw [ih i (mem_range.mp hi), smul_zero], zero_add, zero_sub, norm_neg, norm_smul,
          norm_pow, hεn, div_pow] at h2
        refine le_of_mul_le_mul_left (h2.trans_eq ?_) (pow_pos ht n)
        rw [pow_succ t]
        field_simp
      have h3 : Filter.Tendsto (fun t : ℝ ↦ t * ((C + C') / ρ ^ (n + 1)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * ((C + C') / ρ ^ (n + 1)))) :=
        (Filter.tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
      rw [zero_mul] at h3
      refine norm_le_zero_iff.mp (ge_of_tendsto h3 ?_)
      filter_upwards [Ioc_mem_nhdsGT hρ] with t ht
      exact h1 t ht.1 ht.2
  exact funext fun n ↦ sub_eq_zero.mp (key n)

end Tail

section Sums

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {S X : ℕ → A} {ρ σ x : ℝ}
  {ε : ℂ}

/-- `Σ_n εⁿ (ad S)^k (X)_n` is the `k`-fold commutator of `Σ_n εⁿ X_n` with `Σ_n εⁿ S_n`. Source:
arXiv:1105.0675, `Seq3`, line 971. -/
theorem hasSum_nestedLie (hS : ∀ M, ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ)
    (hX : ∀ M, ∑ n ∈ range M, ‖X n‖ * ρ ^ n ≤ x) (hε : ‖ε‖ ≤ ρ) (k : ℕ) :
    HasSum (fun n ↦ ε ^ n • nestedLie S X k n)
      ((adMap (∑' n, ε ^ n • S n) ^ k) (∑' n, ε ^ n • X n)) := by
  have hρ := (norm_nonneg ε).trans hε
  have hsS := summable_norm_smul_of_partial_sums hS hε
  induction k with
  | zero => exact (summable_norm_smul_of_partial_sums hX hε).of_norm.hasSum
  | succ k ih =>
    have hsN := summable_norm_smul_of_partial_sums
      (fun M ↦ sum_norm_nestedLie_le hρ (hS M) (hX M) k) hε
    have h1 := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsS hsN).of_norm.hasSum
    have h2 := (summable_norm_sum_mul_antidiagonal_of_summable_norm hsN hsS).of_norm.hasSum
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsS hsN] at h1
    rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsN hsS] at h2
    rw [pow_succ', mul_apply_eq_comp, adMap_apply, Ring.lie_def, ← ih.tsum_eq]
    refine (h1.sub h2).congr_fun fun n ↦ ?_
    rw [nestedLie, smul_sum, ← Nat.sum_antidiagonal_swap (n := n)
      (f := fun ij ↦ ε ^ ij.1 • nestedLie S X k ij.1 * ε ^ ij.2 • S ij.2), ← sum_sub_distrib]
    refine sum_congr rfl fun ij hij ↦ ?_
    rw [← mem_antidiagonal.mp hij, Prod.fst_swap, Prod.snd_swap, smul_mul_smul_comm,
      smul_mul_smul_comm, ← pow_add, ← pow_add, add_comm ij.2, Ring.lie_def, smul_sub]

/-- **Rearrangement.** A power series `f` in the commutator with `Σ_n εⁿ S_n`, sorted by powers
of `ε`. Source: arXiv:1105.0675, `Seq2` and `Heff`, lines 966–985. -/
theorem hasSum_sum_smul_nestedLie (h0 : S 0 = 0)
    (hS : ∀ M, ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ) (hσ : 2 * σ ≤ 1)
    (hX : ∀ M, ∑ n ∈ range M, ‖X n‖ * ρ ^ n ≤ x) (hε : ‖ε‖ ≤ ρ) {f : PowerSeries ℝ}
    (hf : IsAbsSummable f) :
    HasSum (fun n ↦ ε ^ n • ∑ k ∈ range (n + 1), ((coeff k f : ℝ) : ℂ) • nestedLie S X k n)
      (evalSeries f (adMap (∑' n, ε ^ n • S n)) (∑' n, ε ^ n • X n)) := by
  have hρ := (norm_nonneg ε).trans hε
  have hσ0 : 0 ≤ σ := by simpa using hS 0
  have hx0 : 0 ≤ x := by simpa using hX 0
  have hT : ‖∑' n, ε ^ n • S n‖ ≤ 1 / 2 := by
    have := norm_tsum_sub_sum_le_of_partial_sums hS hε 0
    rw [range_zero, sum_empty, sub_zero, pow_zero, one_mul] at this
    linarith
  set F : ℕ × ℕ → A := fun kn ↦ ((coeff kn.1 f : ℝ) : ℂ) • ε ^ kn.2 • nestedLie S X kn.1 kn.2
  have hN : ∀ k M, ∑ n ∈ range M, ‖nestedLie S X k n‖ * ρ ^ n ≤ x := fun k M ↦
    (sum_norm_nestedLie_le hρ (hS M) (hX M) k).trans
      (mul_le_of_le_one_left hx0 (pow_le_one₀ (by positivity) hσ))
  have hsum : ∀ k, Summable fun n ↦ ‖ε ^ n • nestedLie S X k n‖ := fun k ↦
    summable_norm_smul_of_partial_sums (hN k) hε
  have hF : ∀ k n, ‖F (k, n)‖ = |coeff k f| * ‖ε ^ n • nestedLie S X k n‖ := fun k n ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hFs : Summable fun kn ↦ ‖F kn‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun k ↦ ?_, ?_⟩
    · simp only [hF]
      exact (hsum k).mul_left _
    · refine (hf.mul_right x).of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        fun k ↦ ?_
      simp only [hF]
      rw [tsum_mul_left]
      gcongr
      refine (hsum k).tsum_le_of_sum_range_le fun M ↦ le_trans (sum_le_sum fun n _ ↦ ?_) (hN k M)
      rw [norm_smul, norm_pow, mul_comm]
      gcongr
  have h1 : HasSum F (evalSeries f (adMap (∑' n, ε ^ n • S n)) (∑' n, ε ^ n • X n)) := by
    have h2 := hFs.of_norm.hasSum
    have h3 := h2.prod_fiberwise fun k ↦ (hasSum_nestedLie hS hX hε k).const_smul
      ((coeff k f : ℝ) : ℂ)
    rwa [h3.unique (hasSum_evalSeries_adMap hT hf _)] at h2
  have h4 : HasSum (F ∘ Prod.swap)
      (evalSeries f (adMap (∑' n, ε ^ n • S n)) (∑' n, ε ^ n • X n)) :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h1
  refine h4.prod_fiberwise fun n ↦ ?_
  have h5 : ∀ k ∉ range (n + 1), (F ∘ Prod.swap) (n, k) = 0 := fun k hk ↦ by
    change ((coeff k f : ℝ) : ℂ) • ε ^ n • nestedLie S X k n = 0
    rw [nestedLie_eq_zero h0 X (by simpa using hk), smul_zero, smul_zero]
  have h6 : HasSum (fun k ↦ (F ∘ Prod.swap) (n, k))
      (∑ k ∈ range (n + 1), (F ∘ Prod.swap) (n, k)) := hasSum_sum_of_ne_finset_zero h5
  convert h6 using 1
  rw [smul_sum]
  exact sum_congr rfl fun k _ ↦ smul_comm _ _ _

end Sums

end ManyBody
