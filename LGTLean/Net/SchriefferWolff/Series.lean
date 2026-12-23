/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.GapInverse

/-!
# The Schrieffer–Wolff series, to every order, with its radius of convergence

Let `p₀` be a projection in a C*-algebra, `δ` a closed derivation, to be read as `[H₀, ·]` with a
bounded or an unbounded `H₀`, and `L` an inverse of `δ` on the elements block-off-diagonal with
respect to `p₀`, with `‖L X‖ ≤ κ ‖X‖` (`ManyBody.IsDerivationInverse`). Let `D` be block-diagonal
and `W` block-off-diagonal, both of norm at most `v`. The generator and the block-diagonalized
operator are constructed as power series,

`S(ε) = Σ_n εⁿ S_n`, `S_0 = 0`,
`S_{n+1} = L (-[D, S_n] + Σ_k a_k (ad S)^k (W)_n)`,

`e^{S(ε)} (H₀ + ε (D + W)) e^{-S(ε)} = H₀ + ε D + Σ_n εⁿ⁺¹ Σ_k b_k (ad S)^k (W)_n`,

which without `H₀` reads `δ(e^S) = e^S ε (D + W) - (ε D + Σ …) e^S`
(`ManyBody.exp_generatorSeries_mem_graph`),
where `a_k`, `b_k` are the Taylor coefficients of `x coth x` and `tanh (x / 2)` and
`(ad S)^k (W)_n` is the sum of `[S_{n_1}, … [S_{n_k}, W]]` over `n_1 + … + n_k = n`.

* **Radius.** The series converge absolutely for `5 κ v |ε| ≤ 1`, and `‖S(ε)‖ ≤ 1 / 2` there. For
  a gap `Δ` and `κ = 1 / Δ` the condition is `‖ε V‖ ≤ Δ / 5`.
* **Truncation.** With `q = 5 κ v |ε| ≤ 1`, the error of `S` after the order `N` is at most
  `q^{N+1} / 2`, and that of the block-diagonalized operator after the order `N + 1` is at most
  `(5 / 8) |ε| v q^{N+1}`.

The proof bounds the partial sums `σ_N = Σ_{n ≤ N} ‖S_n‖ ρⁿ` directly from the recursion:
`2 σ_N ≤ 1` implies `σ_{N+1} ≤ ρ κ v (2 σ_N + Σ_k |a_k| (2 σ_N)^k) ≤ (5 / 2) ρ κ v`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `Seq1`–`Heff` (lines 948–985), and the convergence lemma of the subsection
`subs:convergence` (line 1225). The source continues the spectral projection analytically and
obtains the radius `ε_c / (8 (1 + 2 |I₀| / (π Δ)))` with `ε_c = Δ / (2 ‖V‖)`, at most
`Δ / (16 ‖V‖)` and decreasing with the width `|I₀|` of the interval. The radius proved here,
`Δ / (5 ‖V‖)`, does not depend on the width. The source gives no truncation error in this
subsection.

## Main definitions

* `ManyBody.nestedLie` — `(ad S)^k (W)_n`.
* `ManyBody.generatorCoeff` — `S_n`.
* `ManyBody.transformedCoeff` — the coefficients of the block-diagonalized operator.

## Main results

* `ManyBody.sum_norm_generatorCoeff_le` — the bound of the partial sums.
* `ManyBody.exp_generatorSeries_mem_graph` — the block-diagonalization, for a closed derivation.
* `ManyBody.exp_generatorSeries_conj` — the same for an element `H₀`.
* `ManyBody.norm_generatorSeries_sub_sum_le`, `ManyBody.norm_transformed_sub_sum_le` — the
  truncation errors.
-/

open PowerSeries Finset
open scoped Nat

namespace ManyBody

/-! ### The recursion -/

section Def

variable {R : Type*} [Ring R]

/-- The coefficient of `εᵐ` in `(ad S)^k (X)` for `S = Σ_n εⁿ S_n`: the sum of
`[S_{n_1}, … [S_{n_k}, X]]` over `n_1 + … + n_k = m`. Source: arXiv:1105.0675, `Seq3`,
line 971. -/
def nestedLie (S : ℕ → R) (X : R) : ℕ → ℕ → R
  | 0, m => if m = 0 then X else 0
  | k + 1, m => ∑ ij ∈ antidiagonal m, ⁅S ij.1, nestedLie S X k ij.2⁆

/-- `(ad S)^k (X)_m` depends on `S_0, …, S_m` only. -/
theorem nestedLie_congr {S S' : ℕ → R} {m : ℕ} (h : ∀ i ≤ m, S i = S' i) (X : R) (k : ℕ) :
    nestedLie S X k m = nestedLie S' X k m := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    refine sum_congr rfl fun ij hij ↦ ?_
    have h1 := mem_antidiagonal.mp hij
    rw [h _ (by omega), ih fun i hi ↦ h i (by omega)]

/-- For `S_0 = 0` the coefficient of order `m` contains at most `m` commutators. -/
theorem nestedLie_eq_zero {S : ℕ → R} (h0 : S 0 = 0) (X : R) {k m : ℕ} (h : m < k) :
    nestedLie S X k m = 0 := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    refine sum_eq_zero fun ij hij ↦ ?_
    have h1 := mem_antidiagonal.mp hij
    rcases Nat.eq_zero_or_pos ij.1 with h2 | h2
    · rw [h2, h0, Ring.lie_def, zero_mul, mul_zero, sub_zero]
    · rw [ih (by omega), Ring.lie_def, zero_mul, mul_zero, sub_zero]

/-- An odd number of commutators with block-off-diagonal elements maps block-off-diagonal
elements to block-diagonal ones, and an even number to block-off-diagonal ones. -/
theorem nestedLie_parity {p : R} {S : ℕ → R} {X : R} (hS : ∀ n, IsOffDiag p (S n))
    (hX : IsOffDiag p X) (k m : ℕ) :
    (Even k → IsOffDiag p (nestedLie S X k m)) ∧ (Odd k → Commute p (nestedLie S X k m)) := by
  induction k generalizing m with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    rw [nestedLie]
    split_ifs
    exacts [hX, isOffDiag_zero]
  | succ k ih =>
    refine ⟨fun h ↦ isOffDiag_sum fun ij _ ↦ (hS _).lie ((ih _).2 ?_), fun h ↦
      Commute.sum_right _ _ _ fun ij _ ↦ (hS _).commute_lie ((ih _).1 ?_)⟩
    · rwa [Nat.even_add_one, Nat.not_even_iff_odd] at h
    · rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at h

end Def

variable {A : Type*}

section Coeff

variable [NormedRing A] [NormedAlgebra ℂ A]

/-- **The coefficients `S_n` of the generator**: `S_0 = 0` and
`S_{n+1} = L (-[D, S_n] + Σ_k a_k (ad S)^k (W)_n)`. The right-hand side involves `S_0, …, S_n`
only, see `ManyBody.generatorCoeff_succ`. Source: arXiv:1105.0675, `Seq2`, line 966. -/
noncomputable def generatorCoeff (L : A →L[ℂ] A) (D W : A) : ℕ → A
  | 0 => 0
  | n + 1 => L (-⁅D, generatorCoeff L D W n⁆ + ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
      nestedLie (fun i ↦ if _h : i < n + 1 then generatorCoeff L D W i else 0) W k n)

theorem generatorCoeff_zero (L : A →L[ℂ] A) (D W : A) : generatorCoeff L D W 0 = 0 := by
  rw [generatorCoeff]

theorem generatorCoeff_succ (L : A →L[ℂ] A) (D W : A) (n : ℕ) :
    generatorCoeff L D W (n + 1) = L (-⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) • nestedLie (generatorCoeff L D W) W k n) := by
  rw [generatorCoeff]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [nestedLie_congr fun i hi ↦ dite_eq_left (Nat.lt_succ_of_le hi)]

/-- **The coefficients of the block-diagonalized operator** in excess of `H₀ + ε D`: the
coefficient of `εⁿ⁺¹` is `Σ_k b_k (ad S)^k (W)_n`. Source: arXiv:1105.0675, `Heff`, line 981. -/
noncomputable def transformedCoeff (L : A →L[ℂ] A) (D W : A) (n : ℕ) : A :=
  ∑ k ∈ range (n + 1), (tanhCoeff k : ℂ) • nestedLie (generatorCoeff L D W) W k n

/-- The generator `S(ε) = Σ_n εⁿ S_n`. -/
noncomputable def generatorSeries (L : A →L[ℂ] A) (D W : A) (ε : ℂ) : A :=
  ∑' n, ε ^ n • generatorCoeff L D W n

end Coeff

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

variable [NormedRing A] {S : ℕ → A} {X : A} {ρ σ : ℝ} {M : ℕ}

/-- The majorant of `(ad S)^k (X)`: if the partial sums of `‖S_n‖ ρⁿ` are at most `σ`, those of
`‖(ad S)^k (X)_n‖ ρⁿ` are at most `(2 σ)^k ‖X‖`. -/
theorem sum_norm_nestedLie_le (hρ : 0 ≤ ρ) (hσ : ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ) (k : ℕ) :
    ∑ n ∈ range M, ‖nestedLie S X k n‖ * ρ ^ n ≤ (2 * σ) ^ k * ‖X‖ := by
  have hσ0 : 0 ≤ σ := (sum_nonneg fun n _ ↦ by positivity).trans hσ
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ M))
      fun _ _ _ ↦ by positivity).trans ?_
    rw [sum_range_succ', sum_eq_zero fun n _ ↦ by simp [nestedLie]]
    simp [nestedLie]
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
      _ ≤ 2 * σ * ((2 * σ) ^ k * ‖X‖) := by
          rw [← mul_sum]
          gcongr
      _ = (2 * σ) ^ (k + 1) * ‖X‖ := by ring

/-- The majorant of `Σ_k c_k (ad S)^k (X)` for a summable sequence `c`. -/
theorem sum_norm_sum_smul_nestedLie_le [NormedAlgebra ℂ A] (hρ : 0 ≤ ρ)
    (hσ : ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ) (hσ' : 2 * σ ≤ 1) {c : ℕ → ℝ}
    (hc : Summable fun k ↦ |c k|) :
    ∑ n ∈ range M, ‖∑ k ∈ range (n + 1), (c k : ℂ) • nestedLie S X k n‖ * ρ ^ n ≤
      (∑' k, |c k|) * ‖X‖ := by
  have hσ0 : 0 ≤ σ := (sum_nonneg fun n _ ↦ by positivity).trans hσ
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
    _ ≤ ∑ k ∈ range M, |c k| * ‖X‖ := by
        refine sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact (sum_norm_nestedLie_le hρ hσ k).trans
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) hσ'))
    _ ≤ (∑' k, |c k|) * ‖X‖ := by
        rw [← sum_mul]
        gcongr
        exact hc.sum_le_tsum _ fun _ _ ↦ abs_nonneg _

variable [NormedAlgebra ℂ A] {L : A →L[ℂ] A} {D W : A} {κ v : ℝ}

/-- **The bound of the generator**: for `5 κ v ρ ≤ 1` the partial sums of `‖S_n‖ ρⁿ` are at most
`(5 / 2) κ v ρ ≤ 1 / 2`. -/
theorem sum_norm_generatorCoeff_le (hκ : 0 ≤ κ) (hL : ∀ X, ‖L X‖ ≤ κ * ‖X‖) (hD : ‖D‖ ≤ v)
    (hW : ‖W‖ ≤ v) (hρ : 0 ≤ ρ) (h : 5 * κ * v * ρ ≤ 1) (M : ℕ) :
    ∑ n ∈ range M, ‖generatorCoeff L D W n‖ * ρ ^ n ≤ 5 / 2 * κ * v * ρ := by
  have hv : 0 ≤ v := (norm_nonneg _).trans hD
  induction M with
  | zero =>
    rw [range_zero, sum_empty]
    positivity
  | succ M ih =>
    rw [sum_range_succ', generatorCoeff_zero, norm_zero, zero_mul, add_zero]
    have h1 := sum_norm_sum_smul_nestedLie_le (X := W) hρ ih (by linarith) summable_abs_cothCoeff
    calc ∑ n ∈ range M, ‖generatorCoeff L D W (n + 1)‖ * ρ ^ (n + 1)
        ≤ ∑ n ∈ range M, κ * ρ * (2 * v * (‖generatorCoeff L D W n‖ * ρ ^ n) +
            ‖∑ k ∈ range (n + 1), (cothCoeff k : ℂ) • nestedLie (generatorCoeff L D W) W k n‖ *
              ρ ^ n) := by
          refine sum_le_sum fun n _ ↦ ?_
          have h2 : ‖generatorCoeff L D W (n + 1)‖ ≤ κ * (2 * v * ‖generatorCoeff L D W n‖ +
              ‖∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
                nestedLie (generatorCoeff L D W) W k n‖) := by
            rw [generatorCoeff_succ]
            refine (hL _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hκ)
            rw [norm_neg]
            gcongr
            refine (norm_lie_le _ _).trans ?_
            gcongr
          refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
          ring
      _ = κ * ρ * (2 * v * ∑ n ∈ range M, ‖generatorCoeff L D W n‖ * ρ ^ n +
            ∑ n ∈ range M, ‖∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
              nestedLie (generatorCoeff L D W) W k n‖ * ρ ^ n) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ κ * ρ * (2 * v * (1 / 2) + 3 / 2 * v) := by
          have h3 : ∑ n ∈ range M, ‖generatorCoeff L D W n‖ * ρ ^ n ≤ 1 / 2 := by linarith
          have h4 := h1.trans (mul_le_mul tsum_abs_cothCoeff_le hW (norm_nonneg _) (by norm_num))
          gcongr
      _ = 5 / 2 * κ * v * ρ := by ring

/-- The bound of the coefficients of the block-diagonalized operator: for `5 κ v ρ ≤ 1` the
partial sums of their norms times `ρⁿ` are at most `(5 / 8) v`. -/
theorem sum_norm_transformedCoeff_le (hκ : 0 ≤ κ) (hL : ∀ X, ‖L X‖ ≤ κ * ‖X‖) (hD : ‖D‖ ≤ v)
    (hW : ‖W‖ ≤ v) (hρ : 0 ≤ ρ) (h : 5 * κ * v * ρ ≤ 1) (M : ℕ) :
    ∑ n ∈ range M, ‖transformedCoeff L D W n‖ * ρ ^ n ≤ 5 / 8 * v :=
  (sum_norm_sum_smul_nestedLie_le hρ (sum_norm_generatorCoeff_le hκ hL hD hW hρ h M)
    (by linarith) summable_abs_tanhCoeff).trans
    (mul_le_mul tsum_abs_tanhCoeff_le hW (norm_nonneg _) (by norm_num))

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

end Tail

section Sums

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {S : ℕ → A} {X : A} {ρ σ : ℝ}
  {ε : ℂ}

/-- `Σ_n εⁿ (ad S)^k (X)_n` is the `k`-fold commutator of `X` with `Σ_n εⁿ S_n`. Source:
arXiv:1105.0675, `Seq3`, line 971. -/
theorem hasSum_nestedLie (hS : ∀ M, ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ) (hε : ‖ε‖ ≤ ρ) (k : ℕ) :
    HasSum (fun n ↦ ε ^ n • nestedLie S X k n) ((adMap (∑' n, ε ^ n • S n) ^ k) X) := by
  have hρ := (norm_nonneg ε).trans hε
  have hsS := summable_norm_smul_of_partial_sums hS hε
  induction k with
  | zero =>
    have h1 := hasSum_ite_eq (β := ℕ) 0 X
    refine h1.congr_fun fun n ↦ ?_
    rw [nestedLie]
    split_ifs with h
    · rw [h, pow_zero, one_smul]
    · rw [smul_zero]
  | succ k ih =>
    have hsN := summable_norm_smul_of_partial_sums
      (fun M ↦ sum_norm_nestedLie_le (X := X) hρ (hS M) k) hε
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
    (hS : ∀ M, ∑ n ∈ range M, ‖S n‖ * ρ ^ n ≤ σ) (hσ : 2 * σ ≤ 1) (hε : ‖ε‖ ≤ ρ) {f : ℝ⟦X⟧}
    (hf : IsAbsSummable f) :
    HasSum (fun n ↦ ε ^ n • ∑ k ∈ range (n + 1), ((coeff k f : ℝ) : ℂ) • nestedLie S X k n)
      (evalSeries f (adMap (∑' n, ε ^ n • S n)) X) := by
  have hρ := (norm_nonneg ε).trans hε
  have hσ0 : 0 ≤ σ := by simpa using hS 0
  have hT : ‖∑' n, ε ^ n • S n‖ ≤ 1 / 2 := by
    have := norm_tsum_sub_sum_le_of_partial_sums hS hε 0
    rw [range_zero, sum_empty, sub_zero, pow_zero, one_mul] at this
    linarith
  set F : ℕ × ℕ → A := fun kn ↦ ((coeff kn.1 f : ℝ) : ℂ) • ε ^ kn.2 • nestedLie S X kn.1 kn.2
  have hN : ∀ k M, ∑ n ∈ range M, ‖nestedLie S X k n‖ * ρ ^ n ≤ ‖X‖ := fun k M ↦
    (sum_norm_nestedLie_le hρ (hS M) k).trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (by positivity) hσ))
  have hsum : ∀ k, Summable fun n ↦ ‖ε ^ n • nestedLie S X k n‖ := fun k ↦
    summable_norm_smul_of_partial_sums (hN k) hε
  have hF : ∀ k n, ‖F (k, n)‖ = |coeff k f| * ‖ε ^ n • nestedLie S X k n‖ := fun k n ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  have hFs : Summable fun kn ↦ ‖F kn‖ := by
    refine (summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun k ↦ ?_, ?_⟩
    · simp only [hF]
      exact (hsum k).mul_left _
    · refine (hf.mul_right ‖X‖).of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        fun k ↦ ?_
      simp only [hF]
      rw [tsum_mul_left]
      gcongr
      refine (hsum k).tsum_le_of_sum_range_le fun M ↦ le_trans (sum_le_sum fun n _ ↦ ?_) (hN k M)
      rw [norm_smul, norm_pow, mul_comm]
      gcongr
  have h1 : HasSum F (evalSeries f (adMap (∑' n, ε ^ n • S n)) X) := by
    have h2 := hFs.of_norm.hasSum
    have h3 := h2.prod_fiberwise fun k ↦ (hasSum_nestedLie (X := X) hS hε k).const_smul
      ((coeff k f : ℝ) : ℂ)
    rwa [h3.unique (hasSum_evalSeries_adMap hT hf X)] at h2
  have h4 : HasSum (F ∘ Prod.swap) (evalSeries f (adMap (∑' n, ε ^ n • S n)) X) :=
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

/-! ### The block-diagonalization -/

section Main

variable [CStarAlgebra A] {p₀ H₀ D W : A} {δ : A →ₗ.[ℂ] A} {κ v : ℝ} {L : A →L[ℂ] A} {ε : ℂ}

/-- The coefficients of the generator are block-off-diagonal. -/
theorem isOffDiag_generatorCoeff (hL : IsDerivationInverse p₀ δ κ L) (n : ℕ) :
    IsOffDiag p₀ (generatorCoeff L D W n) := by
  cases n with
  | zero =>
    rw [generatorCoeff_zero]
    exact isOffDiag_zero
  | succ n =>
    rw [generatorCoeff_succ]
    exact hL.isOffDiag _

/-- The even series in the commutators of block-off-diagonal elements are block-off-diagonal. -/
private theorem isOffDiag_source (hL : IsDerivationInverse p₀ δ κ L) (hD : Commute p₀ D)
    (hW : IsOffDiag p₀ W) (n : ℕ) :
    IsOffDiag p₀ (-⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) • nestedLie (generatorCoeff L D W) W k n) := by
  refine ((isOffDiag_generatorCoeff hL n).lie_left hD).neg.add (isOffDiag_sum fun k _ ↦ ?_)
  by_cases hk : Even k
  · exact ((nestedLie_parity (isOffDiag_generatorCoeff hL) hW k n).1 hk).smul _
  · rw [cothCoeff, ite_eq_right hk, Complex.ofReal_zero, zero_smul]
    exact isOffDiag_zero

/-- The coefficients of the transformed operator are block-diagonal. -/
theorem commute_transformedCoeff (hL : IsDerivationInverse p₀ δ κ L) (hW : IsOffDiag p₀ W) (n : ℕ) :
    Commute p₀ (transformedCoeff L D W n) := by
  refine Commute.sum_right _ _ _ fun k _ ↦ ?_
  by_cases hk : Odd k
  · exact ((nestedLie_parity (isOffDiag_generatorCoeff hL) hW k n).2 hk).smul_right _
  · rw [tanhCoeff, ite_eq_right hk, Complex.ofReal_zero, zero_smul]
    exact Commute.zero_right _

/-- `δ(S_{n+1}) = -[D, S_n] + Σ_k a_k (ad S)^k (W)_n`. Source: arXiv:1105.0675, `Seq2`,
line 966. -/
theorem generatorCoeff_succ_mem_graph (hp : IsIdempotentElem p₀)
    (hL : IsDerivationInverse p₀ δ κ L) (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) (n : ℕ) :
    (generatorCoeff L D W (n + 1), -⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) • nestedLie (generatorCoeff L D W) W k n) ∈
        δ.graph := by
  have h := hL.mem_graph (-⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) • nestedLie (generatorCoeff L D W) W k n)
  rwa [← generatorCoeff_succ, (isOffDiag_source hL hD hW n).offDiag_eq hp] at h

variable (hκ : 0 ≤ κ) (hL : IsDerivationInverse p₀ δ κ L) (hDn : ‖D‖ ≤ v) (hWn : ‖W‖ ≤ v)
  (hε : 5 * κ * v * ‖ε‖ ≤ 1)
include hκ hL hDn hWn hε

theorem summable_generatorSeries : Summable fun n ↦ ‖ε ^ n • generatorCoeff L D W n‖ :=
  summable_norm_smul_of_partial_sums
    (sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε) le_rfl

/-- **The norm of the generator**, `‖S(ε)‖ ≤ (5 / 2) κ v |ε| ≤ 1 / 2`. -/
theorem norm_generatorSeries_le : ‖generatorSeries L D W ε‖ ≤ 5 / 2 * κ * v * ‖ε‖ := by
  have h := norm_tsum_sub_sum_le_of_partial_sums
    (sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε) le_rfl 0
  rwa [range_zero, sum_empty, sub_zero, pow_zero, one_mul] at h

theorem isOffDiag_generatorSeries : IsOffDiag p₀ (generatorSeries L D W ε) := by
  have h := (summable_generatorSeries hκ hL hDn hWn hε).of_norm.hasSum
  exact ((h.mul_left p₀).add (h.mul_right p₀)).unique
    (h.congr_fun fun n ↦ (isOffDiag_generatorCoeff hL n).smul (ε ^ n))

/-- **The equation of the generator** in the form of a power series identity,
`δ(S) = ε (-[D, S] + (ad S) coth (ad S) (W))`. Source: arXiv:1105.0675, `Seq1`, line 950. -/
theorem generatorSeries_mem_graph (hδ : δ.IsClosed) (hp : IsIdempotentElem p₀)
    (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) :
    (generatorSeries L D W ε, ε • (-⁅D, generatorSeries L D W ε⁆ +
      evalSeries cothSeries (adMap (generatorSeries L D W ε)) W)) ∈ δ.graph := by
  have hS := sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε
  have h := (summable_generatorSeries hκ hL hDn hWn hε).of_norm.hasSum
  have h1 := ((adMap D).hasSum h).neg.add (hasSum_sum_smul_nestedLie (X := W)
    (generatorCoeff_zero L D W) hS (by linarith) le_rfl isAbsSummable_cothSeries)
  have h2 := (hasSum_nat_add_iff' 1).mpr h
  rw [range_one, sum_singleton, generatorCoeff_zero, smul_zero, sub_zero] at h2
  refine hδ.hasSum_mem h2 (h1.const_smul ε) fun n ↦ ?_
  convert δ.graph.smul_mem (ε ^ (n + 1)) (generatorCoeff_succ_mem_graph hp hL hD hW n) using 1
  rw [Prod.smul_mk, map_smul, adMap_apply, pow_succ', mul_smul, mul_smul, smul_add (ε ^ n),
    smul_neg]
  simp only [cothSeries, coeff_mk]

/-- **The block-diagonalization for a closed derivation.** For `5 κ v |ε| ≤ 1` and `S = S(ε)`,
`δ(e^S) = e^S ε (D + W) - ε (D + tanh (ad S / 2) (W)) e^S`. If `δ = [H₀, ·]`, this is
`e^S (H₀ + ε (D + W)) = (H₀ + ε D + ε tanh (ad S / 2) (W)) e^S`. Source: arXiv:1105.0675,
`transformed1`, line 921. -/
theorem exp_generatorSeries_mem_graph (hδ : IsClosedDerivation δ) (hp : IsIdempotentElem p₀)
    (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) :
    (NormedSpace.exp (generatorSeries L D W ε),
      NormedSpace.exp (generatorSeries L D W ε) * (ε • (D + W)) -
        (ε • D + ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) *
          NormedSpace.exp (generatorSeries L D W ε)) ∈ δ.graph := by
  have h := generatorSeries_mem_graph hκ hL hDn hWn hε hδ.isClosed hp hD hW
  have hn := norm_generatorSeries_le hκ hL hDn hWn hε
  rw [smul_add ε D W, ← map_smul]
  refine hδ.exp_mem_of_eq (by linarith) ?_
  convert h using 2
  rw [smul_add, smul_neg, map_smul]
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

omit hL in
/-- **The block-diagonalization** for an element `H₀`: for `5 κ v |ε| ≤ 1`,
`e^S (H₀ + ε (D + W)) e^{-S} = H₀ + ε D + ε tanh (ad S / 2) (W)` with `S = S(ε)`. Source:
arXiv:1105.0675, `transformed1`, line 921. -/
theorem exp_generatorSeries_conj (hL : IsGapInverse p₀ H₀ κ L) (hp : IsIdempotentElem p₀)
    (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) :
    NormedSpace.exp (generatorSeries L D W ε) * (H₀ + ε • (D + W)) *
        NormedSpace.exp (-generatorSeries L D W ε) =
      H₀ + ε • D + ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W := by
  have h := mem_graph_innerDerivation.mp (exp_generatorSeries_mem_graph hκ hL hDn hWn hε
    (isClosedDerivation_inner H₀) hp hD hW)
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : NormedSpace.exp (generatorSeries L D W ε) *
      NormedSpace.exp (-generatorSeries L D W ε) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  have h2 : NormedSpace.exp (generatorSeries L D W ε) * (H₀ + ε • (D + W)) =
      (H₀ + ε • D + ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) *
        NormedSpace.exp (generatorSeries L D W ε) := by
    rw [Ring.lie_def, sub_eq_sub_iff_add_eq_add] at h
    rw [mul_add, add_assoc H₀, add_mul H₀, h, add_comm]
  rw [h2, mul_assoc, h1, mul_one]

/-- The transformed operator as an absolutely convergent series of block-diagonal elements.
Source: arXiv:1105.0675, `Heff`, line 981. -/
theorem hasSum_transformedCoeff :
    HasSum (fun n ↦ ε ^ n • transformedCoeff L D W n)
      (evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) := by
  have hS := sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε
  refine (hasSum_sum_smul_nestedLie (X := W) (generatorCoeff_zero L D W) hS (by linarith) le_rfl
    isAbsSummable_tanhSeries).congr_fun fun n ↦ ?_
  simp only [transformedCoeff, tanhSeries, coeff_mk]

/-- **Truncation of the generator**: with `q = 5 κ v |ε| ≤ 1`, the error after the order `N` is
at most `q^{N+1} / 2`. -/
theorem norm_generatorSeries_sub_sum_le (N : ℕ) :
    ‖generatorSeries L D W ε - ∑ n ∈ range (N + 1), ε ^ n • generatorCoeff L D W n‖ ≤
      (5 * κ * v * ‖ε‖) ^ (N + 1) / 2 := by
  have hv : 0 ≤ v := (norm_nonneg _).trans hDn
  refine (norm_tsum_sub_sum_le_mul_pow (c := 5 * κ * v) (C := 1 / 2) (by positivity)
    (fun ρ hρ h M ↦ ?_) hε (N + 1)).trans_eq (by ring)
  exact (sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn hρ h M).trans (by linarith)

/-- **Truncation of the transformed operator**: with `q = 5 κ v |ε| ≤ 1`, the error after the
order `N + 1` is at most `(5 / 8) |ε| v q^{N+1}`. -/
theorem norm_transformed_sub_sum_le (N : ℕ) :
    ‖ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W -
        ∑ n ∈ range (N + 1), ε ^ (n + 1) • transformedCoeff L D W n‖ ≤
      5 / 8 * (‖ε‖ * v) * (5 * κ * v * ‖ε‖) ^ (N + 1) := by
  have hv : 0 ≤ v := (norm_nonneg _).trans hDn
  have h1 := norm_tsum_sub_sum_le_mul_pow (c := 5 * κ * v) (C := 5 / 8 * v)
    (x := transformedCoeff L D W) (by positivity)
    (fun ρ hρ h M ↦ sum_norm_transformedCoeff_le hκ hL.norm_le hDn hWn hρ h M) hε (N + 1)
  rw [(hasSum_transformedCoeff hκ hL hDn hWn hε).tsum_eq] at h1
  have h2 : ∑ n ∈ range (N + 1), ε ^ (n + 1) • transformedCoeff L D W n =
      ε • ∑ n ∈ range (N + 1), ε ^ n • transformedCoeff L D W n := by
    rw [smul_sum]
    exact sum_congr rfl fun n _ ↦ by rw [pow_succ', mul_smul]
  rw [h2, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg ε)).trans_eq ?_
  ring

/-- The transformed operator differs from `H₀ + ε D` by at most `(5 / 8) |ε| v`. -/
theorem norm_transformed_le :
    ‖ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W‖ ≤ 5 / 8 * (‖ε‖ * v) := by
  have hn := norm_generatorSeries_le hκ hL hDn hWn hε
  rw [norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_evalSeries_adMap_le (by linarith)
    isAbsSummable_tanhSeries W).trans ?_) (norm_nonneg ε)
  simp only [tanhSeries, coeff_mk]
  exact mul_le_mul tsum_abs_tanhCoeff_le hWn (norm_nonneg _) (by norm_num)

/-- The transformed operator is block-diagonal. -/
theorem commute_transformed (hW : IsOffDiag p₀ W) :
    Commute p₀ (evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) := by
  have h := hasSum_transformedCoeff hκ hL hDn hWn hε
  exact (h.mul_left p₀).unique ((h.mul_right p₀).congr_fun fun n ↦
    ((commute_transformedCoeff hL hW n).smul_right (ε ^ n)).eq)

end Main

end ManyBody
