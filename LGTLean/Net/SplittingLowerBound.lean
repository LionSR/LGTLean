/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# A lower bound for the distance of the two largest eigenvalues of a nonnegative matrix

Let `M` be a symmetric matrix with entries that are not negative, and `Ω` a positive eigenvector
with the eigenvalue `l`. If the entries of one power `M ^ n` are at least `c > 0`, then on the
vectors orthogonal to `Ω` the form of `M` is at most `l - c t ^ n / n! e^{- t l} / t`, for every
`t > 0`.

* `LGT.PositiveSplitting.eigenvalue_le`: a matrix `K` with entries of at least `κ`, a positive unit
  eigenvector with the eigenvalue `μ`, and an orthogonal eigenvector with the eigenvalue `ν`:
  `ν ≤ μ - κ`.
* `LGT.PositiveSplitting.form_le`: the bound for the form of `M`, from the partial sums of the
  exponential series of `t M`.
-/

open Finset Matrix Filter Topology
open scoped InnerProductSpace

namespace LGT.PositiveSplitting

variable {ι : Type*} [Fintype ι]

/-- **A positive matrix separates its largest eigenvalue from the others.** -/
theorem eigenvalue_le {K : Matrix ι ι ℝ} {κ μ ν : ℝ} (hκ : 0 ≤ κ) (hK : ∀ i j, κ ≤ K i j)
    {Ω w : ι → ℝ} (hΩ : ∀ i, 0 < Ω i) (h1 : Ω ⬝ᵥ Ω = 1) (hKΩ : K *ᵥ Ω = μ • Ω)
    (hKw : K *ᵥ w = ν • w) (hw : w ≠ 0) (hort : Ω ⬝ᵥ w = 0) : ν ≤ μ - κ := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hw
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i ↦ |w i| / Ω i
  have hwi : 0 < |w i| := by
    have h2 := (div_pos (abs_pos.2 hi₀) (hΩ i₀)).trans_le (hi i₀)
    exact (div_pos_iff_of_pos_right (hΩ i)).1 h2
  have hΩ1 : ∀ i, Ω i ≤ 1 := fun i ↦ by
    have h2 : Ω i * Ω i ≤ Ω ⬝ᵥ Ω :=
      single_le_sum (f := fun i ↦ Ω i * Ω i) (fun i _ ↦ mul_self_nonneg _) (mem_univ i)
    nlinarith [hΩ i]
  have hb : ∀ j, 0 ≤ K i j - κ * (Ω i * Ω j) := fun j ↦ by
    have h2 : Ω i * Ω j ≤ 1 := (mul_le_of_le_one_right (hΩ i).le (hΩ1 j)).trans (hΩ1 i)
    nlinarith [hK i j]
  have h2 : ν * w i = ∑ j, (K i j - κ * (Ω i * Ω j)) * w j := by
    have h3 : ∑ j, K i j * w j = ν * w i := congrFun hKw i
    have h4 : ∑ j, κ * (Ω i * Ω j) * w j = κ * Ω i * (Ω ⬝ᵥ w) := by
      rw [dotProduct, mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    simp only [sub_mul, sum_sub_distrib, h3, h4, hort]
    ring
  have h3 : ∑ j, (K i j - κ * (Ω i * Ω j)) * (|w i| / Ω i * Ω j) = |w i| * (μ - κ) := by
    have h4 : ∑ j, K i j * Ω j = μ * Ω i := congrFun hKΩ i
    have h5 : ∑ j, Ω j * Ω j = 1 := h1
    calc _ = |w i| / Ω i * (∑ j, K i j * Ω j - κ * Ω i * ∑ j, Ω j * Ω j) := by
          rw [mul_sum, ← sum_sub_distrib, mul_sum]
          exact sum_congr rfl fun j _ ↦ by ring
      _ = _ := by
          rw [h4, h5]
          have := (hΩ i).ne'
          field_simp
  have h4 : ν * |w i| ≤ |w i| * (μ - κ) := by
    calc _ ≤ |ν * w i| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (le_abs_self ν) (abs_nonneg _)
      _ ≤ ∑ j, (K i j - κ * (Ω i * Ω j)) * (|w i| / Ω i * Ω j) := by
          rw [h2]
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, abs_of_nonneg (hb j)]
          exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hΩ j)).1 (hi j)) (hb j)
      _ = _ := h3
  rw [mul_comm] at h4
  exact le_of_mul_le_mul_left h4 hwi

variable [DecidableEq ι]

theorem pow_mulVec {M : Matrix ι ι ℝ} {w : ι → ℝ} {m : ℝ} (h : M *ᵥ w = m • w) (k : ℕ) :
    (M ^ k) *ᵥ w = m ^ k • w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- The partial sums of the exponential series. -/
theorem partialSum_mulVec {M : Matrix ι ι ℝ} {w : ι → ℝ} {m : ℝ} (h : M *ᵥ w = m • w) (t : ℝ)
    (k : ℕ) :
    (∑ i ∈ range k, (t ^ i / i.factorial) • M ^ i) *ᵥ w =
      (∑ i ∈ range k, (t * m) ^ i / i.factorial) • w := by
  rw [Matrix.sum_mulVec, sum_smul]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [smul_mulVec, pow_mulVec h, smul_smul, mul_pow]
  congr 1
  ring

/-- **The eigenvalues of `M` other than the largest one.** -/
theorem eigenvalue_sub_le {M : Matrix ι ι ℝ} (hM : ∀ i j, 0 ≤ M i j) {Ω w : ι → ℝ} {l m c t : ℝ}
    (hΩ : ∀ i, 0 < Ω i) (h1 : Ω ⬝ᵥ Ω = 1) (hl : M *ᵥ Ω = l • Ω) (hm : M *ᵥ w = m • w)
    (hw : w ≠ 0) (hort : Ω ⬝ᵥ w = 0) {n : ℕ} (hc : 0 ≤ c) (hn : ∀ i j, c ≤ (M ^ n) i j)
    (ht : 0 < t) : m ≤ l - c * t ^ n / n.factorial * Real.exp (-(t * l)) / t := by
  set κ := c * t ^ n / n.factorial with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hpow : ∀ k i j, 0 ≤ (M ^ k) i j := fun k ↦ by
    induction k with
    | zero =>
      intro i j
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact sum_nonneg fun x _ ↦ mul_nonneg (ih _ _) (hM _ _)
  have h2 : ∀ᶠ k in atTop, ∑ i ∈ range k, (t * m) ^ i / i.factorial ≤
      ∑ i ∈ range k, (t * l) ^ i / i.factorial - κ := by
    filter_upwards [eventually_gt_atTop n] with k hk
    refine eigenvalue_le hκ0 (fun i j ↦ ?_) hΩ h1 (partialSum_mulVec hl t k)
      (partialSum_mulVec hm t k) hw hort
    rw [Matrix.sum_apply]
    have h3 : κ ≤ ((t ^ n / n.factorial) • M ^ n) i j := by
      rw [Matrix.smul_apply, smul_eq_mul, hκ]
      have := mul_le_mul_of_nonneg_left (hn i j) (by positivity : 0 ≤ t ^ n / n.factorial)
      calc _ = t ^ n / n.factorial * c := by ring
        _ ≤ _ := this
    refine h3.trans (single_le_sum (f := fun x ↦ ((t ^ x / x.factorial) • M ^ x) i j)
      (fun x _ ↦ ?_) (mem_range.2 hk))
    exact mul_nonneg (by positivity) (hpow x i j)
  have hlim : ∀ x : ℝ, Tendsto (fun k ↦ ∑ i ∈ range k, x ^ i / i.factorial) atTop
      (𝓝 (Real.exp x)) := fun x ↦ by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
  have h3 := le_of_tendsto_of_tendsto (hlim (t * m)) ((hlim (t * l)).sub_const κ) h2
  have h4 : t * m - t * l + 1 ≤ 1 - κ * Real.exp (-(t * l)) := by
    refine (Real.add_one_le_exp _).trans ?_
    rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    refine (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [sub_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ ht]
  linarith

/-- **The form of `M` on the vectors orthogonal to the positive eigenvector.** -/
theorem form_le {M : Matrix ι ι ℝ} (hsymm : M.IsHermitian) (hM : ∀ i j, 0 ≤ M i j) {Ω u : ι → ℝ}
    {l c t : ℝ} (hΩ : ∀ i, 0 < Ω i) (h1 : Ω ⬝ᵥ Ω = 1) (hl : M *ᵥ Ω = l • Ω) (hort : Ω ⬝ᵥ u = 0)
    {n : ℕ} (hc : 0 < c) (hn : ∀ i j, c ≤ (M ^ n) i j) (ht : 0 < t) :
    u ⬝ᵥ M *ᵥ u ≤ (l - c * t ^ n / n.factorial * Real.exp (-(t * l)) / t) * (u ⬝ᵥ u) := by
  set g := c * t ^ n / n.factorial * Real.exp (-(t * l)) / t with hg
  have hg0 : 0 < g := by positivity
  set b := hsymm.eigenvectorBasis with hb
  have hbi : ∀ i, M *ᵥ (b i).ofLp = hsymm.eigenvalues i • (b i).ofLp :=
    hsymm.mulVec_eigenvectorBasis
  -- every eigenvector with an eigenvalue above `l - g` is a multiple of `Ω`
  have key : ∀ i, hsymm.eigenvalues i ≤ l - g ∨ (b i).ofLp ⬝ᵥ u = 0 := fun i ↦ by
    by_cases h2 : (b i).ofLp - (Ω ⬝ᵥ (b i).ofLp) • Ω = 0
    · right
      rw [sub_eq_zero.1 h2, smul_dotProduct, hort, smul_zero]
    have h3 : Ω ⬝ᵥ ((b i).ofLp - (Ω ⬝ᵥ (b i).ofLp) • Ω) = 0 := by
      rw [dotProduct_sub, dotProduct_smul, h1, smul_eq_mul, mul_one, sub_self]
    left
    have h4 : (l - hsymm.eigenvalues i) * (Ω ⬝ᵥ (b i).ofLp) = 0 := by
      have h5 : Ω ⬝ᵥ M *ᵥ (b i).ofLp = (M *ᵥ Ω) ⬝ᵥ (b i).ofLp := by
        rw [dotProduct_mulVec, ← mulVec_transpose]
        congr 2
      rw [hbi, hl, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h5
      linarith
    have h6 : M *ᵥ ((b i).ofLp - (Ω ⬝ᵥ (b i).ofLp) • Ω) =
        hsymm.eigenvalues i • ((b i).ofLp - (Ω ⬝ᵥ (b i).ofLp) • Ω) := by
      rw [mulVec_sub, mulVec_smul, hbi, hl, smul_sub, smul_smul, smul_smul]
      congr 2
      linarith
    exact eigenvalue_sub_le hM hΩ h1 hl h6 h2 h3 hc.le hn ht
  have hin : ∀ x y : EuclideanSpace ℝ ι, ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hsum : ∀ v : ι → ℝ, v ⬝ᵥ u = ∑ i, ((b i).ofLp ⬝ᵥ v) * ((b i).ofLp ⬝ᵥ u) := fun v ↦ by
    have h2 := b.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 u)
    simp only [hin] at h2
    rw [← h2]
    exact sum_congr rfl fun i _ ↦ by rw [dotProduct_comm v]
  have hM1 : u ⬝ᵥ M *ᵥ u = ∑ i, hsymm.eigenvalues i * ((b i).ofLp ⬝ᵥ u) ^ 2 := by
    rw [dotProduct_comm, hsum]
    refine sum_congr rfl fun i _ ↦ ?_
    have h5 : (b i).ofLp ⬝ᵥ M *ᵥ u = (M *ᵥ (b i).ofLp) ⬝ᵥ u := by
      rw [dotProduct_mulVec, ← mulVec_transpose]
      congr 2
    rw [h5, hbi, smul_dotProduct, smul_eq_mul]
    ring
  have hu1 : u ⬝ᵥ u = ∑ i, ((b i).ofLp ⬝ᵥ u) ^ 2 := by
    rw [hsum]
    exact sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hM1, hu1, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rcases key i with h2 | h2
  · exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  · simp [h2]

end LGT.PositiveSplitting
