/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsLocal
import LGTLean.Net.ClassHeatKernel

/-!
# Detecting an isolated doublet from the mean energy

Let the Hamiltonian be `-M` with a distinguished lowest vector. Suppose
a symmetry has expectation at most one on all eigenvectors, is odd on
every other state within `d` of the minimum, and has nonnegative trace
against the Gibbs operator. The last condition holds for a permutation
of the configuration basis whenever `M` has nonnegative entries off its
diagonal.

A small mean excitation energy at a single inverse temperature `T`
then isolates at most two low levels, even when `d` itself tends to zero.
-/

open Matrix Finset
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.TraceSpectrum

variable {ι : Type*} [Fintype ι]

/-- A bound on the total weight, normalized to one at the
distinguished level. Here the remaining weights are arbitrary. -/
theorem sum_le_of_odd_below {x w u : ι → ℝ} {a : ι} {d ε : ℝ}
    (hd : 0 < d) (he : 16 * ε ≤ d)
    (hx : ∀ i, 0 ≤ x i) (hw : ∀ i, 0 ≤ w i) (ha : w a = 1)
    (hu : ∀ i, u i ≤ 1) (hodd : ∀ i, i ≠ a → x i < d → u i = -1)
    (htr : 0 ≤ ∑ i, w i * u i)
    (hmean : ∑ i, x i * w i ≤ ε * ∑ i, w i) :
    7 * ∑ i, w i ≤ 16 := by
  classical
  have hc : ∀ i, d * (w i + w i * u i) ≤
      (if i = a then 2 * d else 0) + 2 * (x i * w i) := by
    intro i
    have hu' := mul_le_mul_of_nonneg_left (hu i) (hw i)
    by_cases h : i = a
    · subst i
      rw [ite_eq_left rfl, ha]
      rw [ha] at hu'
      nlinarith [hx a]
    rw [ite_eq_right h, zero_add]
    rcases lt_or_ge (x i) d with hi | hi
    · rw [hodd i h hi]
      nlinarith [mul_nonneg (hx i) (hw i)]
    nlinarith [mul_le_mul_of_nonneg_right hi (hw i), mul_le_mul_of_nonneg_left hu' hd.le]
  have hs := sum_le_sum (s := univ) (fun i _ ↦ hc i)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_ite_eq', ite_eq_left (mem_univ _),
    ← mul_sum] at hs
  have hs' := mul_le_mul_of_nonneg_right he (sum_nonneg (s := univ) (fun i _ ↦ hw i))
  refine le_of_mul_le_mul_left ?_ hd
  linarith [mul_nonneg hd.le htr]

/-- A preliminary gap `d` in the even sector can be improved to `g` by
a single mean-energy bound. The two possible low levels have total
width at most `3 ε exp(T g)`, independently of the size of the space. -/
theorem thermalIsolation {x u : ι → ℝ} {a : ι} {T g d ε : ℝ}
    (hT : 0 ≤ T) (hg : 0 ≤ g) (hd : 0 < d) (he : 0 ≤ ε)
    (he₁ : 16 * ε ≤ d * Real.exp (-(T * g)))
    (he₂ : 16 * T * ε ≤ Real.exp (-(T * g)))
    (ha : x a = 0) (hx : ∀ i, 0 ≤ x i)
    (hu : ∀ i, u i ≤ 1) (hodd : ∀ i, i ≠ a → x i < d → u i = -1)
    (htr : 0 ≤ ∑ i, Real.exp (-(T * x i)) * u i)
    (hmean : ∑ i, x i * Real.exp (-(T * x i)) ≤
      ε * ∑ i, Real.exp (-(T * x i))) :
    (∀ i, x i < g → x i < d ∧ x i ≤ 3 * ε * Real.exp (T * g)) ∧
      (univ.filter fun i ↦ x i < g).card ≤ 2 := by
  let w := fun i ↦ Real.exp (-(T * x i))
  have hw : ∀ i, 0 ≤ w i := fun i ↦ (Real.exp_pos _).le
  have hs : 7 * ∑ i, w i ≤ 16 :=
    sum_le_of_odd_below (a := a) hd
      (he₁.trans (mul_le_of_le_one_right hd.le (Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hT hg)))))
      hx hw (by simp [w, ha]) hu hodd htr hmean
  have hp := Real.exp_pos (-(T * g))
  have hsmall : ∀ i, x i < g → x i * Real.exp (-(T * g)) ≤ 3 * ε := by
    intro i hi
    calc
      _ ≤ x i * w i := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left hi.le hT))) (hx i)
      _ ≤ ∑ j, x j * w j := single_le_sum (fun j _ ↦ mul_nonneg (hx j) (hw j)) (mem_univ i)
      _ ≤ ε * ∑ j, w j := hmean
      _ ≤ 3 * ε := by nlinarith
  constructor
  · intro i hi
    have h := hsmall i hi
    constructor
    · apply lt_of_mul_lt_mul_right _ hp.le
      linarith [mul_pos hd hp]
    · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
      exact h
  have hc : ((univ.filter fun i ↦ x i < g).card : ℝ) * (13 / 16) ≤ ∑ i, w i := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg
      (filter_subset (fun i ↦ x i < g) univ) (fun i _ _ ↦ hw i))
    refine sum_le_sum fun i hi ↦ ?_
    have h := mul_le_mul_of_nonneg_left (hsmall i (mem_filter.mp hi).2) hT
    have hh : T * x i ≤ 3 / 16 := by
      apply le_of_mul_le_mul_right _ hp
      linarith
    exact le_trans (by linarith : 13 / 16 ≤ -(T * x i) + 1) (Real.add_one_le_exp _)
  have hc' : ((univ.filter fun i ↦ x i < g).card : ℝ) < 3 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hc')

variable [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- Mean energy above `-Λ` for the Hamiltonian `-M`. -/
def meanExcess (M : Matrix ι ι ℝ) (Λ T : ℝ) : ℝ :=
  Λ - (M * NormedSpace.exp (T • M)).trace / (NormedSpace.exp (T • M)).trace

/-- The diagonal expectation of a permutation of the configurations. -/
def permutationMean (hM : M.IsHermitian) (p : Equiv.Perm ι) (i : ι) : ℝ :=
  ∑ x, hM.eigenfunction i x * hM.eigenfunction i (p x)

theorem permutationMean_le_one (hM : M.IsHermitian) (p : Equiv.Perm ι) (i : ι) :
    permutationMean hM p i ≤ 1 := by
  let v := hM.eigenfunction i
  have hn : ∑ x, v x * v x = 1 := (hM.sum_eigenfunction_mul i i).trans (ite_eq_left rfl)
  have hn' : ∑ x, v (p x) * v (p x) = 1 :=
    (Equiv.sum_comp p (fun x ↦ v x * v x)).trans hn
  have hs : ∑ x, 2 * (v x * v (p x)) ≤ ∑ x, (v x * v x + v (p x) * v (p x)) :=
    sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (v x - v (p x))]
  rw [← mul_sum, sum_add_distrib, hn, hn'] at hs
  unfold permutationMean
  change ∑ x, v x * v (p x) ≤ 1
  linarith

theorem permutation_trace_nonneg (hM : M.IsHermitian) (p : Equiv.Perm ι)
    (hpos : ∀ i j, i ≠ j → 0 ≤ M i j) {T : ℝ} (hT : 0 ≤ T) (Λ : ℝ) :
    0 ≤ ∑ i, Real.exp (-(T * (Λ - hM.eigenvalues i))) * permutationMean hM p i := by
  have hentry : ∀ s t, NormedSpace.exp (T • M) s t =
      ∑ i, Real.exp (T * hM.eigenvalues i) *
        (hM.eigenfunction i s * hM.eigenfunction i t) := by
    intro s t
    rw [hM.exp_smul_eq_conj, Matrix.mul_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_diagonal, star_apply, star_trivial]
    change hM.eigenfunction i s * _ * hM.eigenfunction i t = _
    ring
  have hsum : 0 ≤ ∑ s, NormedSpace.exp (T • M) s (p s) :=
    sum_nonneg fun s _ ↦ ClassHeat.exp_apply_nonneg _
      (fun i j h ↦ mul_nonneg hT (hpos i j h)) _ _
  simp_rw [hentry] at hsum
  rw [sum_comm] at hsum
  convert mul_nonneg (Real.exp_pos (-(T * Λ))).le hsum using 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, ← mul_assoc, ← Real.exp_add, permutationMean]
  congr 2
  ring

theorem sum_of_meanExcess_le [Nonempty ι] (hM : M.IsHermitian) {Λ T ε : ℝ}
    (hmean : meanExcess M Λ T ≤ ε) :
    ∑ i, (Λ - hM.eigenvalues i) * Real.exp (-(T * (Λ - hM.eigenvalues i))) ≤
      ε * ∑ i, Real.exp (-(T * (Λ - hM.eigenvalues i))) := by
  have he : ∀ i, hM.element M i i = hM.eigenvalues i := by
    intro i
    rw [Matrix.IsHermitian.element, hM.mulVec_eigenfunction]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (hM.eigenfunction i _)
      (hM.eigenvalues i), ← mul_sum, hM.sum_eigenfunction_mul, ite_true, mul_one]
  unfold meanExcess at hmean
  have hZ := (hM.smul (IsSelfAdjoint.all T)).trace_exp_pos
  have hb := (le_div_iff₀ hZ).mp (sub_le_comm.mp hmean)
  rw [hM.trace_exp_smul, hM.trace_mul_exp_smul] at hb
  simp_rw [he] at hb
  have hs := mul_le_mul_of_nonneg_left hb (Real.exp_pos (-(T * Λ))).le
  have hscale : ∀ i, Real.exp (-(T * (Λ - hM.eigenvalues i))) =
      Real.exp (-(T * Λ)) * Real.exp (T * hM.eigenvalues i) := by
    intro i
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [hscale, sub_mul, mul_left_comm (hM.eigenvalues _) (Real.exp (-(T * Λ))),
    mul_comm (hM.eigenvalues _) (Real.exp _), sum_sub_distrib, ← mul_sum]
  linarith

/-- Thermal isolation for a permutation with no even levels near the ground.
The `hodd` hypothesis only concerns the average in one eigenbasis. -/
theorem thermalIsolation_of_perm (hM : M.IsHermitian) (p : Equiv.Perm ι)
    (hpos : ∀ i j, i ≠ j → 0 ≤ M i j) {a : ι}
    (htop : ∀ i, hM.eigenvalues i ≤ hM.eigenvalues a)
    {T g d ε : ℝ} (hT : 0 ≤ T) (hg : 0 ≤ g) (hd : 0 < d) (he : 0 ≤ ε)
    (he₁ : 16 * ε ≤ d * Real.exp (-(T * g)))
    (he₂ : 16 * T * ε ≤ Real.exp (-(T * g)))
    (hodd : ∀ i, i ≠ a → hM.eigenvalues a - hM.eigenvalues i < d →
      permutationMean hM p i = -1)
    (hmean : meanExcess M (hM.eigenvalues a) T ≤ ε) :
    (∀ i, hM.eigenvalues a - hM.eigenvalues i < g →
      hM.eigenvalues a - hM.eigenvalues i < d ∧
      hM.eigenvalues a - hM.eigenvalues i ≤ 3 * ε * Real.exp (T * g)) ∧
    (univ.filter fun i ↦ hM.eigenvalues a - hM.eigenvalues i < g).card ≤ 2 := by
  let _ : Nonempty ι := ⟨a⟩
  exact thermalIsolation (x := fun i ↦ hM.eigenvalues a - hM.eigenvalues i)
    (a := a) hT hg hd he he₁ he₂ (sub_self _) (fun i ↦ sub_nonneg.mpr (htop i))
    (permutationMean_le_one hM p) hodd (permutation_trace_nonneg hM p hpos hT _)
    (sum_of_meanExcess_le hM hmean)

end LGT.TraceSpectrum
