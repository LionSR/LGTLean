/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Splitting

/-!
# Uniqueness of the generator of a Schrieffer–Wolff transformation

Let `δ` be a closed derivation of a complete normed algebra with a reduced splitting `𝒟`, `L`
(`ManyBody.BlockSplitting.IsReduced`), and let `5 (1 + q) ℓ ‖V‖ ≤ 1`. There is exactly one `S` with
`𝒟 S = 0` and `‖S‖ ≤ 1 / (2 (1 + q))` such that

`δ(e^S) = e^S V - K e^S` with `K` in the range of `𝒟`

(`ManyBody.BlockSplitting.existsUnique`); for `δ = [H₀, ·]` this is
`e^S (H₀ + V) e^{-S} = H₀ + K` (`ManyBody.BlockSplitting.existsUnique_conj`). The number of blocks
is arbitrary. If only `L 𝒟 = 0` is known, the statement holds with `L (δ S) = S` in place of
`𝒟 S = 0` (`ManyBody.BlockSplitting.existsUnique_of_prim_diag`); this form has a meaning also when
`δ` has its values in a bimodule.

The condition `𝒟 S = 0` is a choice. Every `u` with `δ(u) = 0` gives another
transformation `u e^S` with the perturbation `u K u⁻¹` (`ManyBody.BlockSplitting.mul_mem_graph`).
Conversely, if `T` and `T'` are two transformations with perturbations `K`, `K'` in the range of
`𝒟` and `(‖K‖ + ‖K'‖) ℓ < 1`, then `T' T⁻¹` is in the range of `𝒟`
(`ManyBody.BlockSplitting.mem_range_diag`), under the assumption that `L` is linear over the range
of `𝒟`. All block-diagonalizations are therefore given by one of them and the invertible
block-diagonal elements. If one of the two transformations leaves an off-diagonal remainder,
`T' T⁻¹` is block-diagonal up to a multiple of the remainder
(`ManyBody.BlockSplitting.norm_sub_diag_le_of_mem_graph`).

The file states no gauge theory and belongs in QICLean. The statements are not in the sources;
for two blocks, Bravyi, DiVincenzo and Loss, arXiv:1105.0675, `longSWpaper_v5.tex`, lines
880–882, state that the generator of the direct rotation is the only small block-off-diagonal one.

## Main results

* `ManyBody.BlockSplitting.eq_of_mem_graph` — uniqueness.
* `ManyBody.BlockSplitting.existsUnique`, `ManyBody.BlockSplitting.existsUnique_conj`.
* `ManyBody.BlockSplitting.mul_mem_graph`, `ManyBody.BlockSplitting.mem_range_diag` — the other
  block-diagonalizations.
-/

open Finset
open scoped Nat

namespace ManyBody

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-! ### Lipschitz bounds of a power series in a commutator -/

section Lipschitz

variable {S S' : A} {t : ℝ}

private theorem norm_adMap_pow_le_pow (hS : 2 * ‖S‖ ≤ t) (X : A) (k : ℕ) :
    ‖(adMap S ^ k) X‖ ≤ t ^ k * ‖X‖ := by
  refine (norm_adMap_pow_apply_le_pow S k X).trans ?_
  have := (norm_adMap_le S).trans hS
  gcongr

private theorem norm_adMap_pow_sub_le (hS : 2 * ‖S‖ ≤ t) (hS' : 2 * ‖S'‖ ≤ t) (X : A) (k : ℕ) :
    ‖(adMap S ^ k) X - (adMap S' ^ k) X‖ ≤ k * t ^ (k - 1) * (2 * ‖S - S'‖ * ‖X‖) := by
  have ht : 0 ≤ t := le_trans (by positivity) hS
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (adMap S ^ (k + 1)) X - (adMap S' ^ (k + 1)) X =
        ⁅S, (adMap S ^ k) X - (adMap S' ^ k) X⁆ + ⁅S - S', (adMap S' ^ k) X⁆ := by
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, adMap_apply, adMap_apply]
      simp only [Ring.lie_def]
      noncomm_ring
    have h2 : ‖⁅S, (adMap S ^ k) X - (adMap S' ^ k) X⁆‖ ≤
        t * (k * t ^ (k - 1) * (2 * ‖S - S'‖ * ‖X‖)) :=
      (norm_lie_le _ _).trans (mul_le_mul hS ih (norm_nonneg _) ht)
    have h3 : ‖⁅S - S', (adMap S' ^ k) X⁆‖ ≤ 2 * ‖S - S'‖ * (t ^ k * ‖X‖) :=
      (norm_lie_le _ _).trans (by gcongr; exact norm_adMap_pow_le_pow hS' X k)
    have h4 : t * (k * t ^ (k - 1)) = k * t ^ k := by
      rcases k with _ | k
      · simp
      · rw [Nat.add_sub_cancel, pow_succ]
        ring
    rw [h1]
    refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans_eq ?_)
    rw [Nat.add_sub_cancel, Nat.cast_succ, ← mul_assoc t, h4]
    ring

variable [CompleteSpace A] {f : PowerSeries ℝ} {B : ℝ}

/-- A bound `Σ_k |f_k| t^k ≤ B` gives `‖f(ad S)(X)‖ ≤ B ‖X‖`. -/
private theorem norm_evalSeries_le_of_partial_sums (hf : IsAbsSummable f) (hS : 2 * ‖S‖ ≤ t)
    (hn : ‖S‖ ≤ 1 / 2) (hB : ∀ M, ∑ k ∈ range M, |PowerSeries.coeff k f| * t ^ k ≤ B) (X : A) :
    ‖evalSeries f (adMap S) X‖ ≤ B * ‖X‖ := by
  refine le_of_tendsto (hasSum_evalSeries_adMap hn hf X).tendsto_sum_nat.norm
    (.of_forall fun M ↦ ?_)
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hB M) (norm_nonneg X)))
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  gcongr
  exact norm_adMap_pow_le_pow hS X k

/-- A bound `Σ_k |f_k| k t^{k-1} ≤ B` gives
`‖f(ad S)(X) - f(ad S')(X)‖ ≤ 2 B ‖S - S'‖ ‖X‖`. -/
private theorem norm_evalSeries_sub_le_of_partial_sums (hf : IsAbsSummable f)
    (hS : 2 * ‖S‖ ≤ t) (hS' : 2 * ‖S'‖ ≤ t) (hn : ‖S‖ ≤ 1 / 2) (hn' : ‖S'‖ ≤ 1 / 2)
    (hB : ∀ M, ∑ k ∈ range M, |PowerSeries.coeff k f| * (k * t ^ (k - 1)) ≤ B) (X : A) :
    ‖evalSeries f (adMap S) X - evalSeries f (adMap S') X‖ ≤ B * (2 * ‖S - S'‖ * ‖X‖) := by
  refine le_of_tendsto ((hasSum_evalSeries_adMap hn hf X).sub
    (hasSum_evalSeries_adMap hn' hf X)).tendsto_sum_nat.norm (.of_forall fun M ↦ ?_)
  refine (norm_sum_le _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (hB M) (by positivity)))
  rw [sum_mul]
  refine sum_le_sum fun k _ ↦ ?_
  rw [← smul_sub, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  gcongr
  exact norm_adMap_pow_sub_le hS hS' X k

end Lipschitz

namespace BlockSplitting

/-! ### The scalar bounds -/

section Scalar

variable {t : ℝ}

private theorem exp_le (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + t ^ 2 * (1 / 2 + 193 / 1000 * t) := by
  have h2 := Real.exp_bound' h0 (by linarith : t ≤ 1) (n := 4) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h2
  nlinarith [mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h1)]

private theorem exp_le' (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp t ≤ 1 + 13 / 10 * t := by
  have h2 := exp_le h0 h1
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

private theorem sum_exp_le (h0 : 0 ≤ t) (M : ℕ) :
    ∑ k ∈ range M, |PowerSeries.coeff k (PowerSeries.exp ℝ)| * t ^ k ≤ Real.exp t := by
  refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_)) (Real.sum_le_exp_of_nonneg h0 M)
  rw [coeff_exp_real, abs_of_nonneg (by positivity), div_eq_inv_mul]

private theorem sum_exp_deriv_le (h0 : 0 ≤ t) (M : ℕ) :
    ∑ k ∈ range M, |PowerSeries.coeff k (PowerSeries.exp ℝ)| * (k * t ^ (k - 1)) ≤
      Real.exp t := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ M))
    fun _ _ _ ↦ by positivity) ?_
  rw [sum_range_succ', Nat.cast_zero, zero_mul, mul_zero, add_zero]
  refine le_trans (le_of_eq (sum_congr rfl fun k _ ↦ ?_)) (Real.sum_le_exp_of_nonneg h0 M)
  rw [coeff_exp_real, abs_of_nonneg (by positivity), Nat.add_sub_cancel, Nat.factorial_succ]
  have := Nat.factorial_ne_zero k
  push_cast
  field_simp

private theorem sum_tail_le (h0 : 0 < t) (h1 : t ≤ 1 / 2) (M : ℕ) :
    ∑ k ∈ range M, |PowerSeries.coeff k (PowerSeries.mk expTailCoeff)| * t ^ k ≤
      t * (1 / 2 + 193 / 1000 * t) := by
  simp only [PowerSeries.coeff_mk]
  refine le_of_mul_le_mul_left ((mul_sum_expTailCoeff_le h0.le M).trans ?_) h0
  linarith [exp_le h0.le h1]

private theorem sum_tail_deriv_le (h0 : 0 < t) (h1 : t ≤ 1 / 2) (M : ℕ) :
    ∑ k ∈ range M, |PowerSeries.coeff k (PowerSeries.mk expTailCoeff)| * (k * t ^ (k - 1)) ≤
      1 / 2 + 42 / 100 * t := by
  simp only [PowerSeries.coeff_mk]
  have h2 : HasSum (fun k : ℕ ↦ t ^ k / k !) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have h3 := (hasSum_nat_add_iff' 1).mpr h2
  rw [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h3
  have h4 := (h2.mul_left t).sub h3
  have h5 : ∀ k : ℕ, t * (t ^ k / k !) - t ^ (k + 1) / (k + 1)! =
      t ^ 2 * (|expTailCoeff k| * (k * t ^ (k - 1))) := fun k ↦ by
    rcases k with _ | k
    · simp [expTailCoeff]
    · rw [expTailCoeff, ite_eq_right (Nat.succ_ne_zero k), abs_of_nonneg (by positivity),
        Nat.add_sub_cancel, Nat.factorial_succ (k + 1)]
      have := Nat.factorial_ne_zero (k + 1)
      push_cast
      field_simp
      ring
  simp only [h5] at h4
  have h6 := sum_le_hasSum (range M) (fun k _ ↦ by positivity) h4
  rw [← mul_sum] at h6
  refine le_of_mul_le_mul_left (h6.trans ?_) (by positivity : 0 < t ^ 2)
  have h7 := Real.sum_le_exp_of_nonneg h0.le 4
  norm_num [sum_range_succ, Nat.factorial] at h7
  nlinarith [mul_le_mul_of_nonneg_left h7 (by linarith : 0 ≤ 1 - t),
    mul_nonneg (pow_nonneg h0.le 3) (sub_nonneg.mpr h1)]

/-- The polynomial inequality that makes the equation of the generator a contraction. -/
private theorem poly_pos (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) :
    0 < (1 - (1 - t) * (1 / 2 + 193 / 1000 * t)) ^ 2 -
      2 / 5 * t * (1 + 13 / 10 * t) * (1 - (1 - t) * (1 / 2 + 193 / 1000 * t)) -
      2 / 5 * (1 / 2 + 42 / 100 * t) * (1 - t) * (1 + 13 / 10 * t) := by
  rcases le_total t (1 / 4) with h | h
  · nlinarith [mul_nonneg h0 (sub_nonneg.mpr h), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h),
      sq_nonneg (t - 1 / 4), mul_nonneg (pow_nonneg h0 3) (sub_nonneg.mpr h), pow_nonneg h0 4]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h1), sq_nonneg (t - 3 / 8),
      mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h)) (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h)) (sub_nonneg.mpr h1),
      sq_nonneg (t * (t - 3 / 8))]

private theorem eq_zero_of_contraction {q ℓ w z ζ : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 2)
    (hq : (1 + q) * t = 1) (hq1 : 1 ≤ q) (hℓ : 0 ≤ ℓ) (hw : 5 * (ℓ * w) ≤ t) (hζ : 0 ≤ ζ)
    (hz : z ≤ (1 + 13 / 10 * t) * w + t * (1 / 2 + 193 / 1000 * t) * (q * z))
    (h : ζ ≤ (1 + 13 / 10 * t) * (2 * (ℓ * ζ) * w) +
      (1 / 2 + 42 / 100 * t) * (2 * (ℓ * ζ) * (q * z)) +
      t * (1 / 2 + 193 / 1000 * t) * (q * ζ)) : ζ = 0 := by
  by_contra hne
  have hζ' : 0 < ζ := lt_of_le_of_ne hζ (Ne.symm hne)
  have hqt : q * t = 1 - t := by linarith
  set g : ℝ := 1 - (1 - t) * (1 / 2 + 193 / 1000 * t) with hg
  have hg0 : 0 < g := by
    rw [hg]
    nlinarith
  have h2 : z * g ≤ (1 + 13 / 10 * t) * w := by
    have h3 : t * (1 / 2 + 193 / 1000 * t) * (q * z) =
        (q * t) * (1 / 2 + 193 / 1000 * t) * z := by ring
    rw [h3, hqt] at hz
    rw [hg]
    linarith
  have h4 : g ≤ (1 + 13 / 10 * t) * (2 * (ℓ * w)) +
      (1 / 2 + 42 / 100 * t) * (2 * ℓ * q * z) := by
    refine le_of_mul_le_mul_right ?_ hζ'
    have h3 : t * (1 / 2 + 193 / 1000 * t) * (q * ζ) =
        (q * t) * (1 / 2 + 193 / 1000 * t) * ζ := by ring
    rw [h3, hqt] at h
    rw [hg]
    linarith
  have h5 : 2 * ℓ * q * (z * g) ≤ 2 * ℓ * q * ((1 + 13 / 10 * t) * w) := by gcongr
  have h6 : g ^ 2 ≤ 2 / 5 * t * (1 + 13 / 10 * t) * g +
      2 / 5 * (1 / 2 + 42 / 100 * t) * (1 - t) * (1 + 13 / 10 * t) := by
    calc g ^ 2 = g * g := sq g
      _ ≤ ((1 + 13 / 10 * t) * (2 * (ℓ * w)) +
          (1 / 2 + 42 / 100 * t) * (2 * ℓ * q * z)) * g := by gcongr
      _ = (1 + 13 / 10 * t) * g * (2 * (ℓ * w)) +
          (1 / 2 + 42 / 100 * t) * (2 * ℓ * q * (z * g)) := by ring
      _ ≤ (1 + 13 / 10 * t) * g * (2 * (ℓ * w)) +
          (1 / 2 + 42 / 100 * t) * (2 * ℓ * q * ((1 + 13 / 10 * t) * w)) := by gcongr
      _ = (1 + 13 / 10 * t) * g * (2 * (ℓ * w)) +
          (1 / 2 + 42 / 100 * t) * (1 + 13 / 10 * t) * q * (2 * (ℓ * w)) := by ring
      _ ≤ (1 + 13 / 10 * t) * g * (2 / 5 * t) +
          (1 / 2 + 42 / 100 * t) * (1 + 13 / 10 * t) * q * (2 / 5 * t) := by
          have hw' : 2 * (ℓ * w) ≤ 2 / 5 * t := by linarith
          exact add_le_add (mul_le_mul_of_nonneg_left hw' (by positivity))
            (mul_le_mul_of_nonneg_left hw' (by positivity))
      _ = _ := by
          linear_combination (1 / 2 + 42 / 100 * t) * (1 + 13 / 10 * t) * (2 / 5) * hqt
  have h7 := poly_pos h0.le h1
  rw [← hg] at h7
  linarith

end Scalar

/-! ### Uniqueness -/

variable [CompleteSpace A] {δ : A →ₗ.[ℂ] A} {P : BlockSplitting δ}

private theorem exp_neg_mul_exp (S : A) : NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
    NormedSpace.exp_zero]

omit [CompleteSpace A] in
/-- For a reduced splitting, `L (δ S) = S` is equivalent to `𝒟 S = 0`. -/
theorem IsReduced.prim_eq_self_iff (hP : P.IsReduced) {S Y : A} (hS : (S, Y) ∈ δ.graph) :
    P.prim Y = S ↔ P.diag S = 0 := by
  rw [hP.prim_apply hS, sub_eq_self]

/-- The equation of the generator for an arbitrary solution: with `δ S = Y`, `L Y = S` and
`Z = K + Y`, one has `Y = Z - 𝒟 Z`, `S = L Z` and
`Z = e^{ad S}(V) - Σ_{k ≥ 1} (ad S)^k (Y) / (k + 1)!`. -/
private theorem solution_eq (hP : ∀ X, P.prim (P.diag X) = 0) (hδ : IsClosedDerivation δ)
    {S Y V K : A} (hn : ‖S‖ ≤ 1 / 2) (hS : (S, Y) ∈ δ.graph) (hS0 : P.prim Y = S)
    (hK : K ∈ Set.range P.diag)
    (h : (NormedSpace.exp S, NormedSpace.exp S * V - K * NormedSpace.exp S) ∈ δ.graph) :
    Y = K + Y - P.diag (K + Y) ∧ S = P.prim (K + Y) ∧
      K + Y = evalSeries (PowerSeries.exp ℝ) (adMap S) V -
        evalSeries (PowerSeries.mk expTailCoeff) (adMap S) Y := by
  obtain ⟨X, rfl⟩ := hK
  refine ⟨?_, ?_, ?_⟩
  · have h1 := P.mem_graph Y
    rw [hS0] at h1
    have h2 := LinearPMap.mem_graph_snd_inj δ hS h1 rfl
    have h3 := P.mem_graph (P.diag X)
    rw [hP] at h3
    rw [map_add, ← sub_eq_zero.mp (LinearPMap.graph_fst_eq_zero_snd δ h3 rfl),
      sub_eq_self.mp h2.symm, add_zero, add_sub_cancel_left]
  · rw [map_add, hP, zero_add, hS0]
  · have h1 := LinearPMap.mem_graph_snd_inj δ h (hδ.exp_mem hn hS) rfl
    have h2 := congrArg (· * NormedSpace.exp (-S)) h1
    simp only [sub_mul, mul_assoc _ (NormedSpace.exp S), exp_neg_mul_exp, mul_one] at h2
    rw [expDivSeries_eq, evalSeries_add (norm_adMap_pow_le hn) isAbsSummable_expTail
      isAbsSummable_one, evalSeries_one, add_apply, one_apply_eq_self] at h2
    rw [evalSeries_exp, exp_adMap_apply, eq_sub_iff_add_eq, add_assoc, add_comm Y, ← h2]
    abel

variable {q ℓ : ℝ}

/-- **Uniqueness**: let `L 𝒟 = 0` and `5 (1 + q) ℓ ‖V‖ ≤ 1`. Two elements `S`, `S'` of the domain
with `L (δ S) = S`, `L (δ S') = S'` and norm at most `1 / (2 (1 + q))` that block-diagonalize `V`
are equal. -/
theorem eq_of_mem_graph (hP : ∀ X, P.prim (P.diag X) = 0) (hδ : IsClosedDerivation δ)
    (hB : P.HasBounds q ℓ) {V : A} (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) {S Y K S' Y' K' : A}
    (hS : (S, Y) ∈ δ.graph) (hS0 : P.prim Y = S) (hn : ‖S‖ ≤ 1 / (2 * (1 + q)))
    (hK : K ∈ Set.range P.diag)
    (h : (NormedSpace.exp S, NormedSpace.exp S * V - K * NormedSpace.exp S) ∈ δ.graph)
    (hS' : (S', Y') ∈ δ.graph) (hS0' : P.prim Y' = S') (hn' : ‖S'‖ ≤ 1 / (2 * (1 + q)))
    (hK' : K' ∈ Set.range P.diag)
    (h' : (NormedSpace.exp S', NormedSpace.exp S' * V - K' * NormedSpace.exp S') ∈ δ.graph) :
    S = S' := by
  obtain ⟨hq1, hℓ, hq, hL⟩ := hB
  set t : ℝ := 1 / (1 + q) with ht
  have hq0 : 0 < 1 + q := by linarith
  have ht0 : 0 < t := by positivity
  have hqt : (1 + q) * t = 1 := by rw [ht]; field_simp
  have ht1 : t ≤ 1 / 2 := by nlinarith
  have h2t : 1 / (2 * (1 + q)) = t / 2 := by rw [ht]; field_simp
  rw [h2t] at hn hn'
  have hSt : 2 * ‖S‖ ≤ t := by linarith
  have hSt' : 2 * ‖S'‖ ≤ t := by linarith
  have hS2 : ‖S‖ ≤ 1 / 2 := by linarith
  have hS2' : ‖S'‖ ≤ 1 / 2 := by linarith
  have hw : 5 * (ℓ * ‖V‖) ≤ t := by
    refine le_of_mul_le_mul_left ?_ hq0
    rw [hqt]
    linarith
  obtain ⟨hY1, hS1, hZ1⟩ := solution_eq hP hδ hS2 hS hS0 hK h
  obtain ⟨hY2, hS2'', hZ2⟩ := solution_eq hP hδ hS2' hS' hS0' hK' h'
  set Z := K + Y with hZ
  set Z' := K' + Y' with hZ'
  have hexp := exp_le' ht0.le ht1
  have hY' : ‖Y'‖ ≤ q * ‖Z'‖ := by
    rw [hY2]
    exact hq _
  have hYY : ‖Y - Y'‖ ≤ q * ‖Z - Z'‖ := by
    have : Y - Y' = Z - Z' - P.diag (Z - Z') := by
      rw [map_sub, sub_sub_sub_comm, ← hY1, ← hY2]
    rw [this]
    exact hq _
  have hSS : ‖S - S'‖ ≤ ℓ * ‖Z - Z'‖ := by
    rw [hS1, hS2'', ← map_sub]
    exact hL _
  -- the bound of `Z'`
  have h1 : ‖Z'‖ ≤ (1 + 13 / 10 * t) * ‖V‖ + t * (1 / 2 + 193 / 1000 * t) * (q * ‖Z'‖) := by
    rw [hZ2]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_evalSeries_le_of_partial_sums isAbsSummable_exp hSt' hS2' (sum_exp_le ht0.le)
        V).trans (by gcongr)
    · refine (norm_evalSeries_le_of_partial_sums isAbsSummable_expTail hSt' hS2'
        (sum_tail_le ht0 ht1) Y').trans ?_
      rw [← hZ2]
      gcongr
  -- the contraction
  have h2 : ‖Z - Z'‖ ≤ (1 + 13 / 10 * t) * (2 * (ℓ * ‖Z - Z'‖) * ‖V‖) +
      (1 / 2 + 42 / 100 * t) * (2 * (ℓ * ‖Z - Z'‖) * (q * ‖Z'‖)) +
      t * (1 / 2 + 193 / 1000 * t) * (q * ‖Z - Z'‖) := by
    have h3 : Z - Z' = (evalSeries (PowerSeries.exp ℝ) (adMap S) V -
          evalSeries (PowerSeries.exp ℝ) (adMap S') V) -
        (evalSeries (PowerSeries.mk expTailCoeff) (adMap S) Y' -
          evalSeries (PowerSeries.mk expTailCoeff) (adMap S') Y') -
        evalSeries (PowerSeries.mk expTailCoeff) (adMap S) (Y - Y') := by
      rw [map_sub]
      nth_rw 1 [hZ1, hZ2]
      abel
    have h4 := norm_evalSeries_sub_le_of_partial_sums isAbsSummable_exp hSt hSt' hS2 hS2'
      (sum_exp_deriv_le ht0.le) V
    have h5 := norm_evalSeries_sub_le_of_partial_sums isAbsSummable_expTail hSt hSt' hS2 hS2'
      (sum_tail_deriv_le ht0 ht1) Y'
    have h6 := norm_evalSeries_le_of_partial_sums isAbsSummable_expTail hSt hS2
      (sum_tail_le ht0 ht1) (Y - Y')
    have h7 : ‖Z - Z'‖ ≤ ‖evalSeries (PowerSeries.exp ℝ) (adMap S) V -
          evalSeries (PowerSeries.exp ℝ) (adMap S') V‖ +
        ‖evalSeries (PowerSeries.mk expTailCoeff) (adMap S) Y' -
          evalSeries (PowerSeries.mk expTailCoeff) (adMap S') Y'‖ +
        ‖evalSeries (PowerSeries.mk expTailCoeff) (adMap S) (Y - Y')‖ :=
      (congrArg norm h3).le.trans ((norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _))
    refine h7.trans (add_le_add (add_le_add (h4.trans ?_) (h5.trans ?_)) (h6.trans ?_))
    all_goals gcongr
  have h3 := eq_zero_of_contraction ht0 ht1 hqt hq1 hℓ hw (norm_nonneg _) h1 h2
  rw [hS1, hS2'', sub_eq_zero.mp (norm_eq_zero.mp h3)]

omit [CompleteSpace A] in
private theorem two_ell_le (hB : P.HasBounds q ℓ) {v : ℝ} (hV : 5 * (1 + q) * ℓ * v ≤ 1) :
    2 * ℓ * v ≤ 1 / (2 * (1 + q)) := by
  have hq0 : 0 < 1 + q := by linarith [hB.one_le]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Existence and uniqueness of the Schrieffer–Wolff generator**, with the normalization
`L (δ S) = S`. Let `δ` be a closed derivation of a complete normed algebra with a splitting such
that `L 𝒟 = 0`, `‖X - 𝒟 X‖ ≤ q ‖X‖`, `‖L X‖ ≤ ℓ ‖X‖`, and let `5 (1 + q) ℓ ‖V‖ ≤ 1`. There is
exactly one `S` in the domain of `δ` with `L (δ S) = S` and `‖S‖ ≤ 1 / (2 (1 + q))` such that
`δ(e^S) = e^S V - K e^S` for some `K` in the range of `𝒟`. -/
theorem existsUnique_of_prim_diag (hP : ∀ X, P.prim (P.diag X) = 0) (hδ : IsClosedDerivation δ)
    (hB : P.HasBounds q ℓ) {V : A} (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) :
    ∃! S : A, ((∃ Y, (S, Y) ∈ δ.graph ∧ P.prim Y = S) ∧ ‖S‖ ≤ 1 / (2 * (1 + q))) ∧
      ∃ K ∈ Set.range P.diag,
        (NormedSpace.exp S, NormedSpace.exp S * V - K * NormedSpace.exp S) ∈ δ.graph := by
  have hV' : 5 * (1 + q) * ℓ * ‖V‖ * ‖(1 : ℂ)‖ ≤ 1 := by rwa [norm_one, mul_one]
  have h1 := P.exp_generator_smul_mem_graph hB hV' hδ
  have h2 := P.norm_generator_smul_le hB hV'
  rw [one_smul] at h1
  rw [norm_one, mul_one] at h2
  have h3 : P.prim (P.series (Pi.single 1 V) 1 - P.diag (P.series (Pi.single 1 V) 1)) =
      P.generator (Pi.single 1 V) 1 := by rw [map_sub, hP, sub_zero, generator]
  refine ⟨P.generator (Pi.single 1 V) 1, ⟨⟨⟨_, P.mem_graph _, h3⟩,
    h2.trans (two_ell_le hB hV)⟩, _, ⟨_, rfl⟩, h1⟩, ?_⟩
  rintro S ⟨⟨⟨Y, hS, hS0⟩, hn⟩, K, hK, hS'⟩
  exact eq_of_mem_graph hP hδ hB hV hS hS0 hn hK hS' (P.mem_graph _) h3
    (h2.trans (two_ell_le hB hV)) ⟨_, rfl⟩ h1

/-- **Existence and uniqueness of the Schrieffer–Wolff generator.** Let `δ` be a closed derivation
of a complete normed algebra with a reduced splitting, `‖X - 𝒟 X‖ ≤ q ‖X‖`, `‖L X‖ ≤ ℓ ‖X‖`, and let
`5 (1 + q) ℓ ‖V‖ ≤ 1`. There is exactly one `S` in the domain of `δ` with `𝒟 S = 0` and
`‖S‖ ≤ 1 / (2 (1 + q))` such that `δ(e^S) = e^S V - K e^S` for some `K` in the range of `𝒟`. -/
theorem existsUnique (hP : P.IsReduced) (hδ : IsClosedDerivation δ) (hB : P.HasBounds q ℓ) {V : A}
    (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) :
    ∃! S : A, ((∃ Y, (S, Y) ∈ δ.graph) ∧ P.diag S = 0 ∧ ‖S‖ ≤ 1 / (2 * (1 + q))) ∧
      ∃ K ∈ Set.range P.diag,
        (NormedSpace.exp S, NormedSpace.exp S * V - K * NormedSpace.exp S) ∈ δ.graph := by
  refine (existsUnique_congr fun S ↦ and_congr_left fun _ ↦ ?_).mp
    (existsUnique_of_prim_diag hP.prim_diag hδ hB hV)
  constructor
  · rintro ⟨⟨Y, h1, h2⟩, h3⟩
    exact ⟨⟨Y, h1⟩, (hP.prim_eq_self_iff h1).mp h2, h3⟩
  · rintro ⟨⟨Y, h1⟩, h2, h3⟩
    exact ⟨⟨Y, h1, (hP.prim_eq_self_iff h1).mpr h2⟩, h3⟩

omit [CompleteSpace A] in
/-- `(T, T V - K T)` is in the graph of `[H₀, ·]` if and only if `T (H₀ + V) = (H₀ + K) T`. -/
theorem _root_.ManyBody.mem_graph_innerDerivation_iff {H₀ T V K : A} :
    (T, T * V - K * T) ∈ (innerDerivation H₀).graph ↔ T * (H₀ + V) = (H₀ + K) * T := by
  rw [mem_graph_innerDerivation, Ring.lie_def, mul_add, add_mul, sub_eq_sub_iff_add_eq_add,
    add_comm (T * V), eq_comm]

private theorem conj_sub_iff {H₀ V S K : A} :
    (NormedSpace.exp S, NormedSpace.exp S * V - K * NormedSpace.exp S) ∈
        (innerDerivation H₀).graph ↔
      K = NormedSpace.exp S * (H₀ + V) * NormedSpace.exp (-S) - H₀ := by
  have h1 := exp_neg_mul_exp S
  have h2 := exp_neg_mul_exp (-S)
  rw [neg_neg] at h2
  rw [mem_graph_innerDerivation_iff]
  constructor
  · intro h
    rw [h, mul_assoc, h1, mul_one, add_sub_cancel_left]
  · rintro rfl
    rw [add_sub_cancel, mul_assoc, h2, mul_one]

/-- **Existence and uniqueness of the Schrieffer–Wolff generator for an element `H₀`**: for
`5 (1 + q) ℓ ‖V‖ ≤ 1` there is exactly one `S` with `𝒟 S = 0` and `‖S‖ ≤ 1 / (2 (1 + q))` such that
`e^S (H₀ + V) e^{-S} - H₀` is in the range of `𝒟`. -/
theorem existsUnique_conj {H₀ : A} {P : BlockSplitting (innerDerivation H₀)} (hP : P.IsReduced)
    (hB : P.HasBounds q ℓ) {V : A} (hV : 5 * (1 + q) * ℓ * ‖V‖ ≤ 1) :
    ∃! S : A, P.diag S = 0 ∧ ‖S‖ ≤ 1 / (2 * (1 + q)) ∧
      NormedSpace.exp S * (H₀ + V) * NormedSpace.exp (-S) - H₀ ∈ Set.range P.diag := by
  refine (existsUnique_congr fun S ↦ ?_).mp
    (existsUnique hP (isClosedDerivation_inner H₀) hB hV)
  constructor
  · rintro ⟨⟨-, h1, h2⟩, K, hK, h3⟩
    exact ⟨h1, h2, conj_sub_iff.mp h3 ▸ hK⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨⟨_, mem_graph_innerDerivation.mpr rfl⟩, h1, h2⟩, _, h3, conj_sub_iff.mpr rfl⟩

/-! ### The other block-diagonalizations -/

omit [CompleteSpace A] in
/-- **Other solutions**: if `T` transforms `H₀ + V` to `H₀ + K` and `δ(u) = 0`, `u u' = 1`, then
`u T` transforms it to `H₀ + u K u'`. -/
theorem mul_mem_graph (hδ : IsClosedDerivation δ) {T V K u u' : A}
    (h : (T, T * V - K * T) ∈ δ.graph) (hu : (u, 0) ∈ δ.graph) (hu' : u' * u = 1) :
    (u * T, u * T * V - u * K * u' * (u * T)) ∈ δ.graph := by
  convert hδ.mul_mem hu h using 2
  rw [zero_mul, zero_add, mul_sub, mul_assoc _ u', ← mul_assoc u', hu', one_mul, mul_assoc u T,
    mul_assoc u K]

omit [CompleteSpace A] in
/-- **Approximate solutions**: let `L` be linear over the range of `𝒟` from both sides. If `u`
intertwines two block-diagonal perturbations up to an error `F`, `δ(u) = u K - K' u - F`, then
`(1 - (‖K‖ + ‖K'‖) ℓ) ‖u - 𝒟 u‖ ≤ ℓ ‖F‖`: the element `u` is block-diagonal up to a multiple of the
error. -/
theorem norm_sub_diag_le_of_mem_graph (hP : P.IsReduced) (hL : ∀ X, ‖P.prim X‖ ≤ ℓ * ‖X‖)
    (hl : ∀ K ∈ Set.range P.diag, ∀ X, P.prim (K * X) = K * P.prim X)
    (hr : ∀ K ∈ Set.range P.diag, ∀ X, P.prim (X * K) = P.prim X * K) {u K K' F : A}
    (hK : K ∈ Set.range P.diag) (hK' : K' ∈ Set.range P.diag)
    (h : (u, u * K - K' * u - F) ∈ δ.graph) :
    (1 - (‖K‖ + ‖K'‖) * ℓ) * ‖u - P.diag u‖ ≤ ℓ * ‖F‖ := by
  set w := u - P.diag u with hw
  have h1 : w = P.prim w * K - K' * P.prim w - P.prim F := by
    have h2 : P.prim w = P.prim u := by rw [hw, map_sub, hP.prim_diag, sub_zero]
    rw [h2, ← hr K hK, ← hl K' hK', ← map_sub, ← map_sub, hP.prim_apply h]
  have h3 : ‖w‖ ≤ (‖K‖ + ‖K'‖) * ℓ * ‖w‖ + ℓ * ‖F‖ := by
    calc ‖w‖ ≤ ‖P.prim w * K‖ + ‖K' * P.prim w‖ + ‖P.prim F‖ :=
          (congrArg norm h1).le.trans ((norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _))
      _ ≤ ‖P.prim w‖ * ‖K‖ + ‖K'‖ * ‖P.prim w‖ + ℓ * ‖F‖ :=
          add_le_add (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) (hL F)
      _ = (‖K‖ + ‖K'‖) * ‖P.prim w‖ + ℓ * ‖F‖ := by ring
      _ ≤ (‖K‖ + ‖K'‖) * (ℓ * ‖w‖) + ℓ * ‖F‖ := by gcongr; exact hL w
      _ = _ := by ring
  linarith

omit [CompleteSpace A] in
/-- **All solutions**: let `L` be linear over the range of `𝒟` from both sides. If `u` intertwines
two block-diagonal perturbations, `δ(u) = u K - K' u`, and `(‖K‖ + ‖K'‖) ℓ < 1`, then `u` is
block-diagonal. For two transformations `T`, `T'` of the same `H₀ + V` this applies to
`u = T' T⁻¹`. -/
theorem mem_range_diag (hP : P.IsReduced) (hL : ∀ X, ‖P.prim X‖ ≤ ℓ * ‖X‖)
    (hl : ∀ K ∈ Set.range P.diag, ∀ X, P.prim (K * X) = K * P.prim X)
    (hr : ∀ K ∈ Set.range P.diag, ∀ X, P.prim (X * K) = P.prim X * K) {u K K' : A}
    (hK : K ∈ Set.range P.diag) (hK' : K' ∈ Set.range P.diag) (hs : (‖K‖ + ‖K'‖) * ℓ < 1)
    (h : (u, u * K - K' * u) ∈ δ.graph) : u ∈ Set.range P.diag := by
  have h1 := norm_sub_diag_le_of_mem_graph hP hL hl hr hK hK' (F := 0) (by rwa [sub_zero])
  rw [norm_zero, mul_zero] at h1
  have h2 : ‖u - P.diag u‖ = 0 := by nlinarith [norm_nonneg (u - P.diag u)]
  exact ⟨u, (sub_eq_zero.mp (norm_eq_zero.mp h2)).symm⟩

end BlockSplitting

end ManyBody
