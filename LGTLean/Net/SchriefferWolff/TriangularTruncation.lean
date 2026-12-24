/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The one-sided bound fails for two unbounded blocks

Let `T = a ⊕ (-b)` with positive diagonal matrices `a, b ≥ 1`, so that `T` has the gap `(-1, 1)`,
and let `X` map the second block to the first. The solution of `[S, T] = X` with an off-diagonal `S`
satisfies `a S + S b = Y b` with `Y = X T⁻¹`, up to a common sign, that is,
`S_jk = Y_jk b_k / (a_j + b_k)`. If `‖S‖` were at most `C ‖X T⁻¹‖` with a constant `C` for all `a`
and `b`, the inverse of the commutator would be bounded on the operators that are bounded relative
to `T` on one side, `LGTLean.Net.SchriefferWolff.GraphNorm`. This is false
(`ManyBody.exists_one_sided_solution_norm_gt`): for `a_j = 4^{2j}` and `b_k = 4^{2k+1}` the factor
`b_k / (a_j + b_k)` is at least `1 / 2` above the diagonal and at most `1 / 4` below it, so that the
map is close to the truncation to the upper triangle, whose norm grows as the logarithm of the size.
The eigenvalues in this example grow geometrically within each block, so growth of the gaps does not
help. The direct sum of the examples is a single `T` for which the inverse is unbounded.

The way out is that `T⁻¹ X` is bounded as well if `X` is part of a symmetric relatively bounded
operator. With both bounds the inverse is bounded, see `LGTLean.Net.SchriefferWolff.HalfLines` and
`LGTLean.Net.SchriefferWolff.Clusters`.

The matrix `Y` is that of Hilbert's inequality, `Y_jk = 1 / (π (k - j))` for `j ≠ k`. The bound
`‖Y‖ ≤ 1` follows from
`x* (1 - H) x = (2 π²)⁻¹ ∫ t |∑ j, conj (x_j) e^{ijt}|² dt ≥ 0` over `[0, 2 π]` with `Y = i H`.

The file states no gauge theory and belongs in QICLean.

*Source.* I. Schur, J. reine angew. Math. 140 (1911) 1–28, for the constant `π` in Hilbert's
inequality; K. R. Davidson, *Nest Algebras*, Longman (1988), for the triangular truncation.

## Main results

* `ManyBody.exists_one_sided_solution_norm_gt` — there is no one-sided bound.
-/

open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory

namespace ManyBody

/-- `∫ t e^{i n t} dt = 2 π / (i n)` over `[0, 2 π]` for an integer `n ≠ 0`. -/
private theorem integral_mul_exp {n : ℤ} (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (t : ℂ) * Complex.exp (Complex.I * n * t) =
      2 * Real.pi / (Complex.I * n) := by
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * n * t) *
      (t / (Complex.I * n) + 1 / (n : ℂ) ^ 2)) (t * Complex.exp (Complex.I * n * t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have h2 := (h1.const_mul (Complex.I * n)).cexp.mul
      ((h1.div_const (Complex.I * n)).add_const (1 / (n : ℂ) ^ 2))
    convert! h2 using 1
    field_simp
    linear_combination -Complex.I_sq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h3 : Complex.exp (Complex.I * n * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    exact ⟨n, by push_cast; ring⟩
  rw [h3]
  simp

/-- The matrix `i / (j - k)`, `j ≠ k`, of Hilbert's inequality, divided by `π`. -/
private noncomputable def hilbertMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun j k ↦
  if j = k then 0 else Complex.I / (Real.pi * ((j : ℂ) - k))

/-- `1 - H ≥ 0`, because `1 - H` has the entries `∫ t e^{i (j - k) t} dt / (2 π²)`. -/
private theorem posSemidef_one_sub (N : ℕ) : (1 - hilbertMatrix N).PosSemidef := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hentry : ∀ j k : Fin N, (1 - hilbertMatrix N) j k = 1 / (2 * (Real.pi : ℂ) ^ 2) *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (t : ℂ) * Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * t) := fun j k ↦ by
    rcases eq_or_ne j k with rfl | hjk
    · have h1 : ∫ t in (0 : ℝ)..(2 * Real.pi), (t : ℂ) = 2 * (Real.pi : ℂ) ^ 2 := by
        rw [intervalIntegral.integral_ofReal, integral_id]
        push_cast
        ring
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, hilbertMatrix, ite_true, sub_self,
        Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one, h1, sub_zero]
      field_simp
    · have h1 : (j : ℤ) - (k : ℤ) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast fun h ↦ hjk (Fin.ext h)
      have h2 : (j : ℂ) - k ≠ 0 := by exact_mod_cast (Int.cast_ne_zero (α := ℂ)).mpr h1
      rw [integral_mul_exp h1, Matrix.sub_apply, Matrix.one_apply_ne hjk, hilbertMatrix,
        ite_eq_right hjk]
      push_cast
      field_simp
      linear_combination -Complex.I_sq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · refine Matrix.ext fun j k ↦ ?_
    rw [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.sub_apply, hilbertMatrix,
      hilbertMatrix]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    · rw [Matrix.one_apply_ne hjk, Matrix.one_apply_ne hjk.symm, ite_eq_right hjk,
        ite_eq_right hjk.symm]
      rw [zero_sub, zero_sub, Complex.star_def, map_neg, map_div₀, map_mul, map_sub, Complex.conj_I,
        Complex.conj_ofReal, Complex.conj_natCast, Complex.conj_natCast, ← neg_sub (j : ℂ) k,
        mul_neg, neg_div_neg_eq]
  · set g : ℝ → ℂ := fun t ↦ ∑ j : Fin N, star (x j) * Complex.exp (Complex.I * (j : ℂ) * t) with hg
    have h1 : star x ⬝ᵥ (1 - hilbertMatrix N).mulVec x =
        1 / (2 * (Real.pi : ℂ) ^ 2) *
          ∫ t in (0 : ℝ)..(2 * Real.pi), ((t * ‖g t‖ ^ 2 : ℝ) : ℂ) := by
      have h2 : ∀ t : ℝ, ((t * ‖g t‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin N, ∑ k : Fin N,
          star (x j) * x k *
            ((t : ℂ) * Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * t)) := fun t ↦ by
        have h3 : ((‖g t‖ ^ 2 : ℝ) : ℂ) = g t * star (g t) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [Complex.ofReal_mul, h3, hg]
        simp only [star_sum, star_mul, star_star]
        rw [Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        have h4 : Complex.exp (Complex.I * (((j : ℤ) - (k : ℤ) : ℤ) : ℂ) * t) =
            Complex.exp (Complex.I * (j : ℂ) * t) *
              star (Complex.exp (Complex.I * (k : ℂ) * t)) := by
          rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
          congr 1
          simp only [map_mul, Complex.conj_I, Complex.conj_natCast, Complex.conj_ofReal]
          push_cast
          ring
        rw [h4]
        ring
      simp only [h2]
      rw [intervalIntegral.integral_finsetSum fun j _ ↦ by
        apply Continuous.intervalIntegrable; fun_prop, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum fun k _ ↦ by
        apply Continuous.intervalIntegrable; fun_prop, Finset.mul_sum, Matrix.mulVec, dotProduct,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, hentry, Pi.star_apply]
      ring
    rw [h1, intervalIntegral.integral_ofReal]
    have h2 : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), t * ‖g t‖ ^ 2 :=
      intervalIntegral.integral_nonneg (by positivity) fun t ht ↦
        mul_nonneg ht.1 (sq_nonneg _)
    have h3 : (0 : ℝ) ≤ 1 / (2 * Real.pi ^ 2) * ∫ t in (0 : ℝ)..(2 * Real.pi), t * ‖g t‖ ^ 2 := by
      positivity
    exact_mod_cast h3

/-- **Hilbert's inequality** for finite matrices: `‖H‖ ≤ 1`. -/
private theorem norm_hilbertMatrix_le (N : ℕ) : ‖hilbertMatrix N‖ ≤ 1 := by
  have h1 := posSemidef_one_sub N
  have h2 : (1 + hilbertMatrix N).PosSemidef := by
    convert h1.transpose using 1
    refine Matrix.ext fun j k ↦ ?_
    rw [Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply, hilbertMatrix, hilbertMatrix]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    · rw [Matrix.one_apply_ne hjk, Matrix.one_apply_ne hjk.symm, ite_eq_right hjk,
        ite_eq_right hjk.symm, ← neg_sub (j : ℂ) k, mul_neg, div_neg, sub_neg_eq_add]
  have hs : IsSelfAdjoint (hilbertMatrix N) := by
    have h3 := (Matrix.isHermitian_one (α := ℂ)).sub h1.isHermitian
    rwa [sub_sub_cancel] at h3
  have hle : hilbertMatrix N ≤ algebraMap ℝ _ 1 := by
    rw [map_one, ← sub_nonneg]
    exact h1.nonneg
  have hge : -hilbertMatrix N ≤ algebraMap ℝ _ 1 := by
    rw [map_one, ← sub_nonneg, sub_neg_eq_add]
    exact h2.nonneg
  rcases isEmpty_or_nonempty (Fin N) with hN | hN
  · rw [Subsingleton.elim (hilbertMatrix N) 0, norm_zero]
    exact zero_le_one
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum (hilbertMatrix N) hs with h3 | h3
  · exact (le_algebraMap_iff_spectrum_le hs).mp hle _ h3
  · refine (le_algebraMap_iff_spectrum_le hs.neg).mp hge _ ?_
    rw [← spectrum.neg_eq, Set.mem_neg]
    exact h3

/-- The upper triangle of `1 / (k - j)` has a sum of order `M log M`. -/
private theorem mul_harmonic_le (M : ℕ) : (M : ℝ) * ∑ d ∈ Finset.range M, 1 / ((d : ℝ) + 1) ≤
    ∑ j ∈ Finset.range (2 * M), ∑ k ∈ Finset.range (2 * M),
      if j < k then 1 / ((k : ℝ) - j) else 0 := by
  have h0 : ∀ j k : ℕ, 0 ≤ if j < k then 1 / ((k : ℝ) - j) else 0 := fun j k ↦ by
    split_ifs with h
    · have : (j : ℝ) < k := by exact_mod_cast h
      exact one_div_nonneg.mpr (by linarith)
    · exact le_rfl
  have h1 : ∀ j ∈ Finset.range M, ∑ d ∈ Finset.range M, 1 / ((d : ℝ) + 1) ≤
      ∑ k ∈ Finset.range (2 * M), if j < k then 1 / ((k : ℝ) - j) else 0 := fun j hj ↦ by
    have h2 : ∑ d ∈ Finset.range M, 1 / ((d : ℝ) + 1) =
        ∑ k ∈ (Finset.range M).map (addLeftEmbedding (j + 1)),
          if j < k then 1 / ((k : ℝ) - j) else 0 := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [addLeftEmbedding_apply, ite_eq_left (by omega)]
      push_cast
      congr 1
      ring
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_) fun k _ _ ↦ h0 j k
    simp only [Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply] at hk hj ⊢
    omega
  calc (M : ℝ) * ∑ d ∈ Finset.range M, 1 / ((d : ℝ) + 1)
      = ∑ _j ∈ Finset.range M, ∑ d ∈ Finset.range M, 1 / ((d : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range (2 * M),
          if j < k then 1 / ((k : ℝ) - j) else 0 := Finset.sum_le_sum h1
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.mpr (by omega)) fun j _ _ ↦ Finset.sum_nonneg fun k _ ↦ h0 j k

/-- **No one-sided bound for two unbounded blocks.** For every `C` there are finite positive
diagonal matrices `a, b ≥ 1` and a matrix `Y` with `‖Y‖ ≤ 1` such that the solution `S` of
`a S + S b = Y b` has `‖S‖ > C`. -/
theorem exists_one_sided_solution_norm_gt (C : ℝ) :
    ∃ (N : ℕ) (a b : Fin N → ℝ) (Y S : Matrix (Fin N) (Fin N) ℂ),
      (∀ j, 1 ≤ a j) ∧ (∀ k, 1 ≤ b k) ∧ ‖Y‖ ≤ 1 ∧
      (∀ j k, (a j : ℂ) * S j k + S j k * b k = Y j k * b k) ∧ C < ‖S‖ := by
  have hpi := Real.pi_pos
  obtain ⟨M, hM, hM0⟩ := ((Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop
    (8 * Real.pi * C)).and (Filter.eventually_gt_atTop 0)).exists
  set a : ℕ → ℝ := fun j ↦ 4 ^ (2 * j) with ha
  set b : ℕ → ℝ := fun k ↦ 4 ^ (2 * k + 1) with hb
  have ha0 : ∀ j, 0 < a j := fun j ↦ by positivity
  have hb0 : ∀ k, 0 < b k := fun k ↦ by positivity
  set s : ℕ → ℕ → ℝ := fun j k ↦
    if j = k then 0 else 1 / (Real.pi * ((k : ℝ) - j)) * (b k / (a j + b k)) with hs
  set g : ℕ → ℕ → ℝ := fun j k ↦ if j < k then 1 / ((k : ℝ) - j) else 0 with hg
  have hsg : ∀ j k, (2 * Real.pi)⁻¹ * g j k - (4 * Real.pi)⁻¹ * g k j ≤ s j k := fun j k ↦ by
    simp only [hs, hg]
    rcases lt_trichotomy j k with h | rfl | h
    · have h1 : (0 : ℝ) < (k : ℝ) - j := by
        have : (j : ℝ) < k := by exact_mod_cast h
        linarith
      have h2 : 1 / 2 ≤ b k / (a j + b k) := by
        rw [div_le_div_iff₀ two_pos (add_pos (ha0 j) (hb0 k))]
        have h3 : a j ≤ b k := pow_le_pow_right₀ (by norm_num) (by omega)
        linarith
      rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right h.ne, mul_zero, sub_zero]
      calc (2 * Real.pi)⁻¹ * (1 / ((k : ℝ) - j)) =
            1 / (Real.pi * ((k : ℝ) - j)) * (1 / 2) := by field_simp
        _ ≤ _ := by gcongr
    · simp
    · have h1 : (0 : ℝ) < (j : ℝ) - k := by
        have : (k : ℝ) < j := by exact_mod_cast h
        linarith
      have h2 : b k / (a j + b k) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (add_pos (ha0 j) (hb0 k)) (by norm_num)]
        have h3 : 4 * b k ≤ a j := by
          rw [ha, hb]
          change 4 * 4 ^ (2 * k + 1) ≤ (4 : ℝ) ^ (2 * j)
          rw [← pow_succ']
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith [hb0 k]
      rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right h.ne', mul_zero, zero_sub,
        ← neg_sub (j : ℝ) k, mul_neg, div_neg, neg_mul, neg_le_neg_iff]
      calc 1 / (Real.pi * ((j : ℝ) - k)) * (b k / (a j + b k))
          ≤ 1 / (Real.pi * ((j : ℝ) - k)) * (1 / 4) := by gcongr
        _ = _ := by field_simp
  have hsum : (4 * Real.pi)⁻¹ * (M * ∑ d ∈ Finset.range M, 1 / ((d : ℝ) + 1)) ≤
      ∑ j ∈ Finset.range (2 * M), ∑ k ∈ Finset.range (2 * M), s j k := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.range (2 * M)) ↦
      Finset.sum_le_sum fun k (_ : k ∈ Finset.range (2 * M)) ↦ hsg j k
    refine le_trans ?_ h1
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun j k ↦ g k j), ← sub_mul,
      show (2 * Real.pi)⁻¹ - (4 * Real.pi)⁻¹ = (4 * Real.pi)⁻¹ by field_simp; norm_num]
    exact mul_le_mul_of_nonneg_left (mul_harmonic_le M) (by positivity)
  set S : Matrix (Fin (2 * M)) (Fin (2 * M)) ℂ := fun j k ↦ (s j k : ℂ) with hS
  refine ⟨2 * M, fun j ↦ a j, fun k ↦ b k, Complex.I • hilbertMatrix (2 * M), S,
    fun j ↦ one_le_pow₀ (by norm_num), fun k ↦ one_le_pow₀ (by norm_num), ?_, fun j k ↦ ?_, ?_⟩
  · rw [norm_smul, Complex.norm_I, one_mul]
    exact norm_hilbertMatrix_le _
  · rw [Matrix.smul_apply, hilbertMatrix, hS]
    simp only [hs]
    rcases eq_or_ne j k with rfl | hjk
    · simp
    · have h1 : (a j : ℂ) + b k ≠ 0 := by exact_mod_cast (add_pos (ha0 j) (hb0 k)).ne'
      have h2 : (j : ℂ) - k ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast fun h ↦ hjk (Fin.ext h)
      have h3 : (k : ℂ) - j ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr h2
      have h4 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
      rw [ite_eq_right (fun h ↦ hjk (Fin.ext h)), ite_eq_right hjk, smul_eq_mul]
      push_cast
      field_simp
      linear_combination (b k : ℂ) * ((j : ℂ) - k) * Complex.I_sq
  · set e : EuclideanSpace ℂ (Fin (2 * M)) := WithLp.toLp 2 fun _ ↦ 1 with he
    have hen : ‖e‖ ^ 2 = 2 * M := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [he]
    have h1 := S.l2_opNorm_mulVec e
    have h2 : (∑ j ∈ Finset.range (2 * M), ∑ k ∈ Finset.range (2 * M), s j k) ≤
        ‖S‖ * (2 * M) := by
      have h3 : inner ℂ e (WithLp.toLp 2 (S.mulVec e.ofLp)) =
          ((∑ j ∈ Finset.range (2 * M), ∑ k ∈ Finset.range (2 * M), s j k : ℝ) : ℂ) := by
        simp [he, hS, PiLp.inner_apply, Matrix.mulVec, dotProduct, Finset.sum_range]
      have h4 := norm_inner_le_norm (𝕜 := ℂ) e (WithLp.toLp 2 (S.mulVec e.ofLp))
      rw [h3, Complex.norm_real] at h4
      calc _ ≤ _ := Real.le_norm_self _
        _ ≤ _ := h4
        _ ≤ ‖e‖ * (‖S‖ * ‖e‖) := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
        _ = ‖S‖ * ‖e‖ ^ 2 := by ring
        _ = _ := by rw [hen]
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM0
    have h5 := hsum.trans h2
    have h6 : (M : ℝ) * ∑ d ∈ Finset.range M, 1 / ((d : ℝ) + 1) ≤
        4 * Real.pi * (‖S‖ * (2 * M)) := by
      rwa [inv_mul_le_iff₀ (by positivity)] at h5
    have h7 : (M : ℝ) * (8 * Real.pi * C) < M * (8 * Real.pi * ‖S‖) :=
      (mul_lt_mul_of_pos_left hM hM').trans_le (h6.trans_eq (by ring))
    exact lt_of_mul_lt_mul_left (lt_of_mul_lt_mul_left h7 hM'.le) (by positivity)

end ManyBody
