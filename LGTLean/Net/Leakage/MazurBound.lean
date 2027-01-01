/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.OddObservable

/-!
# Time averages of correlations and Mazur's inequality

For a Hermitian matrix `H` and a Hermitian matrix `X`, the mean over `[0, T]` of
`e^{itH} X e^{-itH}` converges for `T → ∞` to a Hermitian matrix that commutes with `H` and has the
same trace pairing as `X` with every matrix that commutes with `H`
(`ManyBody.exists_tendsto_mean_flow`). So the mean of the correlation `tr (X(t) Y)` converges, and
for `X = Y` and conserved Hermitian matrices `I_a` that are orthogonal in the trace pairing, the
limit is at least `Σ_a tr (X I_a)² / tr (I_a²)` (`ManyBody.exists_tendsto_mean_trace`). This is
Mazur's inequality. No hypothesis on the degeneracies of `H` is made.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT LGT.PeriodicAverage Matrix NormedSpace ProductFormula Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H X : Matrix ι ι ℂ}

/-- The mean of the evolution converges to the conserved part. -/
theorem exists_tendsto_mean_flow (hH : H.IsHermitian) (hX : X.IsHermitian) :
    ∃ B : Matrix ι ι ℂ, B.IsHermitian ∧ Commute H B ∧
      (∀ I, Commute H I → trace (X * I) = trace (B * I)) ∧
      Tendsto (fun T : ℝ ↦ (1 / T) • ∫ t in (0 : ℝ)..T, flow H t X) atTop (𝓝 B) := by
  obtain ⟨B, Z, h1, h2, -, -, hB⟩ := exists_average (n := fun _ ↦ 0) hH
    (commute_diagonalReal_iff.mpr fun _ _ h ↦ absurd rfl h) hX
    (commute_diagonalReal_iff.mpr fun _ _ h ↦ absurd rfl h)
  refine ⟨B, h1, h2, fun I hI ↦ ?_, ?_⟩
  · rw [hB, add_mul, trace_add, sub_mul, trace_sub, mul_assoc H, trace_mul_comm H, mul_assoc Z,
      mul_assoc Z, hI.eq, sub_self, add_zero]
  · have hflowB (t : ℝ) : flow H t B = B := by
      have h := flow_mul_left H 1 t h2.symm
      rw [mul_one] at h
      have h' : flow H t 1 = 1 := by
        have := flow_generator_add (M := (0 : Matrix ι ι ℂ)) (M' := H) (X := 1) t
          (Commute.zero_left _) (Commute.one_left _)
        rw [zero_add] at this
        rw [this]
        simp [flow]
      rw [h, h', mul_one]
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ t • B + Complex.I • flow H t Z) (flow H t X) t := by
      refine (((hasDerivAt_id t).smul_const B).add
        ((hasDerivAt_flow H Z t).const_smul Complex.I)).congr_deriv ?_
      have e : X = B + -(H * Z) + Z * H := by rw [hB]; abel
      rw [smul_lie', smul_smul, Complex.I_mul_I, neg_one_smul, Ring.lie_def, one_smul]
      conv_rhs => rw [e, flow_add, flow_add, hflowB]
      rw [← flow_mul_right H Z t (Commute.refl H)]
      have e2 : flow H t (-(H * Z)) = -(H * flow H t Z) := by
        rw [← flow_mul_left H Z t (Commute.refl H)]
        simp only [flow, mul_neg, neg_mul]
      rw [e2]
      abel
    have hint (T : ℝ) : ∫ t in (0 : ℝ)..T, flow H t X =
        T • B + Complex.I • (flow H T Z - Z) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
        ((continuous_flow H X).intervalIntegrable _ _), flow_zero, zero_smul, zero_add, smul_sub]
      abel
    have hlim : Tendsto (fun T : ℝ ↦ (1 / T) • (Complex.I • (flow H T Z - Z))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ ↦ 2 * ‖Z‖ / T) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      refine squeeze_zero_norm' ?_ h0
      filter_upwards [eventually_gt_atTop 0] with T hT
      rw [norm_smul, norm_smul, Complex.norm_I, one_mul, Real.norm_of_nonneg (by positivity),
        one_div, div_eq_inv_mul]
      gcongr
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_flow_le Z T hH]
    have h3 := hlim.const_add B
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    rw [hint, smul_add, smul_smul, one_div, inv_mul_cancel₀ hT.ne', one_smul]

omit [DecidableEq ι] in
theorem trace_mul_self_nonneg {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    0 ≤ (trace (A * A)).re := by
  have h : A * A = Aᴴ * A := by rw [hA.eq]
  rw [h]
  simp only [trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

omit [DecidableEq ι] in
/-- **Bessel's inequality** for the trace pairing of Hermitian matrices. -/
theorem sum_trace_sq_div_le {κ : Type*} {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : Finset κ)
    {I : κ → Matrix ι ι ℂ} (hI : ∀ a ∈ s, (I a).IsHermitian)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → (trace (I a * I b)).re = 0) :
    ∑ a ∈ s, (trace (A * I a)).re ^ 2 / (trace (I a * I a)).re ≤ (trace (A * A)).re := by
  classical
  let c : κ → ℝ := fun a ↦ (trace (A * I a)).re / (trace (I a * I a)).re
  let S : Matrix ι ι ℂ := ∑ a ∈ s, c a • I a
  have hS : S.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [conjTranspose_smul, (hI a ha).eq, star_trivial]
  have h0 := trace_mul_self_nonneg (hA.sub hS)
  have h1 : (trace (A * S)).re = ∑ a ∈ s, c a * (trace (A * I a)).re := by
    simp only [S, Finset.mul_sum, trace_sum, Complex.re_sum, mul_smul_comm, trace_smul,
      Complex.real_smul, Complex.re_ofReal_mul]
  have h2 : (trace (S * S)).re = ∑ a ∈ s, c a ^ 2 * (trace (I a * I a)).re := by
    simp only [S, Finset.sum_mul, Finset.mul_sum, trace_sum, Complex.re_sum, mul_smul_comm,
      smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.sum_eq_single_of_mem a ha fun b hb hba ↦ by
      rw [horth _ hb _ ha hba, mul_zero, mul_zero]]
    ring
  have h3 : (trace ((A - S) * (A - S))).re =
      (trace (A * A)).re - 2 * (trace (A * S)).re + (trace (S * S)).re := by
    rw [sub_mul, mul_sub, mul_sub, trace_sub, trace_sub, trace_sub, trace_mul_comm S A]
    simp only [Complex.sub_re]
    ring
  rw [h3, h1, h2] at h0
  have h4 : ∀ a ∈ s, (trace (A * I a)).re ^ 2 / (trace (I a * I a)).re =
      2 * (c a * (trace (A * I a)).re) - c a ^ 2 * (trace (I a * I a)).re := by
    intro a _
    simp only [c]
    rcases eq_or_ne (trace (I a * I a)).re 0 with h | h
    · simp [h]
    · field_simp
      ring
  rw [Finset.sum_congr rfl h4, Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith

/-- **Mazur's inequality for a family of observables.** The means over the time of the correlations
`tr (X_i(t) X_j)` converge, and the matrix of the limits, as a quadratic form, is at least the one
of the projections of the `X_i` onto any orthogonal family of conserved matrices. -/
theorem exists_tendsto_mean_trace {η : Type*} [Fintype η] (hH : H.IsHermitian)
    {X : η → Matrix ι ι ℂ} (hX : ∀ i, (X i).IsHermitian) :
    ∃ A : η → η → ℝ,
      (∀ i j, Tendsto (fun T : ℝ ↦ (1 / T) * ∫ t in (0 : ℝ)..T,
        (trace (flow H t (X i) * X j)).re) atTop (𝓝 (A i j))) ∧
      ∀ {κ : Type*} (s : Finset κ) {I : κ → Matrix ι ι ℂ}, (∀ a ∈ s, (I a).IsHermitian) →
        (∀ a ∈ s, Commute H (I a)) →
        (∀ a ∈ s, ∀ b ∈ s, a ≠ b → (trace (I a * I b)).re = 0) → ∀ v : η → ℝ,
        ∑ a ∈ s, (∑ i, v i * (trace (X i * I a)).re) ^ 2 / (trace (I a * I a)).re ≤
          ∑ i, ∑ j, v i * v j * A i j := by
  choose B hB hHB htr hlim using fun i ↦ exists_tendsto_mean_flow hH (hX i)
  refine ⟨fun i j ↦ (trace (B i * X j)).re, fun i j ↦ ?_, ?_⟩
  · let ℓ : Matrix ι ι ℂ →ₗ[ℝ] ℝ :=
      { toFun := fun A ↦ (trace (A * X j)).re
        map_add' := fun A A' ↦ by rw [add_mul, trace_add, Complex.add_re]
        map_smul' := fun c A ↦ by
          rw [smul_mul_assoc, trace_smul, Complex.real_smul, Complex.re_ofReal_mul]; rfl }
    let ℓ' : Matrix ι ι ℂ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ℓ
    have h := (ℓ'.continuous.tendsto (B i)).comp (hlim i)
    refine h.congr fun T ↦ ?_
    rw [Function.comp_apply, map_smul, smul_eq_mul,
      ← ℓ'.intervalIntegral_comp_comm ((continuous_flow H (X i)).intervalIntegrable _ _)]
    rfl
  · intro κ s I hI hHI horth v
    let S : Matrix ι ι ℂ := ∑ i, v i • B i
    have hS : S.IsHermitian := by
      unfold Matrix.IsHermitian
      rw [conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [conjTranspose_smul, (hB i).eq, star_trivial]
    have h1 (Y : Matrix ι ι ℂ) : (trace (S * Y)).re = ∑ i, v i * (trace (B i * Y)).re := by
      simp only [S, Finset.sum_mul, trace_sum, Complex.re_sum, smul_mul_assoc, trace_smul,
        Complex.real_smul, Complex.re_ofReal_mul]
    have h2 : (trace (S * S)).re =
        ∑ i, ∑ j, v i * v j * (trace (B i * X j)).re := by
      rw [h1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [trace_mul_comm, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← htr j (B i) (hHB i), trace_mul_comm (X j), mul_assoc]
    have h3 : ∀ a ∈ s, (∑ i, v i * (trace (X i * I a)).re) = (trace (S * I a)).re := by
      intro a ha
      rw [h1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [htr i (I a) (hHI a ha)]
    rw [← h2, Finset.sum_congr rfl fun a ha ↦ by rw [h3 a ha]]
    exact sum_trace_sq_div_le hS s hI horth

end ManyBody

end
