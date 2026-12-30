/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntervalPacket
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Comparing time orbits by their energy laws

A positive part of the spectral measure gives a smaller orbit in the sense
that a linear contraction sends the full trajectory to the smaller one,
time by time. Only the two Gram kernels are needed. In particular no common
spectral representation of the two systems is assumed.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace Real

noncomputable section

namespace ManyBody.UnitaryFlow

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

/-- The phase of a real energy at time `t` in the sign convention of the flow. -/
def energyPhase (t e : ℝ) : ℂ := Complex.exp (-(t : ℂ) * e * Complex.I)

@[simp] theorem norm_energyPhase (t e : ℝ) : ‖energyPhase t e‖ = 1 := by
  simp [energyPhase, Complex.norm_exp]

theorem memLp_energyPhase (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    MemLp (energyPhase t) 2 μ :=
  MemLp.of_bound (by unfold energyPhase; fun_prop) 1 (by simp)

/-- The time orbit in the cyclic spectral representation, for a finite
positive measure that need not have total mass one. -/
def energyWave (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) : Lp ℂ 2 μ :=
  (memLp_energyPhase μ t).toLp _

theorem coe_energyWave (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    energyWave μ t =ᵐ[μ] energyPhase t :=
  (memLp_energyPhase μ t).coeFn_toLp

theorem inner_energyWave (μ : Measure ℝ) [IsFiniteMeasure μ] (s t : ℝ) :
    ⟪energyWave μ s, energyWave μ t⟫_ℂ = charFun μ (s - t) := by
  rw [L2.inner_def, charFun_apply_real]
  apply integral_congr_ae
  filter_upwards [coe_energyWave μ s, coe_energyWave μ t] with e hs ht
  simp only [hs, ht, RCLike.inner_apply, energyPhase, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add, Complex.ofReal_sub]
  congr 1
  ring

theorem norm_sq_energyWave (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    ‖energyWave μ t‖ ^ 2 = μ.real univ := by
  have h := inner_energyWave μ t t
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), h, sub_self, charFun_zero]
  rfl

private theorem extend_trajectory [CompleteSpace K] [CompleteSpace H]
    {M : Type*} [AddCommGroup M] [Module ℂ M] (V : M →ₗ[ℂ] K) (W : M →ₗ[ℂ] H)
    (h : ∀ a, ‖W a‖ ≤ ‖V a‖) :
    ∃ C : K →L[ℂ] H, ‖C‖ ≤ 1 ∧ ∀ a, C (V a) = W a := by
  obtain ⟨R, hR⟩ := V.rangeRestrict.exists_rightInverse_of_surjective V.range_rangeRestrict
  have hr (x : V.range) : V (R x) = x :=
    congrArg Subtype.val (DFunLike.congr_fun hR x)
  let F := W.comp R
  have hF (x : V.range) : ‖F x‖ ≤ 1 * ‖x‖ := by
    simpa [F, hr] using h (R x)
  let A := F.mkContinuous 1 hF
  let S := V.range.topologicalClosure
  have hS : IsClosed (S : Set K) := V.range.isClosed_topologicalClosure
  let : CompleteSpace S := hS.completeSpace_coe
  let e : V.range →L[ℂ] S :=
    V.range.subtypeL.codRestrict S fun x ↦ V.range.le_topologicalClosure x.property
  have hd : DenseRange e := by
    intro x
    refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    obtain ⟨y, hy, he⟩ := Metric.mem_closure_iff.mp
      (show (x : K) ∈ closure (V.range : Set K) from x.property) ε hε
    exact ⟨e ⟨y, hy⟩, mem_range_self _, he⟩
  have hi : Isometry e := fun _ _ ↦ rfl
  refine ⟨(A.extend e).comp S.orthogonalProjectionOnto, ?_, fun a ↦ ?_⟩
  · have hb : ‖A.extend e‖ ≤ 1 := by
      have hb₁ := A.opNorm_extend_le (N := 1) hd (fun x ↦ by
        simpa using (show ‖x‖ ≤ ‖e x‖ from le_rfl))
      have hb₂ : ‖A‖ ≤ 1 := F.mkContinuous_norm_le zero_le_one hF
      exact hb₁.trans (by simpa using hb₂)
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hb).trans S.orthogonalProjectionOnto_norm_le)
  · let x := V.rangeRestrict a
    change A.extend e (S.orthogonalProjectionOnto (e x : S)) = W a
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      A.extend_eq hd hi.isUniformInducing]
    change W (R x) = W a
    apply sub_eq_zero.mp
    rw [← map_sub, ← norm_le_zero_iff]
    apply (h _).trans
    rw [map_sub, hr, show (x : K) = V a from rfl, sub_self, norm_zero]

theorem energyLaw_add (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (t : ℝ) :
    charFun (μ + ν) t = charFun μ t + charFun ν t := by
  simp only [charFun_apply_real]
  apply integral_add_measure
  all_goals exact Integrable.of_bound (by fun_prop) 1 (by simp [Complex.norm_exp])

/-- Domination of the spectral measures gives a single contraction valid
at all real times. The argument works in different Hilbert spaces. -/
theorem exists_orbit_contraction [CompleteSpace K] [CompleteSpace H]
    {u : ℝ → K} {v : ℝ → H} (h : ν ≤ μ)
    (hu : ∀ s t, ⟪u s, u t⟫_ℂ = charFun μ (s - t))
    (hv : ∀ s t, ⟪v s, v t⟫_ℂ = charFun ν (s - t)) :
    ∃ C : K →L[ℂ] H, ‖C‖ ≤ 1 ∧ ∀ t, C (u t) = v t := by
  let r := energyWave (μ - ν)
  have he (s t : ℝ) : ⟪u s, u t⟫_ℂ = ⟪r s, r t⟫_ℂ + ⟪v s, v t⟫_ℂ := by
    rw [hu, hv, inner_energyWave, ← energyLaw_add, Measure.sub_add_cancel_of_le h]
  let V := Finsupp.linearCombination ℂ u
  let W := Finsupp.linearCombination ℂ v
  let R := Finsupp.linearCombination ℂ r
  have hb (a : ℝ →₀ ℂ) : ‖W a‖ ≤ ‖V a‖ := by
    have hh : ⟪V a, V a⟫_ℂ = ⟪R a, R a⟫_ℂ + ⟪W a, W a⟫_ℂ := by
      simp only [V, R, W, Finsupp.linearCombination_apply, Finsupp.sum,
        sum_inner, inner_sum, inner_smul_left, inner_smul_right, he, mul_add,
        Finset.sum_add_distrib]
    have heq : ‖V a‖ ^ 2 = ‖R a‖ ^ 2 + ‖W a‖ ^ 2 := by
      simp only [norm_sq_eq_re_inner (𝕜 := ℂ), hh, map_add]
    nlinarith [sq_nonneg ‖R a‖, norm_nonneg (V a)]
  obtain ⟨C, hC, hc⟩ := extend_trajectory V W hb
  exact ⟨C, hC, fun t ↦ by simpa [V, W] using hc (Finsupp.single t 1)⟩

private def gramValue {I : Type*} (a : I →₀ ℂ) : (I → I → ℂ) →ₗ[ℂ] ℂ :=
  ∑ i ∈ a.support, ∑ j ∈ a.support,
    (star (a i) * a j) • ((LinearMap.proj j : (I → ℂ) →ₗ[ℂ] ℂ).comp
      (LinearMap.proj i : (I → I → ℂ) →ₗ[ℂ] (I → ℂ)))

private theorem gramValue_eq {I : Type*} (a : I →₀ ℂ) (u : I → K) :
    gramValue a (fun i j ↦ ⟪u i, u j⟫_ℂ) = ⟪Finsupp.linearCombination ℂ u a,
      Finsupp.linearCombination ℂ u a⟫_ℂ := by
  simp only [gramValue, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, smul_eq_mul, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- **Comparison by a mean Gram matrix.** Suppose each family `v q` has
the same inner products as `u`. Apply a contraction to each, then average
the resulting Gram matrices. Any realization `w` of this average is the
image of `u` under a single contraction. -/
theorem exists_contraction_of_mean_inner [CompleteSpace K] [CompleteSpace H]
    {I Q B : Type*} [Fintype Q] [Nonempty Q] [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    {u : I → K} {v : Q → I → K} {w : I → H} {P : K →L[ℂ] B}
    (hP : ‖P‖ ≤ 1) (hv : ∀ q i j, ⟪v q i, v q j⟫_ℂ = ⟪u i, u j⟫_ℂ)
    (hw : ∀ i j, (Fintype.card Q : ℂ) * ⟪w i, w j⟫_ℂ = ∑ q, ⟪P (v q i), P (v q j)⟫_ℂ) :
    ∃ C : K →L[ℂ] H, ‖C‖ ≤ 1 ∧ ∀ t, C (u t) = w t := by
  let V := Finsupp.linearCombination ℂ u
  let W := Finsupp.linearCombination ℂ w
  have he : (Fintype.card Q : ℂ) • (fun i j ↦ ⟪w i, w j⟫_ℂ) =
      ∑ q, fun i j ↦ ⟪P (v q i), P (v q j)⟫_ℂ := by
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, hw]
  have hb (a : I →₀ ℂ) : ‖W a‖ ≤ ‖V a‖ := by
    let Y (q) := Finsupp.linearCombination ℂ (v q) a
    have hu (q) : ‖Y q‖ = ‖V a‖ := by
      have hh : ⟪Y q, Y q⟫_ℂ = ⟪V a, V a⟫_ℂ := by
        unfold Y V
        rw [← gramValue_eq, ← gramValue_eq]
        exact congrArg (gramValue a) (funext fun i ↦ funext (hv q i))
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hh]
    have h₁ (q) : gramValue a (fun i j ↦ ⟪P (v q i), P (v q j)⟫_ℂ) =
        ⟪P (Y q), P (Y q)⟫_ℂ := by
      rw [gramValue_eq a (fun i ↦ P (v q i))]
      simp only [Y, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
    have h₂ := congrArg (gramValue a) he
    rw [map_smul, gramValue_eq, map_sum, smul_eq_mul] at h₂
    simp only [h₁, inner_self_eq_norm_sq_to_K] at h₂
    have h₃ : (Fintype.card Q : ℝ) * ‖W a‖ ^ 2 = ∑ q, ‖P (Y q)‖ ^ 2 := by
      apply Complex.ofReal_injective
      push_cast
      exact h₂
    have h₄ : (Fintype.card Q : ℝ) * ‖W a‖ ^ 2 ≤ Fintype.card Q * ‖V a‖ ^ 2 := by
      rw [h₃, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _) ?_ _
      exact (P.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hP).trans_eq (hu q))
    exact le_of_sq_le_sq (le_of_mul_le_mul_left h₄ (by positivity)) (norm_nonneg _)
  obtain ⟨C, hC, h⟩ := extend_trajectory V W hb
  exact ⟨C, hC, fun t ↦ by simpa [V, W] using h (Finsupp.single t 1)⟩

end ManyBody.UnitaryFlow
