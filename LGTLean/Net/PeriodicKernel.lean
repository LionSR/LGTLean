/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PeriodicAverage
import LGTLean.Net.SchriefferWolff.EffectiveGenerator

/-!
# The kernel of a generator with a periodic evolution

Let `N` be a self-adjoint element of a C⋆-algebra with `exp (2 π i N) = 1`, so with integer
spectrum. The projection onto its kernel and the inverse of `N` on the complement of the kernel are
integrals over a period,
```
P₀ = (2π)⁻¹ ∫₀^{2π} e^{itN} dt,    R = (2π)⁻¹ i ∫₀^{2π} (t - π) e^{itN} dt,
```
with `N P₀ = 0`, `N R = R N = 1 - P₀`, `P₀ R = R P₀ = 0`
(`LGT.PeriodicAverage.isReducedResolvent_kernel`). No representation on a Hilbert space is used:
`P₀ X = X` if and only if `N X = 0`.

The relations are those of `ManyBody.IsReducedResolvent P₀ N 0 R`. They determine the projection and
the reduced resolvent from the element and the eigenvalue (`ManyBody.IsReducedResolvent.eq`), and
imply that the projection onto a real eigenvalue of a self-adjoint element is self-adjoint.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `LGT.PeriodicAverage.kernelProj`, `LGT.PeriodicAverage.kernelInv` — the two integrals.

## Main results

* `ManyBody.IsReducedResolvent.eq`, `ManyBody.IsReducedResolvent.proj_mul_eq_iff`,
  `ManyBody.IsReducedResolvent.commute_proj`, `ManyBody.IsReducedResolvent.res_mul_eq`.
* `LGT.PeriodicAverage.isReducedResolvent_kernel`.
* `ManyBody.mul_eq_zero_of_sum_mul_self` — the kernel of a sum of squares.
* `LGT.PeriodicAverage.average_primitive` — `𝒟 𝒮 = 0`.
-/

namespace ManyBody

namespace IsReducedResolvent

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {P N R : A} {z : ℂ}

/-- The reduced resolvent at the eigenvalue zero, from the inverse on the complement of the
kernel. -/
theorem of_zero (h1 : N * P = 0) (h2 : P * N = 0) (h3 : N * R = 1 - P) (h4 : R * N = 1 - P)
    (h5 : P * R = 0) (h6 : R * P = 0) : IsReducedResolvent P N 0 R := by
  refine ⟨?_, by rwa [zero_smul], by rwa [zero_smul], h6, h5, by rwa [zero_smul, add_zero],
    by rwa [zero_smul, add_zero]⟩
  have h7 : (1 - P) * P = 0 := by rw [← h4, mul_assoc, h1, mul_zero]
  rw [sub_mul, one_mul, sub_eq_zero] at h7
  exact h7.symm

variable (h : IsReducedResolvent P N z R)
include h

/-- `P X = X` if and only if `N X = z X`. -/
theorem proj_mul_eq_iff {X : A} : P * X = X ↔ N * X = z • X := by
  refine ⟨fun h1 ↦ by rw [← h1, ← mul_assoc, h.mul_proj, smul_mul_assoc], fun h1 ↦ ?_⟩
  have h2 : R * N * X = (1 - P + z • R) * X := by rw [h.res_mul]
  rw [mul_assoc, h1, mul_smul_comm, add_mul, smul_mul_assoc, right_eq_add, sub_mul, one_mul,
    sub_eq_zero] at h2
  exact h2.symm

/-- `P` commutes with everything that commutes with `N`. -/
theorem commute_proj {X : A} (hX : Commute N X) : Commute P X := by
  have h1 : P * (X * P) = X * P := h.proj_mul_eq_iff.mpr <| by
    rw [← mul_assoc, hX.eq, mul_assoc, h.mul_proj, mul_smul_comm]
  have h2 : P * X * (N * R) = P * X * (1 - P + z • R) := by rw [h.mul_res]
  rw [← mul_assoc, mul_assoc P X N, ← hX.eq, ← mul_assoc P N, h.proj_mul, smul_mul_assoc,
    smul_mul_assoc, mul_add, mul_smul_comm, right_eq_add, mul_sub, mul_one, mul_assoc, h1,
    sub_eq_zero] at h2
  exact h2

/-- **The projection and the reduced resolvent are determined by the element and the
eigenvalue.** -/
theorem eq {P' R' : A} (h' : IsReducedResolvent P' N z R') : P = P' ∧ R = R' := by
  have h1 : P' * P = P := h'.proj_mul_eq_iff.mpr h.mul_proj
  have h2 : P' * P = P' := by
    have h3 : P' * (N * R) = P' * (1 - P + z • R) := by rw [h.mul_res]
    rw [← mul_assoc, h'.proj_mul, smul_mul_assoc, mul_add, mul_smul_comm, right_eq_add, mul_sub,
      mul_one, sub_eq_zero] at h3
    exact h3.symm
  have hP : P = P' := h1.symm.trans h2
  refine ⟨hP, ?_⟩
  have h4 : R * (N * R') = R * (1 - P' + z • R') := by rw [h'.mul_res]
  rw [← mul_assoc, h.res_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_left_inj,
    sub_mul, mul_sub, one_mul, mul_one, hP, h'.proj_mul_res, ← hP, h.res_mul_proj, sub_zero,
    sub_zero] at h4
  exact h4.symm

/-- The reduced resolvent on an eigenvector: `R X = (w - z)⁻¹ X` if `N X = w X`, `w ≠ z`. -/
theorem res_mul_eq {w : ℂ} (hw : w ≠ z) {X : A} (hX : N * X = w • X) :
    R * X = (w - z)⁻¹ • X := by
  have hw' : w - z ≠ 0 := sub_ne_zero.mpr hw
  have h1 : P * X = 0 := by
    have h2 : P * (N * X) = z • (P * X) := by rw [← mul_assoc, h.proj_mul, smul_mul_assoc]
    rw [hX, mul_smul_comm, ← sub_eq_zero, ← sub_smul] at h2
    exact (smul_eq_zero_iff_right hw').mp h2
  have h2 : (w - z) • (R * X) = X := by
    have h3 : R * N * X = (1 - P + z • R) * X := by rw [h.res_mul]
    rw [mul_assoc, hX, mul_smul_comm, add_mul, sub_mul, one_mul, h1, sub_zero, smul_mul_assoc]
      at h3
    rw [sub_smul, h3, add_sub_cancel_right]
  rw [← h2, smul_smul, inv_mul_cancel₀ hw', one_smul, h2]

/-- The projection onto a real eigenvalue of a self-adjoint element is self-adjoint. -/
theorem isSelfAdjoint_proj [StarRing A] [StarModule ℂ A] (hN : IsSelfAdjoint N)
    (hz : IsSelfAdjoint z) : IsSelfAdjoint P := by
  have h1 : IsReducedResolvent (star P) N z (star R) := by
    have hs := hN.star_eq
    have hz' := hz.star_eq
    refine ⟨h.isIdempotentElem.star, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := congrArg star h.proj_mul
      rwa [star_mul, star_smul, hs, hz'] at this
    · have := congrArg star h.mul_proj
      rwa [star_mul, star_smul, hs, hz'] at this
    · rw [← star_mul, h.proj_mul_res, star_zero]
    · rw [← star_mul, h.res_mul_proj, star_zero]
    · have := congrArg star h.res_mul
      rwa [star_mul, star_add, star_sub, star_one, star_smul, hs, hz'] at this
    · have := congrArg star h.mul_res
      rwa [star_mul, star_add, star_sub, star_one, star_smul, hs, hz'] at this
  exact (h.eq h1).1.symm

end IsReducedResolvent

open Finset in
/-- In a C⋆-algebra a sum of squares of self-adjoint elements annihilates `X` from the left only if
every one of them does. -/
theorem mul_eq_zero_of_sum_mul_self {ι A : Type*} [Fintype ι] [CStarAlgebra A] {G : ι → A}
    (hG : ∀ i, IsSelfAdjoint (G i)) {X : A} (h : (∑ i, G i * G i) * X = 0) (i : ι) :
    G i * X = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  have _ := CStarAlgebra.spectralOrderedRing A
  have h1 : ∑ i, star (G i * X) * (G i * X) = 0 := by
    calc _ = star X * ((∑ i, G i * G i) * X) := by
          rw [sum_mul, mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [star_mul, (hG i).star_eq]
          simp only [mul_assoc]
      _ = 0 := by rw [h, mul_zero]
  exact star_mul_self_eq_zero.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ ↦ star_mul_self_nonneg _).mp h1 i (mem_univ i))

end ManyBody

namespace LGT

namespace PeriodicAverage

open NormedSpace MeasureTheory ManyBody

open scoped Real

variable {A : Type*} [CStarAlgebra A] {N : A}

private theorem continuous_exp_smul (N : A) :
    Continuous fun t : ℝ ↦ exp (t • (Complex.I • N)) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  exact exp_continuous.comp (continuous_id.smul continuous_const)

/-- **The projection onto the kernel of `N`**, `(2π)⁻¹ ∫₀^{2π} e^{itN} dt`. -/
noncomputable def kernelProj (N : A) : A :=
  (2 * π)⁻¹ • ∫ t in (0 : ℝ)..2 * π, exp (t • (Complex.I • N))

/-- **The inverse of `N` on the complement of the kernel**,
`(2π)⁻¹ i ∫₀^{2π} (t - π) e^{itN} dt`. -/
noncomputable def kernelInv (N : A) : A :=
  (2 * π)⁻¹ • Complex.I • ∫ t in (0 : ℝ)..2 * π, (t - π) • exp (t • (Complex.I • N))

private theorem integral_const_mul' (X : A) {f : ℝ → A} (hf : Continuous f) :
    ∫ t in (0 : ℝ)..2 * π, X * f t = X * ∫ t in (0 : ℝ)..2 * π, f t :=
  (ContinuousLinearMap.mul ℝ A X).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)

private theorem integral_mul_const' (X : A) {f : ℝ → A} (hf : Continuous f) :
    ∫ t in (0 : ℝ)..2 * π, f t * X = (∫ t in (0 : ℝ)..2 * π, f t) * X :=
  ((ContinuousLinearMap.mul ℝ A).flip X).intervalIntegral_comp_comm (hf.intervalIntegrable _ _)

private theorem exp_mul_of_mul_eq_zero {X : A} (h : N * X = 0) (t : ℝ) :
    exp (t • (Complex.I • N)) * X = X := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ exp (s • (Complex.I • N)) * X) 0 s := fun s ↦ by
    refine ((hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • N) s).mul_const X).congr_deriv ?_
    rw [mul_assoc, smul_mul_assoc, h, smul_zero, mul_zero]
  have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  simpa using h1

private theorem integral_sub_pi_eq_zero : ∫ t in (0 : ℝ)..2 * π, (t - π) = 0 := by
  rw [intervalIntegral.integral_sub (by simp) (by simp)]
  simp only [intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

private theorem two_pi_inv_mul : (2 * π)⁻¹ * (2 * π) = 1 := inv_mul_cancel₀ (by positivity)

/-- **The projection and the reduced resolvent of a generator with a periodic evolution.** -/
theorem isReducedResolvent_kernel (hper : exp ((2 * π) • (Complex.I • N)) = 1) :
    IsReducedResolvent (kernelProj N) N 0 (kernelInv N) := by
  set K := Complex.I • N with hK
  have hc := continuous_exp_smul N
  have hc' : Continuous fun t : ℝ ↦ (t - π) • exp (t • (Complex.I • N)) :=
    (continuous_id.sub continuous_const).smul hc
  set I₀ := ∫ t in (0 : ℝ)..2 * π, exp (t • K) with hI₀
  set I₁ := ∫ t in (0 : ℝ)..2 * π, (t - π) • exp (t • K) with hI₁
  have h0 : exp ((0 : ℝ) • K) = 1 := by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    rw [zero_smul, exp_zero]
  have hKI : K * I₀ = 0 := by
    rw [hI₀, ← integral_const_mul' K hc,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_exp_smul_const' (𝕂 := ℝ) K t)
        ((continuous_const.mul hc).intervalIntegrable _ _), hper, h0, sub_self]
  have hcomm : ∀ t : ℝ, Commute K (exp (t • K)) := fun t ↦ by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact ((Commute.refl K).smul_right t).exp_right
  have hIK : I₀ * K = 0 := by
    rw [hI₀, ← integral_mul_const' K hc, ← hKI, hI₀, ← integral_const_mul' K hc]
    exact intervalIntegral.integral_congr fun t _ ↦ (hcomm t).eq.symm
  have hKI₁ : K * I₁ = (2 * π) • (1 : A) - I₀ := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ (t - π) • exp (t • K))
        (exp (t • K) + K * ((t - π) • exp (t • K))) t := fun t ↦ by
      refine (((hasDerivAt_id t).sub_const π).smul
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K t)).congr_deriv ?_
      rw [one_smul, mul_smul_comm, add_comm]
      rfl
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      ((hc.add (continuous_const.mul hc')).intervalIntegrable 0 (2 * π))
    have h2 : ∫ t in (0 : ℝ)..2 * π, (exp (t • K) + K * ((t - π) • exp (t • K))) =
        I₀ + K * I₁ := by
      rw [← integral_const_mul' K hc']
      exact intervalIntegral.integral_add (hc.intervalIntegrable _ _)
        ((continuous_const.mul hc').intervalIntegrable _ _)
    rw [h2, hper, h0, ← sub_smul, show 2 * π - π - (0 - π) = 2 * π by ring] at h1
    rw [← h1, add_sub_cancel_left]
  have hI₁K : I₁ * K = (2 * π) • (1 : A) - I₀ := by
    rw [← hKI₁, hI₁, ← integral_mul_const' K hc', ← integral_const_mul' K hc']
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change (t - π) • exp (t • K) * K = K * ((t - π) • exp (t • K))
    rw [smul_mul_assoc, mul_smul_comm (t - π) K, (hcomm t).eq]
  have hNI : N * I₀ = 0 := by
    rwa [hK, smul_mul_assoc, smul_eq_zero_iff_right Complex.I_ne_zero] at hKI
  have hIN : I₀ * N = 0 := by
    rwa [hK, mul_smul_comm, smul_eq_zero_iff_right Complex.I_ne_zero] at hIK
  have h1 : I₁ * I₀ = 0 := by
    rw [hI₁, ← integral_mul_const' I₀ hc']
    have h2 : ∀ t : ℝ, (t - π) • exp (t • K) * I₀ = (t - π) • I₀ := fun t ↦ by
      rw [smul_mul_assoc, exp_mul_of_mul_eq_zero hNI]
    rw [intervalIntegral.integral_congr fun t _ ↦ h2 t,
      intervalIntegral.integral_smul_const, integral_sub_pi_eq_zero, zero_smul]
  have h2 : I₀ * I₁ = I₁ * I₀ := by
    rw [hI₀, ← integral_mul_const' I₁ hc, ← integral_const_mul' I₁ hc]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    refine (Commute.eq ?_).symm
    change Commute I₁ (exp (t • K))
    have h3 : Commute I₁ K := hI₁K.trans hKI₁.symm
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact (h3.smul_right t).exp_right
  have h3 : (2 * π)⁻¹ • ((2 * π) • (1 : A) - I₀) = 1 - (2 * π)⁻¹ • I₀ := by
    rw [smul_sub, smul_smul, two_pi_inv_mul, one_smul]
  refine .of_zero ?_ ?_ ?_ ?_ ?_ ?_
  · rw [kernelProj, mul_smul_comm, hNI, smul_zero]
  · rw [kernelProj, smul_mul_assoc, hIN, smul_zero]
  · rw [kernelInv, kernelProj, ← h3, ← hKI₁, mul_smul_comm, mul_smul_comm, hK, smul_mul_assoc]
  · rw [kernelInv, kernelProj, ← h3, ← hI₁K, smul_mul_assoc, smul_mul_assoc, hK, mul_smul_comm]
  · rw [kernelInv, kernelProj, mul_smul_comm, mul_smul_comm, smul_mul_assoc, h2, h1, smul_zero,
      smul_zero, smul_zero]
  · rw [kernelInv, kernelProj, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h1, smul_zero,
      smul_zero, smul_zero]

/-- **`𝒟 𝒮 = 0`**: the solution of the commutator equation has no diagonal part. -/
theorem average_primitive (hN : IsSelfAdjoint N)
    (hper : exp ((2 * π) • (Complex.I • N)) = 1) (X : A) :
    average N (primitive N X) = 0 := by
  have h1 := average_of_commute (commute_average_self X hper).symm
  have hint : Continuous fun t : ℝ ↦ (t - π) • flow N t X :=
    (continuous_id.sub continuous_const).smul (continuous_flow N X)
  have hex : ∀ s : ℝ, Commute (exp (s • (Complex.I • N))) N := fun s ↦ by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    exact (((Commute.refl N).smul_right Complex.I).smul_right s).exp_right.symm
  have h2 : ∀ t : ℝ, average N (flow N t X) = average N X := fun t ↦ by
    rw [flow, average_mul_right _ (hex _), average_mul_left _ (hex _)]
    exact flow_of_commute N _ t (commute_average_self X hper).symm
  have h3 : ∀ (f : ℝ → A), Continuous f → average N (∫ t in (0 : ℝ)..2 * π, f t) =
      ∫ t in (0 : ℝ)..2 * π, average N (f t) := fun f hf ↦ by
    exact (((average N).mkContinuous 1 fun Y ↦ by
      simpa using norm_average_le Y hN).restrictScalars ℝ).intervalIntegral_comp_comm
        (hf.intervalIntegrable _ _) |>.symm
  rw [primitive_apply, ← Complex.coe_smul, map_smul, map_smul, h3 _ hint]
  have h4 : ∀ t : ℝ, average N ((t - π) • flow N t X) = (t - π) • average N X := fun t ↦ by
    rw [← Complex.coe_smul, map_smul, h2, Complex.coe_smul]
  simp only [h4]
  rw [intervalIntegral.integral_smul_const, integral_sub_pi_eq_zero, zero_smul, smul_zero,
    smul_zero]

/-- **`𝒮 [N, X] = X - 𝒟(X)`.** -/
theorem primitive_lie (hper : exp ((2 * π) • (Complex.I • N)) = 1) (X : A) :
    primitive N ⁅N, X⁆ = X - average N X := by
  rw [Ring.lie_def, map_sub, primitive_mul_left X (Commute.refl N),
    primitive_mul_right X (Commute.refl N), ← neg_sub (average N X), ← lie_primitive X hper,
    Ring.lie_def, neg_sub]

end PeriodicAverage

end LGT
