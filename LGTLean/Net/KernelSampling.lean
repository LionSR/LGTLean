/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic

/-!
# Integrals of positive definite kernels

Let `K(x, y)` be a bounded measurable kernel on a probability space with
`Σ_{i j} c_i c̄_j K(x_i, x_j) ≥ 0` for all finite families of numbers and points. Then
`∬ F(x) F(y)‾ K(x, y) dμ(x) dμ(y) ≥ 0` for every bounded measurable `F`
(`LGT.integral_kernel_nonneg`). No topology on the space is needed.

*Proof.* The mean of `Σ_{i j} F(x_i) F(x_j)‾ K(x_i, x_j)` over `m` independent points is
`m ∫ |F(x)|² K(x, x) + m (m - 1) ∬ F(x) F(y)‾ K(x, y)`. Divide by `m²` and let `m → ∞`.

This file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory Filter Topology
open scoped ComplexOrder

namespace LGT

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **The integral of a positive definite kernel** against a bounded function is nonnegative. -/
theorem integral_kernel_nonneg {K : X → X → ℂ} (hK : Measurable fun p : X × X ↦ K p.1 p.2) {C : ℝ}
    (hC : ∀ x y, ‖K x y‖ ≤ C)
    (hpos : ∀ (m : ℕ) (c : Fin m → ℂ) (x : Fin m → X),
      0 ≤ ∑ i, ∑ j, c i * star (c j) * K (x i) (x j))
    {F : X → ℂ} (hF : Measurable F) {B : ℝ} (hB : ∀ x, ‖F x‖ ≤ B) :
    0 ≤ ∫ p : X × X, F p.1 * star (F p.2) * K p.1 p.2 ∂(μ.prod μ) := by
  set k : X × X → ℂ := fun p ↦ F p.1 * star (F p.2) * K p.1 p.2 with hk
  have hkm : Measurable k :=
    ((hF.comp measurable_fst).mul (continuous_star.measurable.comp (hF.comp measurable_snd))).mul hK
  have hkb : ∀ p, ‖k p‖ ≤ B * B * C := fun p ↦ by
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB p.1)
    rw [hk, norm_mul, norm_mul, norm_star]
    exact mul_le_mul (mul_le_mul (hB _) (hB _) (norm_nonneg _) hB0) (hC _ _) (norm_nonneg _)
      (mul_nonneg hB0 hB0)
  set I : ℂ := ∫ p, k p ∂(μ.prod μ) with hI
  set J : ℂ := ∫ x, k (x, x) ∂μ with hJ
  -- the mean over independent points
  have key : ∀ m : ℕ, 0 ≤ (m : ℂ) * J + ((m : ℂ) * m - m) * I := fun m ↦ by
    have h1 : 0 ≤ ∫ x : Fin m → X, ∑ i, ∑ j, k (x i, x j) ∂(Measure.pi fun _ ↦ μ) :=
      integral_nonneg fun x ↦ hpos m (fun i ↦ F (x i)) x
    have hint : ∀ i j : Fin m, Integrable (fun x : Fin m → X ↦ k (x i, x j))
        (Measure.pi fun _ ↦ μ) := fun i j ↦
      Integrable.of_bound (hkm.comp ((measurable_pi_apply i).prodMk
        (measurable_pi_apply j))).aestronglyMeasurable (B * B * C) (ae_of_all _ fun x ↦ hkb _)
    have h2 : ∀ i j : Fin m, ∫ x : Fin m → X, k (x i, x j) ∂(Measure.pi fun _ ↦ μ) =
        if i = j then J else I := fun i j ↦ by
      split_ifs with hij
      · subst hij
        exact integral_comp_eval (μ := fun _ : Fin m ↦ μ) (i := i) (f := fun x ↦ k (x, x))
          (hkm.comp (measurable_id.prodMk measurable_id)).aestronglyMeasurable
      · have h3 : ProbabilityTheory.iIndepFun (fun (i : Fin m) (x : Fin m → X) ↦ x i)
            (Measure.pi fun _ ↦ μ) :=
          ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
        have h4 := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
          (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1
            (h3.indepFun hij)
        rw [(measurePreserving_eval (fun _ : Fin m ↦ μ) i).map_eq,
          (measurePreserving_eval (fun _ : Fin m ↦ μ) j).map_eq] at h4
        rw [hI, ← h4, integral_map ((measurable_pi_apply i).prodMk
          (measurable_pi_apply j)).aemeasurable hkm.aestronglyMeasurable]
    have h3 : ∫ x : Fin m → X, ∑ i, ∑ j, k (x i, x j) ∂(Measure.pi fun _ ↦ μ) =
        (m : ℂ) * J + ((m : ℂ) * m - m) * I := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
      have h4 : ∀ i : Fin m, ∫ x : Fin m → X, ∑ j, k (x i, x j) ∂(Measure.pi fun _ ↦ μ) =
          J + ((m : ℂ) - 1) * I := fun i ↦ by
        rw [integral_finsetSum _ fun j _ ↦ hint i j, Finset.sum_congr rfl fun j _ ↦ h2 i j]
        have h5 : ∀ j : Fin m, (if i = j then J else I) = I + if i = j then J - I else 0 :=
          fun j ↦ by split_ifs <;> ring
        rw [Finset.sum_congr rfl fun j _ ↦ h5 j, Finset.sum_add_distrib, Finset.sum_ite_eq]
        simp
        ring
      rw [Finset.sum_congr rfl fun i _ ↦ h4 i]
      simp
      ring
    rwa [h3] at h1
  -- the limit of many points
  have hlim : Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * J +
      (1 - (((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I) atTop (𝓝 I) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).comp
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h2 := (h1.mul_const J).add ((h1.const_sub 1).mul_const I)
    simpa using h2
  refine ge_of_tendsto' hlim fun m ↦ ?_
  have h1 := key (m + 1)
  have h2 : ((((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * J + (1 - (((m : ℝ) + 1)⁻¹ : ℝ) : ℂ) * I =
      (((((m : ℝ) + 1)⁻¹) ^ 2 : ℝ) : ℂ) * (((m + 1 : ℕ) : ℂ) * J +
        (((m + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) - ((m + 1 : ℕ) : ℂ)) * I) := by
    have h3 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    push_cast
    field_simp
  rw [h2]
  exact mul_nonneg (Complex.zero_le_real.2 (by positivity)) h1

end LGT
