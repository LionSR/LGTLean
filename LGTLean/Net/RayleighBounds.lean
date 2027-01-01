/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MatrixRayleigh
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.Topology.Instances.Matrix

/-!
# Rayleigh bounds with a remainder for the nonconstant component

For a Hermitian matrix, a lower form bound and a trial vector give two bounds on the
least eigenvalue. We take the constant vector as trial vector. The remainder on the
lower side measures the variance of the components, so that one can also distinguish
the first eigenvalue from the others. Both estimates pass to a limit of matrices.
-/

open Filter Matrix Topology

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q] {A : Matrix Q Q ℂ} {l u δ : ℝ}

/-- The real part of the quadratic form is bounded below on every vector and above on the
constant vector. The variance term in the lower bound is left unnormalised. -/
structure HasRayleighBounds (A : Matrix Q Q ℂ) (l u δ : ℝ) : Prop where
  lower (v : Q → ℂ) : l * (∑ i, ‖v i‖ ^ 2) + δ * ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
    (∑ i, starRingEnd ℂ (v i) * (A *ᵥ v) i).re
  upper : (∑ i, (A *ᵥ fun _ ↦ 1) i).re ≤ u * Fintype.card Q

variable [DecidableEq Q]

private theorem sub_smul_one_mulVec (A : Matrix Q Q ℂ) (e : ℂ)
    (v : Q → ℂ) : (A - e • 1) *ᵥ v = A *ᵥ v - e • v := by
  rw [sub_mulVec, smul_mulVec, one_mulVec]

private theorem re_form_sub (A : Matrix Q Q ℂ) (e : ℝ)
    (v : Q → ℂ) :
    (∑ q, starRingEnd ℂ (v q) * ((A - (e : ℂ) • 1) *ᵥ v) q).re =
      (∑ q, starRingEnd ℂ (v q) * (A *ᵥ v) q).re - e * ∑ q, ‖v q‖ ^ 2 := by
  have h1 : ∑ q, starRingEnd ℂ (v q) * ((A - (e : ℂ) • 1) *ᵥ v) q =
      ∑ q, starRingEnd ℂ (v q) * (A *ᵥ v) q - ((e * ∑ q, ‖v q‖ ^ 2 : ℝ) : ℂ) := by
    rw [sub_smul_one_mulVec, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  rw [h1, Complex.sub_re, Complex.ofReal_re]

theorem HasRayleighBounds.sub_smul (h : HasRayleighBounds A l u δ) (e : ℝ) :
    HasRayleighBounds (A - (e : ℂ) • 1) (l - e) (u - e) δ where
  lower v := by
    rw [re_form_sub]
    linarith only [h.lower v]
  upper := by
    have hu := re_form_sub A e (fun _ ↦ 1)
    simp only [map_one, one_mul, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ] at hu
    rw [hu]
    linarith only [h.upper]

theorem HasRayleighBounds.le_re (h : HasRayleighBounds A l u δ) (hδ : 0 ≤ δ)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : l ≤ z.re := by
  rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨v, hv', hv⟩ := hz.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply] at hv'
  have hl : ∀ v : Q → ℂ, l * ∑ q, ‖v q‖ ^ 2 ≤
      (∑ q, starRingEnd ℂ (v q) * (A *ᵥ v) q).re := fun v ↦
    (le_add_of_nonneg_right (by positivity)).trans (h.lower v)
  simpa using sub_le_re_of_mulVec_eq (N := A) (S := A) le_rfl (by simp) hl hv hv'

theorem HasRayleighBounds.exists_le [Nonempty Q] (h : HasRayleighBounds A l u δ)
    (hA : A.IsHermitian) : ∃ z : ℝ, (z : ℂ) ∈ spectrum ℂ A ∧ z ≤ u := by
  have hone : (fun _ : Q ↦ (1 : ℂ)) ≠ 0 :=
    fun h ↦ one_ne_zero (congrFun h (Classical.arbitrary Q))
  obtain ⟨i, hi⟩ := exists_eigenvalue_le (c := u) hA hone (by simpa using h.upper)
  refine ⟨hA.eigenvalues i, ?_, hi⟩
  rw [hA.spectrum_eq_image_range]
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

omit [DecidableEq Q] in
theorem HasRayleighBounds.limit {I : Type*} {f : Filter I} [f.NeBot]
    {B : I → Matrix Q Q ℂ} {x y : I → ℝ} (h : ∀ i, HasRayleighBounds (B i) (x i) (y i) δ)
    (hB : Tendsto B f (𝓝 A)) (hx : Tendsto x f (𝓝 l)) (hy : Tendsto y f (𝓝 u)) :
    HasRayleighBounds A l u δ where
  lower v := by
    have hc : Continuous fun N : Matrix Q Q ℂ ↦
        (∑ i, starRingEnd ℂ (v i) * (N *ᵥ v) i).re := by fun_prop
    exact le_of_tendsto_of_tendsto' ((hx.mul_const _).add_const _) ((hc.tendsto _).comp hB)
      fun i ↦ (h i).lower v
  upper := by
    have hc : Continuous fun N : Matrix Q Q ℂ ↦ (∑ i, (N *ᵥ fun _ ↦ 1) i).re := by fun_prop
    exact le_of_tendsto_of_tendsto' ((hc.tendsto _).comp hB) (hy.mul_const _)
      fun i ↦ (h i).upper

end LGT
