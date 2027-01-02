/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InvariantSector
import LGTLean.Reduction.BandTransfer

/-!
# The energies of a band in an almost orthogonal frame

Let a band have an orthonormal basis `Φ_e`, in which the Hamiltonian minus a number `λ` is a matrix
`T` with exponential decay. Let vectors `x_l` have the components
`⟨Φ_e, x_l⟩ = z δ_{e l} + O(η e^{-dist / 4})`.

* `LGT.norm_sandwich_sub_le`: the matrix `Aᴴ T A` of the components `A` is `|z|² T` up to an error
  of the order of `η T`, with an exponential decay.
* `LGT.exists_energy_part`: this matrix has the elements `⟨P x_l, (H - λ) P x_{l'}⟩`, where `P` is
  the projection on the band.
* `LGT.exists_energy_movedBand`: they do not change if the band is moved to another system that
  contains the box of the interaction.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.PatternGap
open scoped InnerProductSpace Matrix lp

noncomputable section

namespace LGT

section Matrices

variable {ι : Type*} [Fintype ι] {ds : ι → ι → ℝ}
  (htri : ∀ x y z, ds x z ≤ ds x y + ds y z) {S : ℝ}
  (hS : ∀ x, ∑ e, Real.exp (-(ds x e / 8)) ≤ S)
include htri hS

/-- **The product of two matrices with exponential decay.** -/
theorem norm_mul_apply_le_exp {P Q : Matrix ι ι ℂ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hP : ∀ x y, ‖P x y‖ ≤ p * Real.exp (-(ds x y / 4)))
    (hQ : ∀ x y, ‖Q x y‖ ≤ q * Real.exp (-(ds x y / 8))) (x y : ι) :
    ‖(P * Q) x y‖ ≤ p * q * S * Real.exp (-(ds x y / 8)) := by
  rw [Matrix.mul_apply]
  calc _ ≤ ∑ e, p * q * Real.exp (-(ds x y / 8)) * Real.exp (-(ds x e / 8)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
        rw [norm_mul]
        refine (mul_le_mul (hP x e) (hQ e y) (norm_nonneg _) (by positivity)).trans ?_
        have h1 : Real.exp (-(ds x e / 4)) * Real.exp (-(ds e y / 8)) ≤
            Real.exp (-(ds x y / 8)) * Real.exp (-(ds x e / 8)) := by
          rw [← Real.exp_add, ← Real.exp_add]
          exact Real.exp_le_exp.2 (by linarith [htri x e y])
        calc _ = p * q * (Real.exp (-(ds x e / 4)) * Real.exp (-(ds e y / 8))) := by ring
          _ ≤ p * q * (Real.exp (-(ds x y / 8)) * Real.exp (-(ds x e / 8))) := by gcongr
          _ = _ := by ring
    _ ≤ p * q * Real.exp (-(ds x y / 8)) * S := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hS x) (by positivity)
    _ = _ := by ring

/-- **The energies in an almost orthogonal frame.** -/
theorem norm_sandwich_sub_le [DecidableEq ι] (h0 : ∀ x y, 0 ≤ ds x y)
    (hsymm : ∀ x y, ds x y = ds y x) {A T : Matrix ι ι ℂ}
    {z : ℂ} {η δ : ℝ} (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (hA : ∀ e l, ‖A e l - if e = l then z else 0‖ ≤ η * Real.exp (-(ds e l / 4)))
    (hT : ∀ e e', ‖T e e'‖ ≤ δ * Real.exp (-(ds e e' / 4))) (l l' : ι) :
    ‖(Aᴴ * T * A) l l' - ((‖z‖ ^ 2 : ℝ) : ℂ) * T l l'‖ ≤
      (2 * ‖z‖ + η * S) * (η * S) * δ * Real.exp (-(ds l l' / 8)) := by
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le).trans (hS l)
  set R : Matrix ι ι ℂ := A - z • 1 with hR
  have hRb : ∀ e l, ‖R e l‖ ≤ η * Real.exp (-(ds e l / 4)) := fun e l ↦ by
    have h1 := hA e l
    rwa [hR, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
  have hRb' : ∀ e l, ‖Rᴴ e l‖ ≤ η * Real.exp (-(ds e l / 4)) := fun e l ↦ by
    rw [Matrix.conjTranspose_apply, norm_star, hsymm]
    exact hRb l e
  have weak : ∀ {P : Matrix ι ι ℂ} {p : ℝ}, 0 ≤ p →
      (∀ x y, ‖P x y‖ ≤ p * Real.exp (-(ds x y / 4))) → ∀ x y,
        ‖P x y‖ ≤ p * Real.exp (-(ds x y / 8)) := fun hp h x y ↦
    (h x y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith [h0 x y])) hp)
  have h1 := norm_mul_apply_le_exp htri hS hδ hη hT (weak hη hRb)
  have h2 := norm_mul_apply_le_exp htri hS hη hδ hRb' (weak hδ hT)
  have h3 := norm_mul_apply_le_exp htri hS hη (by positivity) hRb' h1
  have h4 : Aᴴ * T * A = (star z * z) • T + star z • (T * R) + z • (Rᴴ * T) + Rᴴ * (T * R) := by
    have h5 : A = R + z • 1 := (sub_add_cancel _ _).symm
    rw [h5, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.mul_assoc, smul_add, smul_smul, mul_comm z]
    abel
  have h5 : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [h4, h5]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [add_assoc, add_assoc, add_sub_cancel_left]
  calc _ ≤ ‖z‖ * (δ * η * S * Real.exp (-(ds l l' / 8))) +
        (‖z‖ * (η * δ * S * Real.exp (-(ds l l' / 8))) +
          η * (δ * η * S) * S * Real.exp (-(ds l l' / 8))) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · rw [norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_left (h1 l l') (norm_nonneg _)
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (h2 l l') (norm_nonneg _)
        · exact h3 l l'
    _ = _ := by ring

end Matrices

/-- **The Hamiltonian on the parts of two vectors in a band**, in terms of their components in an
orthonormal basis of the band. -/
theorem exists_energy_part {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [Fintype ι] {V : UnitaryFlow E} {B : Submodule ℂ E}
    [B.HasOrthogonalProjection] {Φ : ι → E} (ho : Orthonormal ℂ Φ)
    (hB : B = Submodule.span ℂ (Set.range Φ)) {T : Matrix ι ι ℂ} {lam : ℝ}
    (hT : ∀ j, (Φ j, ∑ i, T i j • Φ i + (lam : ℂ) • Φ j) ∈ V.generator.graph) (x x' : E) :
    ∃ y ∈ B, (B.starProjection x', y) ∈ V.generator.graph ∧
      ⟪B.starProjection x, y - (lam : ℂ) • B.starProjection x'⟫_ℂ =
        ∑ e, ∑ e', star ⟪Φ e, x⟫_ℂ * T e e' * ⟪Φ e', x'⟫_ℂ := by
  classical
  have hP : ∀ x, B.starProjection x = ∑ e, ⟪Φ e, x⟫_ℂ • Φ e := fun x ↦ by
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_)
    · rw [hB]
      exact Submodule.sum_mem _ fun e _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)
    · rw [hB] at hw
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hw
      rw [inner_sum]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [inner_smul_right, inner_sub_left, sum_inner]
      have h1 : ∑ i, ⟪⟪Φ i, x⟫_ℂ • Φ i, Φ e⟫_ℂ = ⟪x, Φ e⟫_ℂ := by
        rw [Finset.sum_eq_single e (fun i _ hi ↦ by
          rw [inner_smul_left, ho.2 hi, mul_zero]) fun h ↦ (h (Finset.mem_univ e)).elim,
          inner_smul_left, inner_self_eq_norm_sq_to_K, ho.1, inner_conj_symm]
        simp
      rw [h1, sub_self, mul_zero]
  refine ⟨∑ e', ⟪Φ e', x'⟫_ℂ • (∑ i, T i e' • Φ i + (lam : ℂ) • Φ e'), ?_, ?_, ?_⟩
  · rw [hB]
    exact Submodule.sum_mem _ fun e _ ↦ Submodule.smul_mem _ _ (Submodule.add_mem _
      (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, rfl⟩)))
  · rw [hP]
    have h1 := V.generator.graph.sum_mem (t := Finset.univ) (f := fun e' ↦
      ⟪Φ e', x'⟫_ℂ • (Φ e', ∑ i, T i e' • Φ i + (lam : ℂ) • Φ e')) fun e' _ ↦
        V.generator.graph.smul_mem _ (hT e')
    convert h1 using 1
    exact Prod.ext (by rw [Prod.fst_sum]; rfl) (by rw [Prod.snd_sum]; rfl)
  · have h1 : ∑ e', ⟪Φ e', x'⟫_ℂ • (∑ i, T i e' • Φ i + (lam : ℂ) • Φ e') -
        (lam : ℂ) • B.starProjection x' = ∑ i, (∑ e', T i e' * ⟪Φ e', x'⟫_ℂ) • Φ i := by
      rw [hP, Finset.smul_sum, ← Finset.sum_sub_distrib]
      simp only [smul_add, smul_comm (lam : ℂ), add_sub_cancel_right, Finset.smul_sum, smul_smul,
        Finset.sum_smul]
      rw [Finset.sum_comm]
      simp only [mul_comm]
    rw [h1, hP, sum_inner]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [inner_smul_left, ho.inner_right_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e' _ ↦ by rw [Complex.star_def, mul_assoc]

/-- **The energies of a band moved to another system that contains the box.** -/
theorem exists_energy_movedBand {X₁ X₂ Z : Type*} {d₁ : X₁ → ℝ} {d₂ : X₂ → ℝ} {dZ : Z → ℝ}
    {a₁ a₂ : ℝ} {V₁ : ℓ²(X₁, ℂ) →L[ℂ] ℓ²(X₁, ℂ)} {V₂ : ℓ²(X₂, ℂ) →L[ℂ] ℓ²(X₂, ℂ)}
    {W : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {j₁ : Z ↪ X₁} {j₂ : Z ↪ X₂} (hV₁ : IsSelfAdjoint V₁)
    (hV₂ : IsSelfAdjoint V₂) (h₁ : ∀ φ, V₁ (embedL2 j₁ φ) = embedL2 j₁ (W φ))
    (h₂ : ∀ φ, V₂ (embedL2 j₂ φ) = embedL2 j₂ (W φ)) (hd₁ : ∀ z, d₁ (j₁ z) = dZ z + a₁)
    (hd₂ : ∀ z, d₂ (j₂ z) = dZ z + a₂) {e₁ e₂ : ℝ} (he : e₁ - a₁ = e₂ - a₂)
    {G : Submodule ℂ ℓ²(X₁, ℂ)} [FiniteDimensional ℂ G]
    (hGj : ∀ ψ ∈ G, cut (Set.range j₁) ψ ∈ G) {lam : ℝ} (χ χ' : ℓ²(Z, ℂ)) {y : ℓ²(X₁, ℂ)}
    (hy : y ∈ G) (hxy : (G.starProjection (embedL2 j₁ χ'), y) ∈
      ((propagatorFlow d₁ hV₁).rotate e₁).generator.graph) :
    ∃ y' ∈ G.map (boxTransfer j₁ j₂ : ℓ²(X₁, ℂ) →ₗ[ℂ] ℓ²(X₂, ℂ)),
      ((G.map (boxTransfer j₁ j₂ : ℓ²(X₁, ℂ) →ₗ[ℂ] ℓ²(X₂, ℂ))).starProjection (embedL2 j₂ χ'), y') ∈
        ((propagatorFlow d₂ hV₂).rotate e₂).generator.graph ∧
      ⟪(G.map (boxTransfer j₁ j₂ : ℓ²(X₁, ℂ) →ₗ[ℂ] ℓ²(X₂, ℂ))).starProjection (embedL2 j₂ χ),
        y' - (lam : ℂ) • (G.map (boxTransfer j₁ j₂ : ℓ²(X₁, ℂ) →ₗ[ℂ]
          ℓ²(X₂, ℂ))).starProjection (embedL2 j₂ χ')⟫_ℂ =
        ⟪G.starProjection (embedL2 j₁ χ), y - (lam : ℂ) • G.starProjection (embedL2 j₁ χ')⟫_ℂ := by
  obtain ⟨k1, χ₁, hχ₁⟩ := starProjection_map_boxTransfer (j₂ := j₂) hGj χ
  obtain ⟨k2, -⟩ := starProjection_map_boxTransfer (j₂ := j₂) hGj χ'
  refine ⟨boxTransfer j₁ j₂ y, ⟨y, hy, rfl⟩, ?_, ?_⟩
  · rw [k2]
    exact mem_generator_boxTransfer hV₁ hV₂ h₁ h₂ hd₁ hd₂ he hxy
  · rw [k1, k2, ← map_smul, ← map_sub, ← hχ₁, boxTransfer_embedL2, ← inner_boxTransfer_right,
      boxTransfer_embedL2]

end LGT

end
