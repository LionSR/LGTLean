/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RayleighBounds

/-!
# Separation of the least eigenvalue by a variance estimate

Suppose the form of a Hermitian matrix of order `n` satisfies

`⟨v, A v⟩ ≥ l ‖v‖² + δ ∑ᵢⱼ |vᵢ - vⱼ|²`.

For two orthogonal unit eigenvectors the sum of the eigenvalues is at least `2(l + nδ)`.
Indeed the variance of a unit vector is twice `n` minus twice the square of its inner
product with the constant vector. By Bessel's inequality the two squares have sum at most
`n`. Thus an eigenvalue `e < l + nδ` is a simple root of the characteristic polynomial
and all the other eigenvalues are at least `2(l + nδ) - e`.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q] {A : Matrix Q Q ℂ} {l u δ : ℝ}

/-- The sum of the squared differences of all pairs of components. -/
theorem sum_sum_norm_sub_sq (v : Q → ℂ) :
    ∑ i, ∑ j, ‖v i - v j‖ ^ 2 =
      2 * (Fintype.card Q * ∑ i, ‖v i‖ ^ 2 - ‖∑ i, v i‖ ^ 2) := by
  have hc : ∑ i, ∑ j, (v i * starRingEnd ℂ (v j)).re = ‖∑ i, v i‖ ^ 2 := by
    simp_rw [← Complex.re_sum, ← mul_sum, ← map_sum, ← sum_mul]
    rw [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
    sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [hc]
  simp_rw [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
  ring

variable [DecidableEq Q]

private theorem HasRayleighBounds.eigenvalue_ge (h : HasRayleighBounds A l u δ)
    (hA : A.IsHermitian) (i : Q) :
    l + 2 * δ * (Fintype.card Q - ‖∑ q, (hA.eigenvectorBasis i).ofLp q‖ ^ 2) ≤
      hA.eigenvalues i := by
  let v := (hA.eigenvectorBasis i).ofLp
  have hv : ∑ q, ‖v q‖ ^ 2 = 1 := by
    have h1 := hA.eigenvectorBasis.orthonormal.1 i
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    exact h1
  have he : A *ᵥ v = (hA.eigenvalues i : ℂ) • v := by
    unfold v
    rw [hA.mulVec_eigenvectorBasis]
    rfl
  have h1 : ∑ q, starRingEnd ℂ (v q) * (A *ᵥ v) q = (hA.eigenvalues i : ℂ) := by
    rw [he]
    conv_rhs => rw [← mul_one (hA.eigenvalues i : ℂ), ← Complex.ofReal_one, ← hv,
      Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have h2 := h.lower v
  rw [h1, Complex.ofReal_re, sum_sum_norm_sub_sq, hv, mul_one, mul_one, ← mul_assoc,
    mul_comm δ] at h2
  exact h2

/-- Two orthogonal eigenvectors see at most the full squared norm of the constant vector. -/
theorem HasRayleighBounds.add_eigenvalues_ge (h : HasRayleighBounds A l u δ)
    (hA : A.IsHermitian) (hδ : 0 ≤ δ) {i j : Q} (hij : i ≠ j) :
    2 * (l + Fintype.card Q * δ) ≤ hA.eigenvalues i + hA.eigenvalues j := by
  let v : EuclideanSpace ℂ Q := WithLp.toLp 2 (fun _ ↦ 1)
  have he : ∀ i, ⟪v, hA.eigenvectorBasis i⟫_ℂ = ∑ q, (hA.eigenvectorBasis i).ofLp q := by
    intro i
    simp [v, PiLp.inner_apply, RCLike.inner_apply]
  have hs : ∑ k, ‖∑ q, (hA.eigenvectorBasis k).ofLp q‖ ^ 2 = Fintype.card Q := by
    simp_rw [← he]
    rw [hA.eigenvectorBasis.sum_sq_norm_inner_left, PiLp.norm_sq_eq_of_L2]
    simp [v]
  have h1 := sum_le_sum_of_subset_of_nonneg
    (f := fun k ↦ ‖∑ q, (hA.eigenvectorBasis k).ofLp q‖ ^ 2) (subset_univ {i, j})
    (fun _ _ _ ↦ sq_nonneg _)
  rw [sum_pair hij, hs] at h1
  linarith only [mul_le_mul_of_nonneg_left h1 hδ, h.eigenvalue_ge hA i, h.eigenvalue_ge hA j]

/-- **A simple isolated least eigenvalue.** The conclusion uses the characteristic polynomial
so that it also applies after a change of basis. -/
theorem HasRayleighBounds.simple (h : HasRayleighBounds A l u δ) (hA : A.IsHermitian)
    (hδ : 0 ≤ δ) {z : ℂ} (hz : z ∈ spectrum ℂ A) (he : z.re < l + Fintype.card Q * δ) :
    Polynomial.rootMultiplicity z A.charpoly = 1 ∧
      ∀ w ∈ spectrum ℂ A, w ≠ z → 2 * (l + Fintype.card Q * δ) - z.re ≤ w.re := by
  classical
  rw [hA.spectrum_eq_image_range] at hz
  obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hz
  change hA.eigenvalues i < _ at he
  constructor
  · have hi : i ∈ (univ : Finset Q).val := mem_univ i
    have hu : (univ : Finset Q).val = i ::ₘ (univ.erase i).val :=
      (Multiset.cons_erase hi).symm
    rw [← Polynomial.count_roots, hA.roots_charpoly_eq_eigenvalues, hu, Multiset.map_cons,
      Function.comp_apply, Multiset.count_cons_self, Nat.add_eq_right, Multiset.count_eq_zero]
    intro hmem
    obtain ⟨j, hj, hj'⟩ := Multiset.mem_map.1 hmem
    have hne := (mem_erase.1 hj).1
    have hij : hA.eigenvalues j = hA.eigenvalues i := Complex.ofReal_injective hj'
    linarith only [hij, he, h.add_eigenvalues_ge hA hδ hne]
  · intro w hw hne
    rw [hA.spectrum_eq_image_range] at hw
    obtain ⟨_, ⟨j, rfl⟩, rfl⟩ := hw
    have hji : j ≠ i := fun heq ↦ hne (heq ▸ rfl)
    exact sub_le_iff_le_add.2 (h.add_eigenvalues_ge hA hδ hji)

end LGT
