/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RayleighSeparation
import LGTLean.Reduction.BlochSign

/-!
# An energy bound for vectors orthogonal to the sign vector

For a Hermitian hopping matrix, a lower bound involving the variance after
a change of signs gives an extra term for an eigenvector whose signed
components sum to zero. The estimate uses the unnormalised variance.
-/

open Matrix

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q] {M : Matrix Q Q ℂ} {s : Q → ℝ} {w : Q → ℂ}

/-- Changing the signs of both rows and columns changes the coordinates
of each eigenvector by the same signs. -/
theorem signedMatrix_mulVec_of_eigen (hs : ∀ i, s i * s i = 1) {e : ℂ}
    (hw : M *ᵥ w = e • w) :
    signedMatrix s M *ᵥ (fun i ↦ (s i : ℂ) * w i) =
      e • (fun i ↦ (s i : ℂ) * w i) := by
  ext i
  change _ = e * ((s i : ℂ) * w i)
  rw [mul_left_comm, show e * w i = (M *ᵥ w) i from (congrFun hw i).symm]
  simp only [mulVec_apply, dotProduct, row_apply, signedMatrix_apply, Complex.ofReal_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h : (s j : ℂ) * (s j : ℂ) = 1 := by exact_mod_cast hs j
  linear_combination ((s i : ℂ) * M i j * w j) * h

theorem HasRayleighBounds.signed_eigenvalue {l u δ e : ℝ}
    (h : HasRayleighBounds (signedMatrix s M) l u δ) (hs : ∀ i, s i * s i = 1)
    (hδ : 0 ≤ δ) (hw : M *ᵥ w = (e : ℂ) • w) (hne : w ≠ 0) :
    l ≤ e ∧ ((∑ i, (s i : ℂ) * w i) = 0 → l + 2 * Fintype.card Q * δ ≤ e) := by
  let v := fun i ↦ (s i : ℂ) * w i
  have hp : 0 < ∑ i, ‖v i‖ ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
      by_contra! h
      exact hne (funext h)
    have hsi : (s i : ℂ) ≠ 0 := by
      have : (s i : ℂ) * (s i : ℂ) = 1 := by exact_mod_cast hs i
      exact left_ne_zero_of_mul_eq_one this
    have hv : v i ≠ 0 := mul_ne_zero hsi hi
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
  have hv : signedMatrix s M *ᵥ v = (e : ℂ) • v := signedMatrix_mulVec_of_eigen hs hw
  have h₁ := h.lower v
  have hr : (∑ i, starRingEnd ℂ (v i) * ((e : ℂ) • v) i).re = e * ∑ i, ‖v i‖ ^ 2 := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hv, hr] at h₁
  refine ⟨le_of_mul_le_mul_right ((le_add_of_nonneg_right (by positivity)).trans h₁) hp,
    fun hz ↦ le_of_mul_le_mul_right ?_ hp⟩
  change ∑ i, v i = 0 at hz
  rw [sum_sum_norm_sub_sq, hz, norm_zero] at h₁
  linarith only [h₁]

end LGT
