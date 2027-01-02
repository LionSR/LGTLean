/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Pinning

/-!
# Monotonicity under inclusion

Pinning to zero outside the image of an injection replaces the precision
by its principal submatrix. In a ferromagnetic field every two-point
function on the smaller set is therefore bounded by its counterpart on
the larger set.
-/

open Finset Matrix LGT.Ising

noncomputable section

namespace ManyBody.IntegerGaussian

variable {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}

variable {κ : Type*} [Fintype κ] {f : κ → ι}

private theorem sum_on_image (hf : Function.Injective f) (g : ι → ℝ)
    (hg : ∀ i, (¬ ∃ j, f j = i) → g i = 0) : ∑ i, g i = ∑ j, g (f j) := by
  classical
  rw [← sum_subset (subset_univ (univ.image f)) (fun i _ h ↦ hg i (by simpa using h)),
    sum_image hf.injOn]

theorem wt_extend_zero (hf : Function.Injective f) (A : Matrix ι ι ℝ) (x : κ → ℤ) :
    wt A (Function.extend f x 0) = wt (A.submatrix f f) x := by
  simp only [wt, dotProduct, mulVec]
  congr 2
  rw [sum_on_image hf _ (by
    intro i hi
    simp [embed, Function.extend_apply' (f := f) x 0 i hi])]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_on_image hf (fun j ↦ A (f i) j * embed (Function.extend f x 0) j) (by
    intro j hj
    simp [embed, Function.extend_apply' (f := f) x 0 j hj])]
  simp only [submatrix_apply, embed, hf.extend_apply]

theorem tsum_pinned_submatrix [DecidableEq ι] (hf : Function.Injective f)
    (A : Matrix ι ι ℝ) (g : (ι → ℤ) → ℝ) :
    ∑' x, g x * pinnedWeight (univ.image f)ᶜ A x =
      ∑' y, g (Function.extend f y 0) * wt (A.submatrix f f) y := by
  have he : Function.Injective (fun y : κ → ℤ ↦ Function.extend f y 0) := by
    intro x y h
    funext j
    simpa only [hf.extend_apply] using congrFun h (f j)
  rw [← he.tsum_eq]
  · refine tsum_congr fun y ↦ ?_
    have hp : ∀ i ∈ (univ.image f)ᶜ, Function.extend f y (0 : ι → ℤ) i = 0 := by
      intro i hi
      exact Function.extend_apply' _ _ _ (by simpa using hi)
    rw [pinnedWeight, ite_eq_left hp, wt_extend_zero hf]
  rw [Function.support_subset_iff]
  intro x hx
  refine ⟨x ∘ f, ?_⟩
  funext i
  by_cases hi : ∃ j, f j = i
  · obtain ⟨j, rfl⟩ := hi
    exact hf.extend_apply (x ∘ f) 0 j
  change Function.extend f (x ∘ f) 0 i = x i
  rw [Function.extend_apply' (f := f) (x ∘ f) 0 i hi, Pi.zero_apply]
  by_contra h
  have hn : ¬ ∀ i ∈ (univ.image f)ᶜ, x i = 0 := fun h' ↦ h (h' i (by simpa using hi)).symm
  exact hx (by rw [pinnedWeight, ite_eq_right hn, mul_zero])

/-- Entrywise comparison for principal restrictions of a positive definite
precision with nonpositive off-diagonal entries. -/
theorem covariance_submatrix_le (hA : A.PosDef) (hF : ∀ i j, i ≠ j → A i j ≤ 0)
    (hf : Function.Injective f) (i j : κ) :
    covariance (A.submatrix f f) i j ≤ covariance A (f i) (f j) := by
  classical
  have h := pinned_covariance_le (univ.image f)ᶜ hA hF (f i) (f j)
  have he := tsum_pinned_submatrix hf A (fun _ ↦ 1)
  simp only [one_mul] at he
  rw [he, tsum_pinned_submatrix hf A (heightPair (f i) (f j))] at h
  simpa only [covariance, mass, heightPair, embed, hf.extend_apply] using h

end ManyBody.IntegerGaussian
