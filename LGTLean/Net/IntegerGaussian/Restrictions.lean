/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Pinning

/-!
# The covariance of an integer field increases with the set of sites

Let `A` be a positive definite real matrix on a finite set `ι` with `A i j ≤ 0` for `i ≠ j`, and
let `f : κ → ι` be injective. The integer Gaussian with weight `exp (-π x·Ax)`, conditioned on
`x = 0` outside the image of `f`, is the integer Gaussian on `κ` whose precision is the principal
submatrix `A (f i) (f j)`. Pinning heights to zero decreases the covariance
(`ManyBody.IntegerGaussian.pinned_covariance_le`). Hence, with `covariance A i j = E[x_i x_j]`,

`covariance (A.submatrix f f) i j ≤ covariance A (f i) (f j)`.

## Main results

* `ManyBody.IntegerGaussian.tsum_pinned_submatrix`: sums over pinned fields as sums over the
  fields on the smaller set.
* `ManyBody.IntegerGaussian.covariance_submatrix_le`: the inequality.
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

/-- The weight of a field on `κ` extended by zero along the injection `f` is its weight for the
principal submatrix of `A`. -/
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

/-- A sum over the fields on `ι` that vanish outside the image of the injection `f` is the sum
over the fields on `κ`, weighted with the principal submatrix of `A`. -/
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

/-- If `A` is positive definite with nonpositive off-diagonal entries and `f` is injective, each
covariance for the principal submatrix along `f` is at most the corresponding covariance for `A`. -/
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
