/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms
import LGTLean.Net.ParityLift

/-!
# Quadratic forms and variation in parity coordinates

Unnormalized sums and differences diagonalize the two blocks. In
particular the spread between pairs of indices separates as the
spread of the sum plus a scalar times the norm of the difference.
This linear algebra belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*}

/-- Unnormalized even coordinates. -/
def paritySum (v : I × Bool → ℂ) (i : I) := v (i, false) + v (i, true)

/-- Unnormalized odd coordinates. -/
def parityDiff (v : I × Bool → ℂ) (i : I) := v (i, false) - v (i, true)

variable [Fintype I]

theorem parity_norm (v : I × Bool → ℂ) :
    normSqSum (paritySum v) + normSqSum (parityDiff v) = 2 * normSqSum v := by
  simp only [normSqSum, paritySum, parityDiff, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [parallelogram_law_with_norm ℂ, add_comm]

theorem parity_spread (v : I × Bool → ℂ) :
    spreadSq v = spreadSq (paritySum v) + 2 * Fintype.card I * normSqSum (parityDiff v) := by
  have h : ∑ i, paritySum v i = ∑ i, v i := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, paritySum, add_comm]
  rw [spreadSq_eq, spreadSq_eq, h, Fintype.card_prod, Fintype.card_bool]
  push_cast
  linarith [congrArg (fun x ↦ (Fintype.card I : ℝ) * x) (parity_norm v)]

theorem formRe_parityLift (A B : Matrix I I ℂ) (v : I × Bool → ℂ) :
    2 * formRe (parityLift A B) v = formRe A (paritySum v) + formRe B (parityDiff v) := by
  have h : (2 : ℂ) * (star v ⬝ᵥ parityLift A B *ᵥ v) =
      (star (paritySum v) ⬝ᵥ A *ᵥ paritySum v) +
        (star (parityDiff v) ⬝ᵥ B *ᵥ parityDiff v) := by
    simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp [parityLift, parityMix, paritySum, parityDiff]
    ring
  simpa [formRe] using congrArg Complex.re h

theorem parityLift_constant {A : Matrix I I ℂ} (B : Matrix I I ℂ) {e : ℂ}
    (h : A *ᵥ (fun _ ↦ (1 : ℂ)) = e • (fun _ ↦ (1 : ℂ))) :
    parityLift A B *ᵥ (fun _ ↦ (1 : ℂ)) = e • (fun _ ↦ (1 : ℂ)) := by
  ext ⟨i, s⟩ : 1
  refine Eq.trans ?_ (congrFun h i)
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, mul_one]
  refine sum_congr rfl fun j _ ↦ ?_
  cases s <;> simp [parityLift, parityMix] <;> ring

end ManyBody

end
