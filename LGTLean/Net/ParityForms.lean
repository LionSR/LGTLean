/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VectorForms
import LGTLean.Net.ParityLift

/-!
# Quadratic forms in the coordinates of even and odd parity

Let `I` be a finite set, and let the two points `(i, false)` and `(i, true)` of `I × Bool` be
exchanged by an involution. For `v : I × Bool → ℂ` put

`s i = v (i, false) + v (i, true)` and `d i = v (i, false) - v (i, true)`

(`ManyBody.paritySum` and `ManyBody.parityDiff`, without a factor `1/√2`). For square matrices `A`
and `B` on `I` let `ManyBody.parityLift A B` be the matrix on `I × Bool` that acts as `A` on the
even and as `B` on the odd functions. With `‖v‖² = ManyBody.normSqSum v`,
`ManyBody.spreadSq v = ∑_{i,j} |v i - v j|²` and `ManyBody.formRe A v = Re ⟨v, A v⟩`, the norm, the
spread and the quadratic form are computed from `s` and `d`.

## Main results

* `ManyBody.parity_norm`: `‖s‖² + ‖d‖² = 2 ‖v‖²`.
* `ManyBody.parity_spread`: `spreadSq v = spreadSq s + 2 |I| ‖d‖²`.
* `ManyBody.formRe_parityLift`: `2 Re ⟨v, parityLift A B v⟩ = Re ⟨s, A s⟩ + Re ⟨d, B d⟩`.
* `ManyBody.parityLift_constant`: if the constant function is an eigenvector of `A`, it is one of
  `parityLift A B` with the same eigenvalue.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*}

/-- The even coordinates `s i = v (i, false) + v (i, true)`, without normalization. -/
def paritySum (v : I × Bool → ℂ) (i : I) := v (i, false) + v (i, true)

/-- The odd coordinates `d i = v (i, false) - v (i, true)`, without normalization. -/
def parityDiff (v : I × Bool → ℂ) (i : I) := v (i, false) - v (i, true)

variable [Fintype I]

/-- `‖s‖² + ‖d‖² = 2 ‖v‖²` for the even and odd coordinates `s` and `d` of `v`. -/
theorem parity_norm (v : I × Bool → ℂ) :
    normSqSum (paritySum v) + normSqSum (parityDiff v) = 2 * normSqSum v := by
  simp only [normSqSum, paritySum, parityDiff, Fintype.sum_prod_type, Fintype.sum_bool,
    ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [parallelogram_law_with_norm ℂ, add_comm]

/-- The sum of all squared differences of `v` is that of its even coordinates `s` plus `2 |I| ‖d‖²`,
where `d` are its odd coordinates. -/
theorem parity_spread (v : I × Bool → ℂ) :
    spreadSq v = spreadSq (paritySum v) + 2 * Fintype.card I * normSqSum (parityDiff v) := by
  have h : ∑ i, paritySum v i = ∑ i, v i := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, paritySum, add_comm]
  rw [spreadSq_eq, spreadSq_eq, h, Fintype.card_prod, Fintype.card_bool]
  push_cast
  linarith [congrArg (fun x ↦ (Fintype.card I : ℝ) * x) (parity_norm v)]

/-- The quadratic form of `parityLift A B` is the sum of those of `A` on the even and of `B` on the
odd coordinates: `2 Re ⟨v, parityLift A B v⟩ = Re ⟨s, A s⟩ + Re ⟨d, B d⟩`. -/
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

/-- If `A 1 = e 1` for the constant function `1`, then `parityLift A B 1 = e 1`. -/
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
