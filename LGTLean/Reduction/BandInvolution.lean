/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandCovariance

/-!
# A first order matrix given by an involution

Suppose the first order matrix on an isolated band is a scalar times an involution.
A change of basis adds a commutator to the second order matrix, as in
`LGT.exists_covariant_band_basis`. Averaging over the involution removes this term.
-/

open Matrix

namespace LGT

/-- If `A` is a scalar times the permutation of an involution and the difference
`D` of two matrices is invariant, an entrywise estimate on `D - [A, V]` gives the
same estimate on `D`. The error bound may depend on the pair of indices. -/
theorem norm_le_of_commutator_involution {I : Type*} [Fintype I] [DecidableEq I]
    {u : I → I} (hu : Function.Involutive u) {A V : Matrix I I ℂ} {c : ℂ}
    (hA : ∀ i j, A i j = if u i = j then c else 0)
    {D : I → I → ℂ} (hD : ∀ i j, D (u i) (u j) = D i j)
    {B : I → I → ℝ} (hB : ∀ i j, B (u i) (u j) = B i j)
    (h : ∀ i j, ‖D i j - (A * V - V * A) i j‖ ≤ B i j) (i j : I) :
    ‖D i j‖ ≤ B i j := by
  have he : ∀ i j, (A * V - V * A) i j = c * V (u i) j - V i (u j) * c := by
    intro k l
    have hu' : ∀ r, u r = l ↔ r = u l := fun r ↦
      ⟨fun h ↦ by rw [← h, hu], fun h ↦ by rw [h, hu]⟩
    rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    congr 1
    · simp [hA, ite_mul]
    · simp [hA, hu', mul_ite]
  have h1 := h i j
  have h2 := h (u i) (u j)
  rw [hD, hB, he, hu, hu] at h2
  rw [he] at h1
  have h3 := (norm_add_le _ _).trans (add_le_add h1 h2)
  rw [show (D i j - (c * V (u i) j - V i (u j) * c)) +
      (D i j - (c * V i (u j) - V (u i) j * c)) = 2 * D i j by ring,
    norm_mul, Complex.norm_ofNat] at h3
  linarith

end LGT
