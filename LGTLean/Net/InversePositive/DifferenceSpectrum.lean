/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Difference

/-!
# Eigenvectors of the action on differences

Let `A` be a real matrix on `n + 1` sites with row sums one and `derivative A` its action on the
differences `δ x = (x (i+1) - x i)_i`. An eigenvector of `derivative A` at `r ≠ 1` is the vector of
differences of an eigenvector of `A` at `r` (`derivative_lift`). For `r = 1` this may fail, because
of the constant vectors. For a product of two irreducible Z-matrices (`ConnectedZ`) `A` and `B` with
row sums one this case does not occur: by the maximum principle a vector `x` with `A B x ≤ x` is
constant, so the number one is not an eigenvalue of `derivative (A * B)`. For one such matrix `A`
all real eigenvalues of `derivative A` are positive.

## Main results

* `ManyBody.InversePositive.derivative_lift`: eigenvectors at `r ≠ 1`.
* `ManyBody.InversePositive.ConnectedZ.derivative_roots`: the real eigenvalues of `derivative A` are
  positive.
* `ManyBody.InversePositive.ConnectedZ.no_resonance`: one is not an eigenvalue of
  `derivative (A * B)`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} {r : ℝ}

/-- If `y` is an eigenvector of `derivative A` at `r`, then `A x - r x` is constant for the vector
`x` with differences `y` and first value zero. -/
theorem derivative_preimage (he : derivative A *ᵥ y = r • y) :
    ∃ c : ℝ, A *ᵥ primitive y - r • primitive y = c • (1 : Fin (n + 1) → ℝ) := by
  refine ⟨_, delta_eq_zero ?_⟩
  rw [map_sub, map_smul, delta_primitive, ← derivative_mulVec, he, sub_self]

/-- If `A` has row sums one, every eigenvector of `derivative A` at `r ≠ 1` consists of the
differences of an eigenvector of `A` at `r`. -/
theorem derivative_lift (h₁ : A *ᵥ 1 = 1) (he : derivative A *ᵥ y = r • y) (hr : r ≠ 1) :
    ∃ x, delta n x = y ∧ A *ᵥ x = r • x := by
  obtain ⟨c, hc⟩ := derivative_preimage he
  let a := c / (1 - r)
  refine ⟨primitive y - a • (1 : Fin (n + 1) → ℝ), ?_, ?_⟩
  · rw [map_sub, map_smul, delta_one, smul_zero, sub_zero, delta_primitive]
  · rw [mulVec_sub, mulVec_smul, h₁, smul_sub, ← sub_eq_zero, sub_sub_sub_comm, hc, smul_smul,
      ← sub_smul, ← sub_smul]
    rw [show c - (a - r * a) = 0 from sub_eq_zero.mpr
      (by rw [← one_sub_mul, mul_div_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hr))]), zero_smul]

/-- For an irreducible Z-matrix with row sums one, all real eigenvalues of `derivative A` are
positive. -/
theorem ConnectedZ.derivative_roots (h : ConnectedZ A) (h₁ : A *ᵥ 1 = 1) :
    PositiveRoots (derivative A) := by
  intro r y hy he
  obtain ⟨c, hc⟩ := derivative_preimage he
  let z := primitive y
  obtain ⟨i, hi⟩ := Finite.exists_min z
  obtain ⟨j, hj⟩ := Finite.exists_max z
  have hlt : z i < z j := by
    refine lt_of_le_of_ne (hi j) fun he' ↦ hy ?_
    have hz : z = z i • (1 : Fin (n + 1) → ℝ) := by
      ext k
      simp only [Pi.smul_apply, smul_eq_mul, Pi.one_apply, mul_one]
      exact le_antisymm ((hj k).trans_eq he'.symm) (hi k)
    rw [← delta_primitive y, show primitive y = _ from hz, map_smul, delta_one, smul_zero]
  have hlow : (A *ᵥ (z - z i • (1 : Fin (n + 1) → ℝ))) i ≤ 0 :=
    sum_nonpos (s := univ) fun k _ ↦ h.term_nonpos (i := i)
      (show 0 ≤ z - z i • (1 : Fin (n + 1) → ℝ)
      from sub_nonneg.mpr fun a ↦ by simpa using hi a) (by simp) k
  have hupp : (A *ᵥ (z j • (1 : Fin (n + 1) → ℝ) - z)) j ≤ 0 :=
    sum_nonpos (s := univ) fun k _ ↦ h.term_nonpos (i := j)
      (show 0 ≤ z j • (1 : Fin (n + 1) → ℝ) - z
      from sub_nonneg.mpr fun a ↦ by simpa using hj a) (by simp) k
  have he' : A *ᵥ z = c • (1 : Fin (n + 1) → ℝ) + r • z := sub_eq_iff_eq_add.mp hc
  simp only [mulVec_sub, mulVec_smul, h₁, he', Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Pi.one_apply, mul_one] at hlow hupp
  exact pos_of_mul_pos_left (b := z j - z i) (by linarith) (sub_pos.mpr hlt).le

/-- If `A` and `B` are irreducible Z-matrices with row sums one, a vector `x` with `A B x ≤ x` is
constant. -/
theorem ConnectedZ.subsolution (hA : ConnectedZ A) (hB : ConnectedZ B)
    (h₁ : A *ᵥ 1 = 1) (h₂ : B *ᵥ 1 = 1) (hs : (A * B) *ᵥ x ≤ x) : delta n x = 0 := by
  obtain ⟨i, hi⟩ := Finite.exists_max x
  let z := x i • (1 : Fin (n + 1) → ℝ) - x
  have h₀ : 0 ≤ z := fun j ↦ by simpa [z] using hi j
  have hz : 0 ≤ A *ᵥ B *ᵥ z := by
    rw [show z = _ - x from rfl, mulVec_sub, mulVec_smul, h₂, mulVec_sub, mulVec_smul, h₁,
      mulVec_mulVec]
    exact sub_nonneg.mpr (hs.trans (sub_nonneg.mp h₀))
  have hp : 0 ≤ B *ᵥ z := hA.maximum (y := 1) (by simp) (by simp [h₁]) hz
  have he : z = 0 := by
    by_contra hn
    exact (hB.strong h₀ hn (fun j _ ↦ hp j) i).ne (by simp [z])
  rw [← sub_eq_zero.mp he, map_smul, delta_one, smul_zero]

/-- If `A` and `B` are irreducible Z-matrices with row sums one, the number one is not an
eigenvalue of `derivative (A * B)`. -/
theorem ConnectedZ.no_resonance (hA : ConnectedZ A) (hB : ConnectedZ B)
    (h₁ : A *ᵥ 1 = 1) (h₂ : B *ᵥ 1 = 1) (hy : y ≠ 0)
    (he : derivative (A * B) *ᵥ y = r • y) : r ≠ 1 := by
  rintro rfl
  obtain ⟨c, hc⟩ := derivative_preimage he
  rw [one_smul] at hc
  apply hy
  rw [← delta_primitive y]
  rcases le_total c 0 with h | h
  · apply hA.subsolution hB h₁ h₂
    rw [← sub_nonpos, hc]
    exact smul_nonpos_of_nonpos_of_nonneg h zero_le_one
  · apply neg_eq_zero.mp
    rw [← map_neg]
    apply hA.subsolution hB h₁ h₂
    rw [mulVec_neg, neg_le_neg_iff, ← sub_nonneg, hc]
    exact smul_nonneg h zero_le_one

end ManyBody.InversePositive

end
