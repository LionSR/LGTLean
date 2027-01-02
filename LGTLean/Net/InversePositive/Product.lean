/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.Inverse

/-!
# The bottom of a product of two inverse-positive matrices

The matrices may be positive in different inner products. In
particular the proof does not assume a common diagonal symmetrizer.

Move this matrix result to QICLean once the interface for products
of nonsymmetric factors has settled.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ} {x y : ι → ℝ}

/-- A positive eigenvector spanning the bottom eigenspace. The lower
bound is for positive real roots and requires no spectral regularity. -/
structure IsBottom (A : Matrix ι ι ℝ) (l : ℝ) (v : ι → ℝ) : Prop where
  pos : 0 < l
  strict : ∀ i, 0 < v i
  eigen : A *ᵥ v = l • v
  least : ∀ r : ℝ, 0 < r → ∀ w : ι → ℝ, w ≠ 0 → A *ᵥ w = r • w → l ≤ r
  simple : ∀ w : ι → ℝ, A *ᵥ w = l • w → ∃ t : ℝ, w = t • v

theorem mulVec_pos (h : ∀ i j, 0 < A i j) (hx : 0 ≤ x) (hne : x ≠ 0) (i : ι) :
    0 < (A *ᵥ x) i := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
  have hp : 0 < x k := lt_of_le_of_ne (hx k) (Ne.symm hk)
  exact (mul_pos (h i k) hp).trans_le (single_le_sum
    (f := fun j ↦ A i j * x j) (fun j _ ↦ mul_nonneg (h i j).le (hx j)) (mem_univ k))

variable [DecidableEq ι]

theorem inv_eigen (hA : IsUnit A.det) {r : ℝ} (hr : r ≠ 0) (he : A *ᵥ x = r • x) :
    A⁻¹ *ᵥ x = r⁻¹ • x := by
  have h := congrArg (A⁻¹ *ᵥ ·) he
  rw [mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec, mulVec_smul] at h
  rw [← inv_smul_smul₀ hr (A⁻¹ *ᵥ x), ← h]

theorem exists_bottom [Nonempty ι] (pf : PerronFor ι) (hA : IsUnit A.det)
    (hp : ∀ i j, 0 < A⁻¹ i j) : ∃ l v, IsBottom A l v := by
  obtain ⟨r, v, hv, hv₀, hv', hmax, hs⟩ := pf A⁻¹ fun i j ↦ (hp i j).le
  have hpos (i) : 0 < r * v i := by
    have h := mulVec_pos hp hv₀ hv i
    rw [hv', Pi.smul_apply, smul_eq_mul] at h
    exact h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hr := pos_of_mul_pos_left (hpos i) (hv₀ i)
  have hw (j) := pos_of_mul_pos_right (hpos j) hr.le
  refine ⟨r⁻¹, v, inv_pos.mpr hr, hw, ?_, ?_, ?_⟩
  · have h := congrArg (A *ᵥ ·) hv'
    rw [mulVec_mulVec, mul_nonsing_inv _ hA, one_mulVec, mulVec_smul] at h
    rw [← inv_smul_smul₀ hr.ne' (A *ᵥ v), ← h]
  · intro z hz w hw₀ he
    have h := hmax _ w hw₀ (inv_eigen hA hz.ne' he)
    rw [abs_of_pos (inv_pos.mpr hz)] at h
    simpa using (inv_le_inv₀ hr (inv_pos.mpr hz)).mpr h
  · intro w he
    apply hs hp hw w
    simpa only [inv_inv] using inv_eigen hA (inv_ne_zero hr.ne') he

omit [DecidableEq ι] in
theorem ConnectedZ.product [Nonempty ι] (hA : ConnectedZ A) (hB : ConnectedZ B)
    (ha : PositiveRoots A) (hb : PositiveRoots B) (pf : PerronFor ι) :
    ∃ l v, IsBottom (A * B) l v := by
  classical
  apply exists_bottom pf
  · rw [det_mul]
    exact ha.unit.mul hb.unit
  · intro i j
    rw [Matrix.mul_inv_rev, Matrix.mul_apply]
    exact sum_pos (fun k _ ↦ mul_pos (hB.inv_pos hb pf i k) (hA.inv_pos ha pf k j))
      univ_nonempty

end ManyBody.InversePositive

end
