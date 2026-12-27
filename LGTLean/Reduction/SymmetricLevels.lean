/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.NearlyRankOne
import LGTLean.Reduction.BlochMatrixLimit

/-!
# The two levels of a symmetric matrix of the size three

Let a Hermitian matrix `B` of the size three have the characteristic polynomial of a matrix
`α + β J` with equal diagonal elements and equal other elements, for example because it is similar
to a matrix that commutes with all permutations of the basis. Then `B` has the eigenvalue
`e_A = α + 3 β` and, twice, `e_E = α`. If the elements of `B` differ by at most `δ` from those of
`m - c J` with `c ≥ 0`, then `|e_A - (m - 3 c)| ≤ 75 δ` and `|e_E - m| ≤ 75 δ`
(`LGT.exists_symmetric_levels`). In contrast to `LGT.exists_eigenvalues_near` the two eigenvalues
close to `m` are equal.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Matrix

noncomputable section

namespace LGT

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The matrix with the diagonal elements `α + β` and the other elements `β`. -/
def symmetricMatrix (Q : Type*) [DecidableEq Q] (α β : ℂ) : Matrix Q Q ℂ :=
  .of fun q q' ↦ (if q = q' then α else 0) + β

theorem symmetricMatrix_mulVec (α β : ℂ) (u : Q → ℂ) (q : Q) :
    (symmetricMatrix Q α β *ᵥ u) q = α * u q + β * ∑ q', u q' := by
  change ∑ q', ((if q = q' then α else 0) + β) * u q' = _
  simp_rw [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [mul_sum]

theorem mem_spectrum_symmetricMatrix [Nontrivial Q] (α β : ℂ) :
    α + Fintype.card Q * β ∈ spectrum ℂ (symmetricMatrix Q α β) ∧
      α ∈ spectrum ℂ (symmetricMatrix Q α β) := by
  have h1 : ∀ {z : ℂ} {u : Q → ℂ}, u ≠ 0 → symmetricMatrix Q α β *ᵥ u = z • u →
      z ∈ spectrum ℂ (symmetricMatrix Q α β) := fun {z u} hu h ↦
    mem_spectrum_iff_det.2 (Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, by
      rw [sub_mulVec, smul_mulVec, one_mulVec, h, sub_self]⟩)
  obtain ⟨p, r, hpr⟩ := exists_pair_ne Q
  constructor
  · refine h1 (u := fun _ ↦ 1) (fun h ↦ one_ne_zero (congrFun h p)) (funext fun q ↦ ?_)
    rw [symmetricMatrix_mulVec, sum_const, card_univ, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
    ring
  · refine h1 (u := Pi.single p 1 - Pi.single r 1) (fun h ↦ ?_) (funext fun q ↦ ?_)
    · have h2 := congrFun h p
      simp [hpr] at h2
    · rw [symmetricMatrix_mulVec]
      simp

/-- **The two levels** of a matrix that is symmetric under all permutations up to similarity. -/
theorem exists_symmetric_levels (hQ : Fintype.card Q = 3) {B : Matrix Q Q ℂ} (hB : B.IsHermitian)
    {α β : ℂ} (h : B.charpoly = (symmetricMatrix Q α β).charpoly) {m c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 ≤ δ) (hn : ∀ q q', ‖B q q' - ((if q = q' then (m : ℂ) else 0) - c)‖ ≤ δ) :
    ∃ eA eE : ℝ, (eA : ℂ) = α + 3 * β ∧ (eE : ℂ) = α ∧ |eA - (m - 3 * c)| ≤ 75 * δ ∧
      |eE - m| ≤ 75 * δ := by
  have hQ1 : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨h1, h2⟩ := mem_spectrum_symmetricMatrix (Q := Q) α β
  rw [← spectrum_eq_of_charpoly_eq h, hB.spectrum_eq_image_range] at h1 h2
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h1
  obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h2
  rw [hQ] at hi
  have hi' : ((hB.eigenvalues i : ℝ) : ℂ) = α + 3 * β := by simpa using hi
  have hj' : ((hB.eigenvalues j : ℝ) : ℂ) = α := by simpa using hj
  refine ⟨_, _, hi', hj', ?_⟩
  -- the trace
  have htr : hB.eigenvalues i + 2 * hB.eigenvalues j = ∑ k, hB.eigenvalues k := by
    have h3 : B.trace = (symmetricMatrix Q α β).trace := by
      rw [Matrix.trace_eq_neg_charpoly_coeff, Matrix.trace_eq_neg_charpoly_coeff, h]
    have h4 : (symmetricMatrix Q α β).trace = 3 * α + 3 * β := by
      change ∑ q : Q, ((if q = q then α else 0) + β) = _
      simp only [ite_true, sum_const, card_univ, hQ, nsmul_eq_mul]
      push_cast
      ring
    rw [hB.trace_eq_sum_eigenvalues, h4] at h3
    have h5 : ((hB.eigenvalues i + 2 * hB.eigenvalues j : ℝ) : ℂ) =
        ((∑ k, hB.eigenvalues k : ℝ) : ℂ) := by
      push_cast
      rw [hi', hj']
      refine Eq.trans ?_ h3.symm
      ring
    exact_mod_cast h5
  obtain ⟨i₀, h5, h6⟩ := exists_eigenvalues_near hB hc hδ hn
  rw [hQ] at h5 h6
  have h7 : ((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 2) * δ = 15 * δ := by norm_num
  rw [h7] at h5
  simp_rw [h7] at h6
  have h8 : ((3 : ℕ) : ℝ) * c = 3 * c := by norm_num
  rw [h8] at h5
  -- the sum over the other two eigenvalues
  have hsum : |∑ k, hB.eigenvalues k - hB.eigenvalues i₀ - 2 * m| ≤ 30 * δ := by
    have h9 : ∑ k, hB.eigenvalues k - hB.eigenvalues i₀ - 2 * m =
        ∑ k ∈ univ.erase i₀, (hB.eigenvalues k - m) := by
      rw [sum_sub_distrib, sum_const, card_erase_of_mem (mem_univ _), card_univ, hQ,
        ← add_sum_erase univ _ (mem_univ i₀), nsmul_eq_mul]
      push_cast
      ring
    rw [h9]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk ↦ h6 k (ne_of_mem_erase hk)).trans
      (le_of_eq ?_))
    rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, hQ, nsmul_eq_mul]
    push_cast
    ring
  rw [← htr] at hsum
  rw [abs_le] at h5 hsum
  by_cases hi0 : i = i₀ <;> by_cases hj0 : j = i₀
  · subst hi0
    subst hj0
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · subst hi0
    have h9 := abs_le.1 (h6 j hj0)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · subst hj0
    have h9 := abs_le.1 (h6 i hi0)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩
  · have h9 := abs_le.1 (h6 j hj0)
    have h10 := abs_le.1 (h6 i hi0)
    exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩⟩

end LGT

end
