/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballOrderingThree

/-!
# The lowest band energy of `SU(3)` on the momentum diagonal

For pure `SU(3)` gauge theory on `ℤ^D` with Hamiltonian `a ∑_e E_e² + β ∑_p (tr U_p + h.c.)`,
`β < 0` and `|β| D ≤ a`, let `M(k)` be the matrix of the first band of energies at momentum `k`,
whose indices are the coordinate planes with an orientation. At the diagonal momenta
`k = (t, …, t)` the lattice symmetries split its characteristic polynomial into five factors,
`∏_j (X - F_j(t))^{d_j}`. The labels `j : PairMode` are `evenUniform`, `evenStandard`,
`evenResidual`, `oddStandard` and `oddResidual`, where even and odd refer to charge conjugation,
and `d_j = PairMode.multiplicity D j`. The structure `IsDiagonalThree a β m δ η M F` (in
`LGTLean/Examples/GlueballDiagonalThree.lean`) compares the `F_j` with the second-order model,
with relative error `η ≤ 1/32`. Write `w = (11 / 612) β² / a` (`weightThree`).

The branch `F_evenUniform` is the lowest one at every `t`, and all other branches with `d_j > 0`
are higher by at least `D w (1 + cos t)`. So the least eigenvalue of `M(t, …, t)` is simple for
`cos t ≠ -1`. At `t = π` the three even branches meet, and its multiplicity is `D (D - 1) / 2`.

## Main results

* `LGT.YangMills.IsDiagonalThree.uniform_gap`: the distance to the other branches.
* `LGT.YangMills.IsDiagonalThree.simple`: simplicity for `cos t > -1`.
* `LGT.YangMills.IsDiagonalThree.corner`: the multiplicity at `t = π`.
-/

open Matrix ManyBody ManyBody.PairMode Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} {F : PairMode → ℝ → ℝ}

namespace IsDiagonalThree

variable {m : ℝ} (h : IsDiagonalThree a β m δ η M F)

include h

/-- Every other label `j` of positive multiplicity satisfies
`F_j(t) - F_evenUniform(t) ≥ D w (1 + cos t)`. -/
theorem uniform_gap {j : PairMode} (hj : 0 < PairMode.multiplicity D j)
    (hu : j ≠ .evenUniform) (t : ℝ) :
    D * weightThree a β * (1 + Real.cos t) ≤ F j t - F .evenUniform t := by
  have h₁ : 0 < PairMode.multiplicity D .evenUniform := by simp [PairMode.multiplicity]
  have hd : 2 ≤ (D : ℝ) := by exact_mod_cast h.dim
  have hw := h.weight_pos
  have hh : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
  by_cases he : evenLabel j
  · have h₂ : F .evenUniform Real.pi = F j Real.pi ∧
        (D : ℝ) ≤ diagonalSlope D .evenUniform - diagonalSlope D j - D / 4 := by
      cases j <;> simp only [evenLabel] at he
      · contradiction
      · exact ⟨h.even_corner.1.trans h.even_corner.2.symm, by simp [diagonalSlope]; linarith⟩
      · exact ⟨h.even_corner.1, by simp [diagonalSlope]; linarith⟩
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂.2 hw.le) hh)
      (h.even_gap h₁ hj h₂.1 t)
  · refine le_trans ?_ (h.parity_gap h₁ hj trivial he t t)
    have h₂ := (even_odd_separation h.dim h.weak.1 h.weak.2.1.le h.weak.2.2).1
    linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one t)
      (show 0 ≤ D * weightThree a β by positivity), abs_nonneg β]

/-- `F_evenUniform(t)` is an eigenvalue of `M(t, …, t)`. -/
theorem uniform_mem (t : ℝ) : (F .evenUniform t : ℂ) ∈ spectrum ℂ (M fun _ ↦ t) :=
  ((h.factors t).mem_iff _).mpr ⟨.evenUniform, by simp [PairMode.multiplicity], rfl⟩

/-- For `cos t > -1`, `F_evenUniform(t)` is a simple eigenvalue of `M(t, …, t)`, and every other
eigenvalue has a real part at least `F_evenUniform(t) + D w (1 + cos t)`. -/
theorem simple {t : ℝ} (ht : -1 < Real.cos t) :
    IsSimpleBottom (M fun _ ↦ (t : ℂ)) (F .evenUniform t)
      (F .evenUniform t + D * weightThree a β * (1 + Real.cos t)) := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast (by have := h.dim; omega : 0 < D)
  have hp : 0 < D * weightThree a β * (1 + Real.cos t) :=
    mul_pos (mul_pos hd h.weight_pos) (by linarith)
  refine ⟨h.uniform_mem t, by linarith, ?_, fun z hz ↦ ?_⟩
  · rw [(h.factors t).rootMultiplicity, sum_eq_single PairMode.evenUniform]
    · simp [PairMode.multiplicity]
    · intro j _ hj
      by_cases hn : 0 < PairMode.multiplicity D j
      · have hne : F .evenUniform t ≠ F j t :=
          (sub_pos.mp (hp.trans_le (h.uniform_gap hn hj t))).ne
        simp [hne]
      · simp [Nat.eq_zero_of_not_pos hn]
    · simp
  · obtain ⟨j, hi, rfl⟩ := ((h.factors t).mem_iff _).mp hz
    by_cases hj : j = .evenUniform
    · exact .inl (by rw [hj])
    · exact .inr (by rw [Complex.ofReal_re]; linarith [h.uniform_gap hi hj t])

/-- The least eigenvalue `E(k)` of `M(k)` is `F_evenUniform(t)` at `k = (t, …, t)`. -/
theorem bottom (he : IsQuadraticBand M E (weightThree a β) η) (t : ℝ) :
    E (fun _ ↦ t) = F .evenUniform t := by
  refine le_antisymm (he.least _ _ (h.uniform_mem t)) ?_
  obtain ⟨j, hj, h'⟩ := ((h.factors t).mem_iff _).mp (he.mem (fun _ ↦ t))
  rw [Complex.ofReal_injective h']
  by_cases h1 : j = .evenUniform
  · exact h1 ▸ le_refl _
  · have hw := h.weight_pos
    have hh : 0 ≤ 1 + Real.cos t := by linarith [Real.neg_one_le_cos t]
    exact sub_nonneg.mp (le_trans (by positivity) (h.uniform_gap hj h1 t))

/-- At `k = (π, …, π)` the least eigenvalue has the algebraic multiplicity `D (D - 1) / 2`. -/
theorem corner :
    (M fun _ ↦ (Real.pi : ℂ)).charpoly.rootMultiplicity (F .evenUniform Real.pi : ℂ) =
      D.choose 2 := by
  have h₁ : 0 < PairMode.multiplicity D .evenUniform := by simp [PairMode.multiplicity]
  have h₂ (j) (ho : ¬evenLabel j) :
      (if (F .evenUniform Real.pi : ℂ) = F j Real.pi then PairMode.multiplicity D j
        else 0) = 0 := by
    by_cases hj : 0 < PairMode.multiplicity D j
    · have hβ := abs_pos.mpr h.weak.2.1.ne
      have hne : F .evenUniform Real.pi ≠ F j Real.pi := by
        linarith [h.parity_gap h₁ hj trivial ho Real.pi Real.pi]
      simp [hne]
    · simp [Nat.eq_zero_of_not_pos hj]
  have he := h.even_corner
  rw [(h.factors Real.pi).rootMultiplicity, PairMode.univ_eq]
  simp only [sum_insert, mem_insert, mem_singleton, sum_singleton, reduceCtorEq, or_self,
    not_false_eq_true]
  rw [h₂ .oddStandard (by simp [evenLabel]), h₂ .oddResidual (by simp [evenLabel])]
  simp only [he.1, he.2, ite_true, PairMode.multiplicity]
  have hd := h.dim
  have hn := PairMode.count_le D hd
  omega

end IsDiagonalThree

end LGT.YangMills

end
