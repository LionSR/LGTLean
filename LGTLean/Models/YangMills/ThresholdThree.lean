/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FourierThree
import LGTLean.Models.YangMills.MassCoefficientThree
import LGTLean.Reduction.BlochMatrixLimit
import LGTLean.Net.GramTrial

/-!
# Sharp thresholds of the two SU(3) parity blocks at second order

The unsigned incidence matrix has maximal squared norm `8 (D - 1)`
at zero momentum. The boundary matrix vanishes there. Because their
coefficients have opposite signs, both block minima are attained at
zero momentum. This calculation concerns the second-order symbol.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

/-- Coefficient of `β² / a` at the bottom of the odd block. -/
def oddCoefficient (D : ℕ) : ℝ := 1 / 4 - 11 / 612 * (8 * D - 12) - 4 * (5 / 1224)

/-- Lowest even energy to second order. The odd counterpart is `oddCenter`. -/
def evenThreshold (D : ℕ) (a β : ℝ) :=
  16 / 3 * a + β + scaleThree a β * massCoefficientThree D

theorem oddCoefficient_two : oddCoefficient 2 = 11 / 68 := by norm_num [oddCoefficient]

theorem oddCoefficient_three : oddCoefficient 3 = 11 / 612 := by norm_num [oddCoefficient]

theorem evenThreshold_eq (hD : 1 ≤ D) (a β : ℝ) :
    evenThreshold D a β =
      evenCenter D a β + evenHopping a β * (8 * ((D - 1 : ℕ) : ℝ)) := by
  rw [evenThreshold, evenCenter, massCoefficientThree, evenHopping, Nat.cast_sub hD, Nat.cast_one]
  ring

theorem evenThree_form_ge (hD : 1 ≤ D) (ha : 0 < a) (β : ℝ) (k : Fin D → ℝ)
    (v : Directions D → ℂ) :
    evenThreshold D a β * ∑ q, ‖v q‖ ^ 2 ≤
      (∑ q, starRingEnd ℂ (v q) * (evenThree a β (fun μ ↦ k μ) *ᵥ v) q).re := by
  rw [evenThree_eq_affineGram, affineGram_form, evenThreshold_eq hD, add_mul, mul_assoc]
  refine add_le_add_right ?_ _
  have h := sum_norm_sum_linkWave_sq_le k (fun q ↦ starRingEnd ℂ (v q))
  simp_rw [RCLike.norm_conj] at h
  exact mul_le_mul_of_nonpos_left h
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by unfold scaleThree; positivity))

theorem oddThree_form_ge (ha : 0 < a) (β : ℝ) (k : Fin D → ℝ)
    (v : Directions D → ℂ) :
    oddCenter D a β * ∑ q, ‖v q‖ ^ 2 ≤
      (∑ q, starRingEnd ℂ (v q) * (oddThree a β (fun μ ↦ k μ) *ᵥ v) q).re := by
  rw [oddThree_eq_affineGram, affineGram_form]
  exact le_add_of_nonneg_right (mul_nonneg (by unfold oddHopping scaleThree; positivity)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

theorem evenThree_zero_mulVec (hD : 1 ≤ D) (a β : ℝ) :
    evenThree a β (0 : Fin D → ℂ) *ᵥ (fun _ ↦ (1 : ℂ)) =
      (evenThreshold D a β : ℂ) • (fun _ ↦ (1 : ℂ)) := by
  ext q : 1
  simp only [mulVec, dotProduct, evenThree, Matrix.of_apply, mul_one, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum, sum_linkWave_zero, Pi.smul_apply,
    smul_eq_mul, evenThreshold_eq hD]
  push_cast
  rfl

theorem oddThree_zero (D : ℕ) (a β : ℝ) :
    oddThree a β (0 : Fin D → ℂ) = (oddCenter D a β : ℂ) • 1 := by
  ext q q'
  simp [oddThree, Matrix.one_apply, boundaryWave_zero]

theorem mem_spectrum_blochThree {z : ℂ} {k : Fin D → ℂ} :
    z ∈ spectrum ℂ (blochThree a β k) ↔
      z ∈ spectrum ℂ (evenThree a β k) ∨ z ∈ spectrum ℂ (oddThree a β k) := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_blochThree, Polynomial.IsRoot,
    Polynomial.eval_mul, mul_eq_zero]

/-- A lower bound for every eigenvalue at every real momentum. -/
theorem threshold_le_blochThree (hD : 1 ≤ D) (ha : 0 < a) {k : Fin D → ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (blochThree a β fun μ ↦ k μ)) :
    min (evenThreshold D a β) (oddCenter D a β) ≤ z.re := by
  rcases mem_spectrum_blochThree.mp hz with h | h
  · exact (min_le_left _ _).trans (le_re_spectrum_form (evenThree_form_ge hD ha _ k) h)
  · exact (min_le_right _ _).trans (le_re_spectrum_form (oddThree_form_ge ha _ k) h)

/-- Both predicted thresholds occur, including when they coincide. -/
theorem thresholds_mem_blochThree (hD : 2 ≤ D) (a β : ℝ) :
    (evenThreshold D a β : ℂ) ∈ spectrum ℂ (blochThree a β (0 : Fin D → ℂ)) ∧
    (oddCenter D a β : ℂ) ∈ spectrum ℂ (blochThree a β (0 : Fin D → ℂ)) := by
  let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have hv : (fun _ : Directions D ↦ (1 : ℂ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h q)
  constructor
  · refine mem_spectrum_blochThree.mpr (.inl (mem_spectrum_iff_det.mpr
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv, ?_⟩)))
    rw [sub_mulVec, smul_mulVec, one_mulVec, evenThree_zero_mulVec (by omega), sub_self]
  · refine mem_spectrum_blochThree.mpr (.inr (mem_spectrum_iff_det.mpr
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv, ?_⟩)))
    rw [oddThree_zero, sub_self, zero_mulVec]

/-- The second-order mass prediction with the conventional *negative*
magnetic coupling selecting the even branch. -/
def signedMassThree (D : ℕ) (a β : ℝ) :=
  16 / 3 * a - |β| + scaleThree a β * (if β ≤ 0 then massCoefficientThree D else oddCoefficient D)

/-- Agreement with the negative-coupling convention of `GlueballMinimumThree`. -/
theorem signedMassThree_neg (D : ℕ) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    signedMassThree D a (-x) = massThree D a x := by
  rw [signedMassThree, abs_neg, abs_of_nonneg hx, ite_eq_left (neg_nonpos.mpr hx),
    massThree, scaleThree]
  ring

/-- A simple sufficient condition for selecting the lower branch. -/
theorem signedMassThree_eq_min (hD : 1 ≤ D) (ha : 0 < a) (hβ : |β| * D ≤ a) :
    signedMassThree D a β = min (evenThreshold D a β) (oddCenter D a β) := by
  have h : |massCoefficientThree D - oddCoefficient D| ≤ D := by
    have hD' : 1 ≤ (D : ℝ) := by exact_mod_cast hD
    rw [massCoefficientThree, oddCoefficient, abs_le]
    constructor <;> linarith
  have he : |scaleThree a β * (massCoefficientThree D - oddCoefficient D)| ≤ |β| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ scaleThree a β by unfold scaleThree; positivity)]
    refine (mul_le_mul_of_nonneg_left h (by unfold scaleThree; positivity)).trans ?_
    rw [scaleThree, div_mul_eq_mul_div, div_le_iff₀ ha, ← sq_abs, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left hβ (abs_nonneg _)
  change signedMassThree D a β = min (evenThreshold D a β)
    (16 / 3 * a - β + scaleThree a β * oddCoefficient D)
  rw [signedMassThree, evenThreshold]
  by_cases hβ' : β ≤ 0
  · rw [ite_eq_left hβ', abs_of_nonpos hβ', sub_neg_eq_add, min_eq_left]
    rw [abs_of_nonpos hβ'] at he
    linarith [(abs_le.mp he).2]
  · have hβ0 := le_of_not_ge hβ'
    rw [ite_eq_right hβ', abs_of_nonneg hβ0, min_eq_right]
    rw [abs_of_nonneg hβ0] at he
    linarith [(abs_le.mp he).1]

end LGT.YangMills

end
