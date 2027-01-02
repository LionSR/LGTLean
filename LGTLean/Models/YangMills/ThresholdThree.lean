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
# The least second-order energies of the two parities of an `SU(3)` glueball

*Setting.* For `SU(3)` on the lattice `ℤ^D` with the Hamiltonian
`a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, `β` real, the one-glueball states at the momentum `k` have a
matrix indexed by the plane and the orientation of a plaquette. Its expansion in `β` through the
second order, `blochThree a β k`, is the direct sum of the even and the odd part under reversal of
the orientation, `evenThree` and `oddThree`, indexed by the planes `μ < ν` (`FourierThree.lean`).
Each is a constant, `evenCenter` or `oddCenter`, plus a multiple of `B Bᴴ`, where `B` has one column
for every direction of a link.

The unsigned Gram matrix `B₊ B₊ᴴ` has the largest eigenvalue `8 (D - 1)`, attained at `k = 0` by the
constant vector, and has a negative coefficient. The signed one vanishes at `k = 0` and has a
positive coefficient. Hence, for `a > 0`, both parts have their least eigenvalue over all real
momenta at `k = 0`:

  `evenThreshold = 16 a / 3 + β + (β² / a) c_D`,  `oddCenter = 16 a / 3 - β + (β² / a) c'_D`,

with `c_D = massCoefficientThree D` and `c'_D = oddCoefficient D`. For `|β| D ≤ a` the smaller of
the two is the even one if `β ≤ 0` and the odd one if `β > 0`. These statements concern the
second-order matrix, not the exact energies.

## Main definitions

* `LGT.YangMills.evenThreshold`: the least even energy.
* `LGT.YangMills.signedMassThree`: the least energy, with the branch selected by the sign of `β`.

## Main results

* `LGT.YangMills.threshold_le_blochThree`, `LGT.YangMills.thresholds_mem_blochThree`: the lower
  bound of the spectrum, and that both numbers are eigenvalues at `k = 0`.
* `LGT.YangMills.signedMassThree_eq_min`: the selection of the branch.
-/

open Matrix ManyBody Finset

noncomputable section

namespace LGT.YangMills

variable {D : ℕ} {a β : ℝ}

/-- The coefficient `1/4 - (11/612) (8 D - 12) - 4 · 5/1224` of `β² / a` in the least odd energy. -/
def oddCoefficient (D : ℕ) : ℝ := 1 / 4 - 11 / 612 * (8 * D - 12) - 4 * (5 / 1224)

/-- The least even energy through the second order,
`16 a / 3 + β + (β² / a) massCoefficientThree D`. The least odd energy is `oddCenter`. -/
def evenThreshold (D : ℕ) (a β : ℝ) :=
  16 / 3 * a + β + scaleThree a β * massCoefficientThree D

theorem oddCoefficient_two : oddCoefficient 2 = 11 / 68 := by norm_num [oddCoefficient]

theorem oddCoefficient_three : oddCoefficient 3 = 11 / 612 := by norm_num [oddCoefficient]

/-- The least even energy is `evenCenter + evenHopping · 8 (D - 1)`. -/
theorem evenThreshold_eq (hD : 1 ≤ D) (a β : ℝ) :
    evenThreshold D a β =
      evenCenter D a β + evenHopping a β * (8 * ((D - 1 : ℕ) : ℝ)) := by
  rw [evenThreshold, evenCenter, massCoefficientThree, evenHopping, Nat.cast_sub hD, Nat.cast_one]
  ring

/-- For `a > 0` the even part is at least `evenThreshold` as a quadratic form, at every real
momentum. -/
theorem evenThree_form_ge (hD : 1 ≤ D) (ha : 0 < a) (β : ℝ) (k : Fin D → ℝ)
    (v : Plane D → ℂ) :
    evenThreshold D a β * ∑ q, ‖v q‖ ^ 2 ≤
      (∑ q, starRingEnd ℂ (v q) * (evenThree a β (fun μ ↦ k μ) *ᵥ v) q).re := by
  rw [evenThree_eq_affineGram, affineGram_form, evenThreshold_eq hD, add_mul, mul_assoc]
  refine add_le_add_right ?_ _
  have h := sum_norm_sum_linkWave_sq_le k (fun q ↦ starRingEnd ℂ (v q))
  simp_rw [RCLike.norm_conj] at h
  exact mul_le_mul_of_nonpos_left h
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by unfold scaleThree; positivity))

/-- For `a > 0` the odd part is at least `oddCenter` as a quadratic form, at every real momentum. -/
theorem oddThree_form_ge (ha : 0 < a) (β : ℝ) (k : Fin D → ℝ)
    (v : Plane D → ℂ) :
    oddCenter D a β * ∑ q, ‖v q‖ ^ 2 ≤
      (∑ q, starRingEnd ℂ (v q) * (oddThree a β (fun μ ↦ k μ) *ᵥ v) q).re := by
  rw [oddThree_eq_affineGram, affineGram_form]
  exact le_add_of_nonneg_right (mul_nonneg (by unfold oddHopping scaleThree; positivity)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- At `k = 0` the constant vector is an eigenvector of the even part with the eigenvalue
`evenThreshold`. -/
theorem evenThree_zero_mulVec (hD : 1 ≤ D) (a β : ℝ) :
    evenThree a β (0 : Fin D → ℂ) *ᵥ (fun _ ↦ (1 : ℂ)) =
      (evenThreshold D a β : ℂ) • (fun _ ↦ (1 : ℂ)) := by
  ext q : 1
  simp only [mulVec, dotProduct, evenThree, Matrix.of_apply, mul_one, sum_add_distrib,
    sum_ite_eq, mem_univ, ite_true, ← mul_sum, sum_linkWave_zero, Pi.smul_apply,
    smul_eq_mul, evenThreshold_eq hD]
  push_cast
  rfl

/-- At `k = 0` the odd part is the scalar matrix `oddCenter`. -/
theorem oddThree_zero (D : ℕ) (a β : ℝ) :
    oddThree a β (0 : Fin D → ℂ) = (oddCenter D a β : ℂ) • 1 := by
  ext q q'
  simp [oddThree, Matrix.one_apply, boundaryWave_zero]

/-- The spectrum of `blochThree` is the union of the spectra of the even and the odd part. -/
theorem mem_spectrum_blochThree {z : ℂ} {k : Fin D → ℂ} :
    z ∈ spectrum ℂ (blochThree a β k) ↔
      z ∈ spectrum ℂ (evenThree a β k) ∨ z ∈ spectrum ℂ (oddThree a β k) := by
  simp only [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_blochThree, Polynomial.IsRoot,
    Polynomial.eval_mul, mul_eq_zero]

/-- For `a > 0` every eigenvalue of `blochThree` at a real momentum has a real part at least
`min evenThreshold oddCenter`. -/
theorem threshold_le_blochThree (hD : 1 ≤ D) (ha : 0 < a) {k : Fin D → ℝ} {z : ℂ}
    (hz : z ∈ spectrum ℂ (blochThree a β fun μ ↦ k μ)) :
    min (evenThreshold D a β) (oddCenter D a β) ≤ z.re := by
  rcases mem_spectrum_blochThree.mp hz with h | h
  · exact (min_le_left _ _).trans (le_re_spectrum_form (evenThree_form_ge hD ha _ k) h)
  · exact (min_le_right _ _).trans (le_re_spectrum_form (oddThree_form_ge ha _ k) h)

/-- For `D ≥ 2` both `evenThreshold` and `oddCenter` are eigenvalues of `blochThree` at `k = 0`. -/
theorem thresholds_mem_blochThree (hD : 2 ≤ D) (a β : ℝ) :
    (evenThreshold D a β : ℂ) ∈ spectrum ℂ (blochThree a β (0 : Fin D → ℂ)) ∧
    (oddCenter D a β : ℂ) ∈ spectrum ℂ (blochThree a β (0 : Fin D → ℂ)) := by
  let q : Plane D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have hv : (fun _ : Plane D ↦ (1 : ℂ)) ≠ 0 := fun h ↦ one_ne_zero (congrFun h q)
  constructor
  · refine mem_spectrum_blochThree.mpr (.inl (mem_spectrum_iff_det.mpr
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv, ?_⟩)))
    rw [sub_mulVec, smul_mulVec, one_mulVec, evenThree_zero_mulVec (by omega), sub_self]
  · refine mem_spectrum_blochThree.mpr (.inr (mem_spectrum_iff_det.mpr
      (Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hv, ?_⟩)))
    rw [oddThree_zero, sub_self, zero_mulVec]

/-- The least energy through the second order, `16 a / 3 - |β|` plus `β² / a` times the coefficient
of the even part for `β ≤ 0` and of the odd part for `β > 0`. -/
def signedMassThree (D : ℕ) (a β : ℝ) :=
  16 / 3 * a - |β| + scaleThree a β * (if β ≤ 0 then massCoefficientThree D else oddCoefficient D)

/-- For `β = -x ≤ 0` the number `signedMassThree` is `massThree D a x`. -/
theorem signedMassThree_neg (D : ℕ) (a : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    signedMassThree D a (-x) = massThree D a x := by
  rw [signedMassThree, abs_neg, abs_of_nonneg hx, ite_eq_left (neg_nonpos.mpr hx),
    massThree, scaleThree]
  ring

/-- If `|β| D ≤ a`, then `signedMassThree` is the smaller of the least even and the least odd
energy. -/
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
