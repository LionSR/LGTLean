/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMinimum
import QICLean.Spectral.Eigenvalue.CompressionEnergyBounds

/-!
# The boundary matrix in the two charge sectors

In the second order glueball matrix at a uniform real coupling, the odd
block is a scalar plus a nonnegative multiple of the Gram matrix of the
boundary operator for positive electric coupling. The multiple is positive
for three or more colours and nonzero magnetic coupling. In `squareIncidence`
the sign is positive for a backward traversal. Reversing all these signs
leaves the Gram matrix unchanged. Every translation-invariant
combination of oriented squares is in the kernel. This identifies the bottom of the odd
block even when the absolute row bound is strict.
-/

open Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {N L D : ℕ} [NeZero L]

theorem parityExchange_gram [Fact (1 < L)] (N : ℕ) (r : Bool) (p q : PlaquetteIndex L D) :
    (parityExchange N r p q : ℂ) = (bandSign r : ℂ) * parityHopping N r *
      ((squareIncidence L D r)ᴴ * squareIncidence L D r) p q := by
  rw [parityExchange_eq_sum, Complex.ofReal_sum, squareIncidence_gram, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs
  · simp
  · cases r <;> simp [bandSign]

/-- At odd parity use signed incidence. At even parity use its absolute value. -/
theorem parityMatrix_eq_gram (hL : 3 ≤ L) (N : ℕ) (a x : ℝ) (r : Bool) :
    parityMatrix (glueballMatrix (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))) r =
      (((parityDiagonal N D r + 4 * bandSign r * parityHopping N r) * (x ^ 2 / a) : ℝ) : ℂ) • 1 -
      ((bandSign r * parityHopping N r * (x ^ 2 / a) : ℝ) : ℂ) •
        ((squareIncidence L D r)ᴴ * squareIncidence L D r) := by
  have : Fact (1 < L) := ⟨by omega⟩
  ext p q
  rw [parityMatrix_glueballMatrix hL, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, smul_eq_mul]
  by_cases hp : p = q
  · subst q
    rw [ite_eq_left rfl, ite_eq_left rfl, squareIncidence_gram_self]
    push_cast
    ring
  · rw [ite_eq_right hp, ite_eq_right hp, Complex.ofReal_mul, Complex.ofReal_neg,
      parityExchange_gram]
    push_cast
    ring

/-- The two lowest shifts at quadratic order with the factor `x² / a`
removed. The first-order splitting at three colours is treated separately. -/
def parityMinimum (N D : ℕ) (r : Bool) : ℝ :=
  if r then parityDiagonal N D true - 4 * parityHopping N true else parityLower N D false

/-- Every cycle gives a lowest odd mode. -/
theorem parityMatrix_odd_mulVec (hL : 3 ≤ L) (N : ℕ) (a x : ℝ)
    {v : PlaquetteIndex L D → ℂ} (hv : squareIncidence L D true *ᵥ v = 0) :
    parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) true *ᵥ v =
      ((parityMinimum N D true * (x ^ 2 / a) : ℝ) : ℂ) • v := by
  rw [parityMatrix_eq_gram hL, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero, sub_zero]
  simp [parityMinimum, bandSign, sub_eq_add_neg]

/-- The row sums at both parities give eigenvalues. In the odd sector it
is essential to keep the signs when summing the row. -/
theorem sum_parityMatrix (hL : 3 ≤ L) (N : ℕ) (a x : ℝ) (r : Bool)
    (p : PlaquetteIndex L D) :
    (∑ q, parityMatrix (glueballMatrix N a (fun _ ↦ -(x : ℂ))) r p q) =
      ((parityMinimum N D r * (x ^ 2 / a) : ℝ) : ℂ) := by
  have : Fact (1 < L) := ⟨by omega⟩
  cases r
  · exact sum_parityMatrix_of_exchange hL N a x false p fun q _ ↦ parityExchange_even _ _ _
  · have h := parityMatrix_odd_mulVec hL N a x
      (squareIncidence_mulVec_const (L := L) (D := D) fun _ ↦ 1)
    simpa [Matrix.mulVec, dotProduct] using congrFun h p

theorem parityMatrix_odd_posSemidef (hN : 3 ≤ N) (hL : 3 ≤ L)
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (parityMatrix (glueballMatrix (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))) true -
      ((parityMinimum N D true * (x ^ 2 / a) : ℝ) : ℂ) • 1).PosSemidef := by
  have hp := parityHopping_pos hN true
  have hc : (0 : ℂ) ≤ ((parityHopping N true * (x ^ 2 / a) : ℝ) : ℂ) :=
    Complex.zero_le_real.2 (by positivity)
  rw [parityMatrix_eq_gram hL]
  simpa [bandSign, parityMinimum, sub_eq_add_neg, neg_smul] using
    (Matrix.posSemidef_conjTranspose_mul_self (squareIncidence L D true)).smul hc

/-- **The least shift in each parity block.** This statement concerns the
matrix `glueballMatrix` alone. Its identification with the full quadratic
correction here requires `4 ≤ N`. -/
theorem isLeast_parityMatrix (hN : 3 ≤ N) (hD : 2 ≤ D) (hL : 3 ≤ L)
    {a : ℝ} (ha : 0 < a) (x : ℝ) (r : Bool) :
    let B := glueballMatrix (L := L) (D := D) N a (fun _ ↦ -(x : ℂ))
    let ht := isHermitian_parityMatrix (t := B) (isHermitian_glueballMatrix _ _ _)
      (glueballMatrix_flip hL N a x) r
    IsLeast (Set.range ht.eigenvalues) (parityMinimum N D r * (x ^ 2 / a)) := by
  let dir : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (PlaquetteIndex L D) := ⟨(0, dir)⟩
  intro B ht
  constructor
  · have hb := mem_spectrum_of_row_sum (sum_parityMatrix (D := D) hL N a x r)
    rw [ht.spectrum_eq_image_range] at hb
    obtain ⟨y, hy, he⟩ := hb
    exact Complex.ofReal_injective he ▸ hy
  · rintro _ ⟨i, rfl⟩
    cases r
    · have heig : (ht.eigenvalues i : ℂ) ∈ spectrum ℂ (parityMatrix B false) := by
        rw [ht.spectrum_eq_image_range]
        exact ⟨_, ⟨i, rfl⟩, rfl⟩
      exact le_of_mem_spectrum_of_row_bound heig (parity_row_bound_of_three_le hN hL ha x false)
    · apply Matrix.le_eigenvalue_of_posSemidef_shift _ _ _ (ht.eigenvectorBasis i).ofLp
        (parityMatrix_odd_posSemidef hN hL ha x)
      · simpa only [Pi.smul_def, Complex.real_smul, smul_eq_mul] using ht.mulVec_eigenvectorBasis i
      · rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
        rw [orthonormal_iff_ite.1 ht.eigenvectorBasis.orthonormal, ite_eq_left rfl]

/-- The loss in the odd sector from replacing each signed hopping
amplitude by its absolute value. -/
theorem parityMinimum_odd_sub (N D : ℕ) :
    parityMinimum N D true - parityLower N D true =
      8 * (D - 2 : ℝ) * parityHopping N true := by
  simp only [parityMinimum, ↓reduceIte, parityLower]
  ring

theorem parityLower_odd_lt_minimum (hN : 3 ≤ N) (hD : 3 ≤ D) :
    parityLower N D true < parityMinimum N D true := by
  rw [← sub_pos, parityMinimum_odd_sub]
  have hd : (2 : ℝ) < D := by exact_mod_cast hD
  have hp := parityHopping_pos hN true
  exact mul_pos (mul_pos (by norm_num) (sub_pos.2 hd)) hp

theorem parityMinimum_light (N D : ℕ) :
    parityMinimum N D (lightParity N D) = parityLower N D (lightParity N D) := by
  cases h : lightParity N D
  · rfl
  · have hd : D = 2 := (of_decide_eq_true h : D = 2 ∧ 5 ≤ N).1
    rw [← sub_eq_zero, parityMinimum_odd_sub, hd]
    norm_num

end LGT.YangMills
