/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.MirrorFermion.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import QICLean.Algebra.SpinCover.Basic

/-!
# Mirror fermions coupled to an `SO(6)` vector spin field: the determinant is nonnegative

Y. Kikukawa, arXiv:1710.11101, studies the mirror sector of the two-dimensional `1⁴(-1)⁴` model,
where the Ginsparg–Wilson mirror fermions are coupled to a spin field `E(x)` with values in the unit
sphere of `ℝ⁶`. At large Yukawa coupling and zero gauge coupling the weight of `E` is

  `det (u† i Γ⁶ Γ^a E^a u)`,

where the columns of `u` are an orthonormal basis of the range of a chiral projection `P`. The
source finds it positive for random fields, and argues that it is positive semidefinite for every
field with the assumption that its zeros are only of a certain kind. This file proves for every `E`,
in the general form that uses only the charge conjugation `σ₁ conj P σ₁ = 1 - P` of the projection,

  `det (u† i Γ⁶ Γ^a E^a u) ≥ 0` (`LGT.MirrorFermion.exists_det_vectorSpin_eq_ofReal`).

The projection of the source is in `LGTLean/Models/MirrorFermion/OverlapBasis.lean`.

## Proof

On the spinors with `Γ⁷ = 1` one has `i Γ⁶ Γ^a E^a = i W` with `W = E⁶ - i ∑ E^j g_j` for five
anticommuting Hermitian matrices `g_j` of size four. Let `W = w²` with `w = c - i ∑ t_j g_j` for
real `c`, `t_j`. Then the determinant is that of

  `(1 - P + P w²) w† = (1 - P) w† + P w`.

Let `Θ = σ₁ ⊗ (σ₂ ⊗ σ₃)` followed by complex conjugation. It exchanges `P` and `1 - P`, and `w` and
`w†`, so that it commutes with this operator, and `Θ² = -1`.
-/

open Matrix ComplexConjugate
open scoped Kronecker

noncomputable section

namespace LGT

namespace MirrorFermion

/-- A matrix that commutes with an antilinear map `x ↦ R conj x` of square `-1` has a nonnegative
determinant. -/
theorem exists_det_eq_ofReal_of_conj {n : Type*} [Fintype n] [DecidableEq n] {R A : Matrix n n ℂ}
    (hR : R * R.map conj = -1) (hA : R * A.map conj = A * R) : ∃ r : ℝ, 0 ≤ r ∧ A.det = r := by
  have hc : ∀ (M : Matrix n n ℂ) (x : n → ℂ), (fun i ↦ conj ((M *ᵥ x) i)) =
      M.map conj *ᵥ fun i ↦ conj (x i) := fun M x ↦ by
    ext i
    simp [mulVec, dotProduct, map_sum]
  let Θ : (n → ℂ) →ₛₗ[starRingEnd ℂ] (n → ℂ) :=
    { toFun := fun x ↦ R *ᵥ fun i ↦ conj (x i)
      map_add' := fun x y ↦ by
        rw [← mulVec_add]
        congr 1
        ext i
        simp
      map_smul' := fun c x ↦ by
        rw [← mulVec_smul]
        congr 1
        ext i
        simp }
  have hΘ : ∀ x, Θ x = R *ᵥ fun i ↦ conj (x i) := fun x ↦ rfl
  have h := exists_det_eq_ofReal _ le_rfl (Θ := Θ) (A := A.mulVecLin)
    (fun x ↦ by
      rw [hΘ, hΘ, hc, mulVec_mulVec, hR]
      simp [neg_mulVec])
    (fun x ↦ by
      rw [hΘ, hΘ, mulVecLin_apply, mulVecLin_apply, hc, mulVec_mulVec, mulVec_mulVec, hA])
  rwa [Matrix.det_mulVecLin] at h

/-! ### The matrices of flavour -/

/-- The index of the four components with `Γ⁷ = 1`. -/
abbrev Flavour : Type := Fin 2 × Fin 2

/-- The five matrices `g_j`: `Γ^j = g_j ⊗ σ₁` for `j = 1, …, 5` and `Γ⁶ = 1 ⊗ σ₂` in the
representation of the source, `Γ^a = C⁻¹ T^a`. -/
def gammaFive : Fin 5 → Matrix Flavour Flavour ℂ
  | 0 => SpinCover.pauli 0 ⊗ₖ (SpinCover.pauli 0)
  | 1 => SpinCover.pauli 1 ⊗ₖ (SpinCover.pauli 0)
  | 2 => SpinCover.pauli 2 ⊗ₖ (SpinCover.pauli 0)
  | 3 => 1 ⊗ₖ (SpinCover.pauli 1)
  | 4 => 1 ⊗ₖ (SpinCover.pauli 2)

/-- The combination `c - i ∑_j t_j g_j`. -/
def spinor (c : ℝ) (t : Fin 5 → ℝ) : Matrix Flavour Flavour ℂ :=
  (c : ℂ) • 1 - Complex.I • ∑ j, (t j : ℂ) • gammaFive j

/-- The matrices `Γ^1, …, Γ^6` of the source on eight components, the last index being `Γ⁷`. -/
def gammaSix : Fin 6 → Matrix (Flavour × Fin 2) (Flavour × Fin 2) ℂ :=
  Fin.snoc (fun j ↦ gammaFive j ⊗ₖ (SpinCover.pauli 0)) (1 ⊗ₖ (SpinCover.pauli 1))

/-- **The block of `i Γ⁶ Γ^a E^a` on the components with `Γ⁷ = 1`** is
`i (E⁶ - i ∑_j E^j g_j)`. -/
theorem gammaSix_block (E : Fin 6 → ℝ) :
    ((Complex.I • (gammaSix (Fin.last 5) * ∑ a, (E a : ℂ) • gammaSix a)).submatrix
      (fun f : Flavour ↦ (f, (0 : Fin 2))) fun f ↦ (f, 0)) =
      Complex.I • spinor (E (Fin.last 5)) fun j ↦ E j.castSucc := by
  have h1 : ∀ j, (gammaSix (Fin.last 5) * gammaSix (Fin.castSucc j)).submatrix
      (fun f : Flavour ↦ (f, (0 : Fin 2))) (fun f ↦ (f, 0)) = -Complex.I • gammaFive j :=
    fun j ↦ by
      simp only [gammaSix, Fin.snoc_last, Fin.snoc_castSucc]
      rw [← mul_kronecker_mul, Matrix.one_mul]
      ext f f'
      simp [SpinCover.pauli_zero, SpinCover.pauli_one, mul_comm]
  have h2 : (gammaSix (Fin.last 5) * gammaSix (Fin.last 5)).submatrix
      (fun f : Flavour ↦ (f, (0 : Fin 2))) (fun f ↦ (f, 0)) = 1 := by
    simp only [gammaSix, Fin.snoc_last]
    rw [← mul_kronecker_mul, Matrix.one_mul]
    ext f f'
    simp [SpinCover.pauli_one, Matrix.one_apply]
  rw [Fin.sum_univ_castSucc, Matrix.mul_add, Finset.mul_sum, spinor, ← h2]
  have h3 : ∀ j : Fin 5,
      (gammaSix (Fin.last 5) * (E j.castSucc : ℂ) • gammaSix j.castSucc).submatrix
      (fun f : Flavour ↦ (f, (0 : Fin 2))) (fun f ↦ (f, 0)) =
      -Complex.I • ((E j.castSucc : ℂ) • gammaFive j) := fun j ↦ by
    rw [mul_smul_comm, submatrix_smul, Pi.smul_apply, Pi.smul_apply, h1, smul_comm]
  have h4 :
      (∑ j : Fin 5, gammaSix (Fin.last 5) * (E j.castSucc : ℂ) • gammaSix j.castSucc).submatrix
      (fun f : Flavour ↦ (f, (0 : Fin 2))) (fun f ↦ (f, 0)) =
      ∑ j : Fin 5, -Complex.I • ((E j.castSucc : ℂ) • gammaFive j) := by
    rw [← Finset.sum_congr rfl fun j _ ↦ h3 j]
    ext f f'
    simp [Matrix.sum_apply]
  rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_add, Pi.add_apply, Pi.add_apply, h4,
    ← Finset.smul_sum, mul_smul_comm, submatrix_smul, Pi.smul_apply, Pi.smul_apply]
  module

/-! ### The Clifford relations -/

theorem spinor_apply (c : ℝ) (t : Fin 5 → ℝ) : spinor c t =
    (c : ℂ) • 1 - Complex.I • ((t 0 : ℂ) • (SpinCover.pauli 0 ⊗ₖ (SpinCover.pauli 0))
        + (t 1 : ℂ) • (SpinCover.pauli 1 ⊗ₖ (SpinCover.pauli 0)) +
      (t 2 : ℂ) • (SpinCover.pauli 2 ⊗ₖ (SpinCover.pauli 0))
          + (t 3 : ℂ) • (1 ⊗ₖ (SpinCover.pauli 1)) +
        (t 4 : ℂ) • (1 ⊗ₖ (SpinCover.pauli 2))) := by
  rw [spinor, Fin.sum_univ_five]
  rfl

theorem spinor_mul (c c' : ℝ) (t t' : Fin 5 → ℝ) (r : ℝ) (ht : t' = r • t) :
    spinor c t * spinor c' t' =
      spinor (c * c' - r * ∑ j, t j ^ 2) (fun j ↦ (c * r + c') * t j) := by
  subst ht
  rw [spinor_apply, spinor_apply, spinor_apply, Fin.sum_univ_five]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, SpinCover.pauli_zero, SpinCover.pauli_one,
        SpinCover.pauli_two, Matrix.one_apply] <;>
    ring_nf <;> simp only [Complex.I_sq, Complex.I_pow_four] <;> ring

theorem spinor_conjTranspose (c : ℝ) (t : Fin 5 → ℝ) : (spinor c t)ᴴ = spinor c (-t) := by
  rw [spinor_apply, spinor_apply]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [SpinCover.pauli_zero, SpinCover.pauli_one, SpinCover.pauli_two] <;> ring

theorem det_spinor (c : ℝ) (t : Fin 5 → ℝ) (h : c ^ 2 + ∑ j, t j ^ 2 = 1) :
    (spinor c t).det = 1 := by
  have h' : (c : ℂ) ^ 2 + ((t 0 : ℂ) ^ 2 + (t 1 : ℂ) ^ 2 + (t 2 : ℂ) ^ 2 + (t 3 : ℂ) ^ 2 +
      (t 4 : ℂ) ^ 2) = 1 := by
    rw [Fin.sum_univ_five] at h
    exact_mod_cast h
  have h2 : (spinor c t).submatrix finProdFinEquiv.symm finProdFinEquiv.symm =
      !![c - Complex.I * t 4, -(Complex.I * (t 2 - Complex.I * t 3)), 0,
          -(Complex.I * (t 0 - Complex.I * t 1));
        -(Complex.I * (t 2 + Complex.I * t 3)), c + Complex.I * t 4,
          -(Complex.I * (t 0 - Complex.I * t 1)), 0;
        0, -(Complex.I * (t 0 + Complex.I * t 1)), c - Complex.I * t 4,
          Complex.I * (t 2 + Complex.I * t 3);
        -(Complex.I * (t 0 + Complex.I * t 1)), 0, Complex.I * (t 2 - Complex.I * t 3),
          c + Complex.I * t 4] := by
    rw [spinor_apply]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [finProdFinEquiv, Fin.divNat, Fin.modNat, SpinCover.pauli_zero, SpinCover.pauli_one,
          SpinCover.pauli_two] <;>
      ring
  rw [← det_submatrix_equiv_self finProdFinEquiv.symm, h2]
  simp only [det_succ_row_zero, Fin.sum_univ_succ, det_unique]
  simp [Fin.succAbove, Matrix.submatrix]
  ring_nf
  have h6 : Complex.I ^ 6 = -1 := by
    rw [show 6 = 4 + 2 from rfl, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul]
  have h8 : Complex.I ^ 8 = 1 := by
    rw [show 8 = 4 + 4 from rfl, pow_add, Complex.I_pow_four, one_mul]
  simp only [Complex.I_sq, Complex.I_pow_four, h6, h8]
  linear_combination ((c : ℂ) ^ 2 + ((t 0 : ℂ) ^ 2 + (t 1 : ℂ) ^ 2 + (t 2 : ℂ) ^ 2 +
    (t 3 : ℂ) ^ 2 + (t 4 : ℂ) ^ 2) + 1) * h'

/-- The charge conjugation `σ₂ ⊗ σ₃` of flavour. -/
def flavourConj : Matrix Flavour Flavour ℂ :=
  SpinCover.pauli 1 ⊗ₖ (SpinCover.pauli 2)

theorem flavourConj_mul_map (c : ℝ) (t : Fin 5 → ℝ) :
    flavourConj * (spinor c t).map conj = (spinor c t)ᴴ * flavourConj := by
  rw [spinor_conjTranspose, spinor_apply, spinor_apply, flavourConj]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, SpinCover.pauli_zero, SpinCover.pauli_one,
        SpinCover.pauli_two, Matrix.one_apply] <;>
    ring

theorem flavourConj_mul_conj : flavourConj * flavourConj.map conj = -1 := by
  rw [flavourConj]
  ext ⟨a, b⟩ ⟨a', b'⟩
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, SpinCover.pauli_one, SpinCover.pauli_two]

/-- **The square root**: every unit vector of `ℝ⁶` gives a square of a matrix of the same kind. -/
theorem exists_spinor_sq (E : Fin 6 → ℝ) (hE : ∑ a, E a ^ 2 = 1) :
    ∃ (c : ℝ) (t : Fin 5 → ℝ), c ^ 2 + ∑ j, t j ^ 2 = 1 ∧
      spinor (E (Fin.last 5)) (fun j ↦ E j.castSucc) = spinor c t * spinor c t := by
  rw [Fin.sum_univ_castSucc] at hE
  by_cases h : E (Fin.last 5) = -1
  · have h0 : ∑ j : Fin 5, E j.castSucc ^ 2 = 0 := by rw [h] at hE; linarith
    have h1 : ∀ j : Fin 5, E j.castSucc = 0 := fun j ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (E (Fin.castSucc j))).1 h0 j
        (Finset.mem_univ j)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    refine ⟨0, Pi.single 0 1, by simp [Fin.sum_univ_five], ?_⟩
    rw [spinor_mul 0 0 _ _ 1 (one_smul _ _).symm, h]
    congr 1
    · simp [Fin.sum_univ_five]
    · funext j
      simp [h1]
  · have h1 : 0 < 1 + E (Fin.last 5) := by
      have h2 : E (Fin.last 5) ^ 2 ≤ 1 := by
        have : 0 ≤ ∑ j : Fin 5, E j.castSucc ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
        linarith
      have h3 : -1 ≤ E (Fin.last 5) := (abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by
        nlinarith))).1
      rcases h3.lt_or_eq with h4 | h4
      · linarith
      · exact absurd h4.symm h
    have hc : √((1 + E (Fin.last 5)) / 2) ^ 2 = (1 + E (Fin.last 5)) / 2 :=
      Real.sq_sqrt (by positivity)
    have hc0 : √((1 + E (Fin.last 5)) / 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    generalize √((1 + E (Fin.last 5)) / 2) = c at hc hc0
    have hs : ∑ j : Fin 5, (E j.castSucc / (2 * c)) ^ 2 = (1 - E (Fin.last 5)) / 2 := by
      have h5 : ∑ j : Fin 5, E j.castSucc ^ 2 = 1 - E (Fin.last 5) ^ 2 := by linarith
      simp only [div_pow, ← Finset.sum_div, h5, mul_pow, hc]
      field_simp
      ring
    refine ⟨c, fun j ↦ E j.castSucc / (2 * c), by rw [hc, hs]; ring, ?_⟩
    rw [spinor_mul c c _ _ 1 (one_smul _ _).symm, hs]
    congr 1
    · linear_combination -hc
    · funext j
      field_simp
      ring

/-! ### The determinant -/

variable {S m : Type*} [Fintype S] [DecidableEq S] [Fintype m] [DecidableEq m]

/-- **The matrix `u† i Γ⁶ Γ^a E^a u`** for a matrix `u` whose columns are wave functions with a site
and a spin index, in the components with `Γ⁷ = 1`, for the spin field `E`. Source:
`first-matrix` and the formulas after it. -/
def vectorSpinMatrix (u : Matrix (S × Fin 2) m ℂ) (E : S → Fin 6 → ℝ) :
    Matrix (Flavour × m) (Flavour × m) ℂ :=
  ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)ᴴ *
    blockDiagonal (fun y : S × Fin 2 ↦
      Complex.I • spinor (E y.1 (Fin.last 5)) fun j ↦ E y.1 j.castSucc) *
        ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)

/-- The spin matrix `σ₁` at every site. -/
def spinFlip (S : Type*) [DecidableEq S] : Matrix (S × Fin 2) (S × Fin 2) ℂ :=
  (1 : Matrix S S ℂ) ⊗ₖ (SpinCover.pauli 0)

omit [Fintype S] in
theorem spinFlip_apply (y y' : S × Fin 2) :
    spinFlip S y y' = if y.1 = y'.1 then SpinCover.pauli 0 y.2 y'.2 else 0 := by
  rw [spinFlip, kroneckerMap_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype S] in
theorem spinFlip_map : (spinFlip S).map conj = spinFlip S := by
  ext y y'
  rw [Matrix.map_apply, spinFlip_apply]
  split_ifs
  · generalize y.2 = a
    generalize y'.2 = b
    fin_cases a <;> fin_cases b <;> simp [SpinCover.pauli_zero]
  · simp

theorem spinFlip_mul_self : spinFlip S * spinFlip S = 1 := by
  rw [spinFlip, ← mul_kronecker_mul, Matrix.one_mul]
  have : SpinCover.pauli 0 * SpinCover.pauli 0 = 1 := SpinCover.pauli_mul_eq 0 0
  rw [this, one_kronecker_one]

/-- The compression of the square of a matrix `W` of determinant `1` with `W W† = 1`. -/
theorem det_compress_sq {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {v : Matrix n k ℂ} {W : Matrix n n ℂ} (hv : vᴴ * v = 1) (hW : W * Wᴴ = 1) (hdet : W.det = 1) :
    (vᴴ * (W * W) * v).det = ((1 - v * vᴴ) * Wᴴ + v * vᴴ * W).det := by
  have h1 : vᴴ * (W * W) * v = 1 + vᴴ * (W * W - 1) * v := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hv]
    abel
  have h2 : (1 - v * vᴴ) * Wᴴ + v * vᴴ * W = (1 + v * (vᴴ * (W * W - 1))) * Wᴴ := by
    have h3 : v * (vᴴ * (W * W - 1)) = v * vᴴ * (W * W) - v * vᴴ := by
      rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one]
    have h4 : v * vᴴ * (W * W) * Wᴴ = v * vᴴ * W := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc W, hW, Matrix.mul_one]
    rw [h3, Matrix.add_mul, Matrix.sub_mul, Matrix.sub_mul, h4]
    abel
  rw [h1, h2, det_mul, det_conjTranspose, hdet, star_one, mul_one, det_one_add_mul_comm]

/-- The determinant of the interpolation between `W` and `W†` by a projection, for an antilinear
map of square `-1` that exchanges `P` and `1 - P`, and `W` and `W†`. -/
theorem exists_det_interpolate_eq_ofReal {n : Type*} [Fintype n] [DecidableEq n]
    {R P W W' : Matrix n n ℂ} (hR : R * R.map conj = -1) (hP : R * P.map conj = (1 - P) * R)
    (hW : R * W.map conj = W' * R) (hW' : R * W'.map conj = W * R) :
    ∃ r : ℝ, 0 ≤ r ∧ ((1 - P) * W' + P * W).det = r := by
  refine exists_det_eq_ofReal_of_conj hR ?_
  have h1 : ((1 - P) * W' + P * W).map conj =
      W'.map conj - P.map conj * W'.map conj + P.map conj * W.map conj := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.map_add _ (map_add _), Matrix.map_sub _ (map_sub _),
      Matrix.map_mul, Matrix.map_mul]
  rw [h1, Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, hW',
    Matrix.mul_assoc, Matrix.mul_assoc, hW, hW', Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  simp only [Matrix.sub_mul, Matrix.one_mul]
  abel

/-- **The determinant of the mirror fermions in an `SO(6)` vector spin field is nonnegative.** The
columns of `u` are orthonormal and span the range of a projection `P = u u†` with the charge
conjugation `σ₁ conj P = (1 - P) σ₁`. The spin field `E` is arbitrary with `|E(x)| = 1`. The source
argues for this with an assumption on the zeros of the determinant, arXiv:1710.11101v4,
`mirrorGWF2-replace3.tex`, lines 3415–3520. -/
theorem exists_det_vectorSpin_eq_ofReal {u : Matrix (S × Fin 2) m ℂ} (hu : uᴴ * u = 1)
    (hP : spinFlip S * (u * uᴴ).map conj = (1 - u * uᴴ) * spinFlip S) {E : S → Fin 6 → ℝ}
    (hE : ∀ x, ∑ a, E x a ^ 2 = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ (vectorSpinMatrix u E).det = r := by
  choose c t hct hsq using fun x ↦ exists_spinor_sq (E x) (hE x)
  let w : S × Fin 2 → Matrix Flavour Flavour ℂ := fun y ↦ spinor (c y.1) (t y.1)
  have hww : ∀ y, w y * (w y)ᴴ = 1 := fun y ↦ by
    simp only [w]
    rw [spinor_conjTranspose, spinor_mul _ _ _ _ (-1) (by simp), spinor]
    have h1 : c y.1 * c y.1 - -1 * ∑ j, t y.1 j ^ 2 = 1 := by linarith [hct y.1]
    have h2 : ∀ j, (c y.1 * -1 + c y.1) * t y.1 j = 0 := fun j ↦ by ring
    simp only [h1, h2]
    simp
  have hvv : ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)ᴴ *
      ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul, hu,
      one_kronecker_one]
  have hvP : ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u) * ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)ᴴ =
      (1 : Matrix Flavour Flavour ℂ) ⊗ₖ (u * uᴴ) := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
  have hWW : blockDiagonal w * (blockDiagonal w)ᴴ = 1 := by
    rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg blockDiagonal (funext hww)
  have hdet : (blockDiagonal w).det = 1 := by
    rw [det_blockDiagonal]
    exact Finset.prod_eq_one fun y _ ↦ det_spinor _ _ (hct y.1)
  have h1 : (vectorSpinMatrix u E).det =
      (((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)ᴴ * (blockDiagonal w * blockDiagonal w) *
        ((1 : Matrix Flavour Flavour ℂ) ⊗ₖ u)).det := by
    have e1 : blockDiagonal (fun y : S × Fin 2 ↦
        Complex.I • spinor (E y.1 (Fin.last 5)) fun j ↦ E y.1 j.castSucc) =
        Complex.I • (blockDiagonal w * blockDiagonal w) := by
      rw [← blockDiagonal_mul, ← blockDiagonal_smul]
      exact congrArg blockDiagonal (funext fun y ↦ congrArg (Complex.I • ·) (hsq y.1))
    rw [vectorSpinMatrix, e1, Matrix.mul_smul, Matrix.smul_mul, det_smul]
    have e2 : Fintype.card (Flavour × m) = 4 * Fintype.card m := by simp
    rw [e2, pow_mul, Complex.I_pow_four, one_pow, one_mul]
  rw [h1, det_compress_sq hvv hWW hdet, hvP]
  -- the charge conjugation
  have hmap : ∀ (A : Matrix Flavour Flavour ℂ) (B : Matrix (S × Fin 2) (S × Fin 2) ℂ),
      (A ⊗ₖ B).map conj = A.map conj ⊗ₖ B.map conj := fun A B ↦ by
    ext i j
    simp [kroneckerMap_apply]
  have hone : (1 : Matrix Flavour Flavour ℂ).map conj = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  have hsand : ∀ d d' : S → Matrix Flavour Flavour ℂ,
      (∀ x, flavourConj * (d x).map conj = d' x * flavourConj) →
      (flavourConj ⊗ₖ spinFlip S) * (blockDiagonal fun y : S × Fin 2 ↦ d y.1).map conj =
        (blockDiagonal fun y : S × Fin 2 ↦ d' y.1) * (flavourConj ⊗ₖ spinFlip S) := by
    intro d d' hd
    ext ⟨f, y⟩ ⟨f', y'⟩
    have e := congrFun (congrFun (hd y.1) f) f'
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    have hL : ((flavourConj ⊗ₖ spinFlip S) *
        (blockDiagonal fun y : S × Fin 2 ↦ d y.1).map conj) (f, y) (f', y') =
        ∑ g, flavourConj f g * spinFlip S y y' * conj (d y'.1 g f') := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_eq_single y' (fun z _ hz ↦ by
        rw [Matrix.map_apply, blockDiagonal_apply_ne _ _ _ hz, map_zero, mul_zero]) (by simp),
        Matrix.map_apply, blockDiagonal_apply_eq, kroneckerMap_apply]
    have hR : ((blockDiagonal fun y : S × Fin 2 ↦ d' y.1) *
        (flavourConj ⊗ₖ spinFlip S)) (f, y) (f', y') =
        ∑ g, d' y.1 f g * (flavourConj g f' * spinFlip S y y') := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.sum_eq_single y (fun z _ hz ↦ by
        rw [blockDiagonal_apply_ne _ _ _ hz.symm, zero_mul]) (by simp),
        blockDiagonal_apply_eq, kroneckerMap_apply]
    rw [hL, hR]
    by_cases hy : y.1 = y'.1
    · rw [← hy]
      calc _ = (∑ g, flavourConj f g * (d y.1).map conj g f') * spinFlip S y y' := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun g _ ↦ by rw [Matrix.map_apply]; ring
        _ = _ := by
            rw [e, Finset.sum_mul]
            exact Finset.sum_congr rfl fun g _ ↦ by ring
    · simp [spinFlip_apply, hy]
  refine exists_det_interpolate_eq_ofReal (R := flavourConj ⊗ₖ spinFlip S) ?_ ?_ ?_ ?_
  · rw [hmap, ← mul_kronecker_mul, spinFlip_map, spinFlip_mul_self, flavourConj_mul_conj]
    rw [← one_kronecker_one (m := Flavour) (n := S × Fin 2), ← neg_one_smul ℂ, smul_kronecker,
      neg_one_smul]
  · rw [hmap, hone, ← mul_kronecker_mul, hP, Matrix.mul_one]
    have : (1 : Matrix (Flavour × (S × Fin 2)) (Flavour × (S × Fin 2)) ℂ) - 1 ⊗ₖ (u * uᴴ) =
        1 ⊗ₖ (1 - u * uᴴ) := by
      rw [← one_kronecker_one (m := Flavour) (n := S × Fin 2)]
      ext i j
      simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]
    rw [this, ← mul_kronecker_mul, Matrix.one_mul]
  · rw [blockDiagonal_conjTranspose]
    exact hsand (fun x ↦ spinor (c x) (t x)) (fun x ↦ (spinor (c x) (t x))ᴴ) fun x ↦ by
      rw [flavourConj_mul_map]
  · rw [blockDiagonal_conjTranspose]
    exact hsand (fun x ↦ (spinor (c x) (t x))ᴴ) (fun x ↦ spinor (c x) (t x)) fun x ↦ by
      rw [spinor_conjTranspose, flavourConj_mul_map, spinor_conjTranspose]
      simp

end MirrorFermion

end LGT

end
