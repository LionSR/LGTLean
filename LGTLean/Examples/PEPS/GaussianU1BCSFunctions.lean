/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.GaussianU1Momentum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The functions `α` and `β` of the globally invariant `U(1)` state

For the matrix `T(t, y, z)` of the source the functions `α = det N` and `β = u adj(N(-k)) uᵀ` of
`LGTLean.Examples.PEPS.GaussianU1Momentum` are the trigonometric polynomials printed in the source,
for all complex `t, y, z` and every momentum of every torus:

* `LGT.FermionicPEPS.StaggeredU1.alpha_translationForm` and
  `LGT.FermionicPEPS.StaggeredU1.beta_translationForm` are Statement `th:BCScoeff`;
* `LGT.FermionicPEPS.StaggeredU1.alphaUnpaired_translationForm` is the amplitude `α̃` of the four
  unpaired momenta;
* `LGT.FermionicPEPS.StaggeredU1.projectedState_translationForm` is the BCS form of the state;
* `LGT.FermionicPEPS.StaggeredU1.bcsAlphaFun_eq` writes `α` as a difference of two squares, and
  `LGT.FermionicPEPS.StaggeredU1.bcsBetaFun_eq` writes `β` with one function `b` of the two cosines.

The proof does not expand `β` as a polynomial in all variables: the sixteen terms of the quadratic
form are grouped by the powers `1, η_p, η_p², η_p³` of `η_p = e^{iπ/4}` into six combinations of
minors, each of which is a short polynomial.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837 (`Papers/1507.08837/U1PEPS.tex`), lines
989–1045 and 1093–1139.
-/

open Matrix

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace StaggeredU1

open FermionFock

/-! ### Quadratic forms of the adjugate of a `4 × 4` matrix -/

/-- The minor of `N` without the row `i` and the column `j`, as a polynomial in the entries. -/
def minorFour (N : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) : ℂ :=
  (N.submatrix i.succAbove j.succAbove).det

theorem dotProduct_adjugate_mulVec_four (N : Matrix (Fin 4) (Fin 4) ℂ) (v : Fin 4 → ℂ) :
    v ⬝ᵥ N.adjugate *ᵥ v =
      ∑ i : Fin 4, ∑ j : Fin 4, (-1) ^ ((i : ℕ) + (j : ℕ)) * v i * v j * minorFour N j i := by
  simp only [dotProduct, mulVec, Finset.mul_sum, adjugate_fin_succ_eq_det_submatrix, minorFour]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    ring

/-- The matrix `N` at the momentum with `χ(e₁) = e`, `χ(e₂) = f` for the matrix `T` of Statement
`lemma:rot`. -/
def rotMomentum (e e' f f' x y z w : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-e * x * y + e' * x * y - f * w * z + f' * w * z,
      -e * y ^ 2 + e' * (1 - x ^ 2) - f * w ^ 2 - f' * z ^ 2,
      -e * y * z + e' * w * x - f * w * y - f' * x * z,
      -e * w * y - e' * x * z + f * w * x - f' * y * z;
    e * (x ^ 2 - 1) + e' * y ^ 2 + f * z ^ 2 + f' * w ^ 2,
      e * x * y - e' * x * y + f * w * z - f' * w * z,
      e * x * z + e' * w * y + f * y * z - f' * w * x,
      e * w * x - e' * y * z - f * x * z - f' * w * y;
    -e * w * x + e' * y * z + f * x * z + f' * w * y,
      -e * w * y - e' * x * z + f * w * x - f' * y * z,
      -e * w * z + e' * w * z + f * x * y - f' * x * y,
      -e * w ^ 2 - e' * z ^ 2 + f * (1 - x ^ 2) - f' * y ^ 2;
    e * x * z + e' * w * y + f * y * z - f' * w * x,
      e * y * z - e' * w * x + f * w * y + f' * x * z,
      e * z ^ 2 + e' * w ^ 2 + f * y ^ 2 + f' * (x ^ 2 - 1),
      e * w * z - e' * w * z - f * x * y + f' * x * y]

variable {L : ℕ}

theorem virtualMomentum_rotForm (ηp t x y z w : ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    virtualMomentum (U1.rotForm ηp 1 1 t x y z w) χ =
      rotMomentum (χ (1, 0)) (χ (-1, 0)) (χ (0, 1)) (χ (0, -1)) x y z w := by
  have h : virtualBlock (U1.rotForm ηp 1 1 t x y z w) =
      !![x, y, z, w; -y, x, -w, z; -w, z, x, y; -z, -w, -y, x] := by
    rw [U1.rotForm_one_one]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [virtualMomentum, h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bondMomentum, rotMomentum, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

/-! ### The three-parameter family -/

section Minors

variable {e f : ℂ} (he : e ≠ 0) (hf : f ≠ 0) (y z : ℂ)

/-- The factor `y⁴ - 4y²z² + 2y² + 4z⁴ + 1`. -/
private def dd (y z : ℂ) : ℂ := y ^ 4 - 4 * y ^ 2 * z ^ 2 + 2 * y ^ 2 + 4 * z ^ 4 + 1

/-- The factor `y² - 2z² + 1`. -/
private def gg (y z : ℂ) : ℂ := y ^ 2 - 2 * z ^ 2 + 1

include he hf

private theorem det_three :
    (rotMomentum e e⁻¹ f f⁻¹ 0 y z z).det =
      (dd y z + 4 * (y ^ 2 - z ^ 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2)) ^ 2 -
        (2 * y * (1 + y ^ 2 - 2 * z ^ 2) * ((e + e⁻¹) / 2 + (f + f⁻¹) / 2)) ^ 2 := by
  rw [det_four]
  simp only [rotMomentum, dd, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val]
  field_simp
  ring

local notation "μ" => minorFour (rotMomentum e e⁻¹ f f⁻¹ 0 y z z)

private theorem minors_one :
    μ 0 0 - μ 1 1 =
      -16 * z ^ 2 * (y ^ 2 - z ^ 2) * ((f⁻¹ - f) / 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) -
        4 * z ^ 2 * dd y z * ((f⁻¹ - f) / 2) := by
  simp [rotMomentum, dd, minorFour, det_fin_three, Fin.succAbove, Fin.lt_def]
  field_simp
  ring

private theorem minors_i :
    -μ 1 0 - μ 0 1 =
      -8 * z ^ 2 * (y ^ 2 - 1) * ((e⁻¹ - e) / 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) +
        8 * y ^ 2 * gg y z * ((e⁻¹ - e) / 2) * ((f + f⁻¹) / 2) ^ 2 -
        2 * (y ^ 2 + 1) * dd y z * ((e⁻¹ - e) / 2) := by
  simp [rotMomentum, dd, gg, minorFour, det_fin_three, Fin.succAbove, Fin.lt_def]
  field_simp
  ring

private theorem minors_eta_sq :
    μ 2 2 - μ 3 3 =
      -16 * z ^ 2 * (y ^ 2 - z ^ 2) * ((e⁻¹ - e) / 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) -
        4 * z ^ 2 * dd y z * ((e⁻¹ - e) / 2) := by
  simp [rotMomentum, dd, minorFour, det_fin_three, Fin.succAbove, Fin.lt_def]
  field_simp
  ring

private theorem minors_i_eta_sq :
    -μ 3 2 - μ 2 3 =
      8 * z ^ 2 * (y ^ 2 - 1) * ((f⁻¹ - f) / 2) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) -
        8 * y ^ 2 * gg y z * ((f⁻¹ - f) / 2) * ((e + e⁻¹) / 2) ^ 2 +
        2 * (y ^ 2 + 1) * dd y z * ((f⁻¹ - f) / 2) := by
  simp [rotMomentum, dd, gg, minorFour, det_fin_three, Fin.succAbove, Fin.lt_def]
  field_simp
  ring

private theorem minors_eta :
    μ 2 0 + μ 0 2 - μ 3 1 - μ 1 3 =
      ((e⁻¹ - e) / 2) * (8 * y * z * (y ^ 2 - 1) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) +
          4 * y * z * dd y z - 8 * y * z * gg y z * ((f + f⁻¹) / 2) ^ 2) +
        ((f⁻¹ - f) / 2) * (8 * y * z * (y ^ 2 - 1) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) +
          4 * y * z * dd y z - 8 * y * z * gg y z * ((e + e⁻¹) / 2) ^ 2) := by
  simp [rotMomentum, dd, gg, minorFour, det_fin_three, Fin.succAbove, Fin.lt_def]
  field_simp
  ring

private theorem minors_i_eta :
    -μ 3 0 - μ 0 3 - μ 2 1 - μ 1 2 =
      ((e⁻¹ - e) / 2) * (8 * y * z * (y ^ 2 - 1) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) +
          4 * y * z * dd y z - 8 * y * z * gg y z * ((f + f⁻¹) / 2) ^ 2) -
        ((f⁻¹ - f) / 2) * (8 * y * z * (y ^ 2 - 1) * ((e + e⁻¹) / 2) * ((f + f⁻¹) / 2) +
          4 * y * z * dd y z - 8 * y * z * gg y z * ((e + e⁻¹) / 2) ^ 2) := by
  simp [rotMomentum, dd, gg, minorFour, det_fin_three, Fin.succAbove, Fin.lt_def]
  field_simp
  ring

end Minors

/-! ### The printed functions -/

/-- The coefficient `A₀`. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
def coeffA₀ (y z : ℂ) : ℂ :=
  (1 + y ^ 4) ^ 2 - 4 * y ^ 6 * z ^ 2 + 3 * (1 + 2 * y ^ 4) * z ^ 4 - 4 * y ^ 2 * z ^ 6 + z ^ 8

/-- The coefficient `A₁`. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
def coeffA₁ (y z : ℂ) : ℂ :=
  -2 * z ^ 2 * (1 + y ^ 4 + z ^ 4 - 2 * y ^ 2 * (1 + z ^ 2))

/-- The coefficient `A₂`. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
def coeffA₂ (y z : ℂ) : ℂ :=
  4 * y ^ 4 * z ^ 2 - 2 * y ^ 2 * (z ^ 4 + 1) + z ^ 4 - 2 * y ^ 6

/-- The coefficient `A₃`. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
def coeffA₃ (y z : ℂ) : ℂ :=
  1 / 2 * (z ^ 2 - 2 * y ^ 2) ^ 2

/-- The coefficient `B₁`. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
def coeffB₁ (y z : ℂ) : ℂ :=
  (1 + z ^ 2) * (1 + z ^ 4 - 2 * y * z ^ 3) + y ^ 2 * (1 + 2 * z ^ 2 - z ^ 4) +
    2 * z * y ^ 3 * (2 * z ^ 2 - 1) - y ^ 4 * (z ^ 2 - 1) + y ^ 5 * (y - 2 * z)

/-- The coefficient `B₂`. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
def coeffB₂ (y z : ℂ) : ℂ :=
  y * (z - y) * (1 + y ^ 2 - z ^ 2) +
    Complex.I / 2 * z * (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3)

/-- The coefficient printed `B*₂`, with `-i` in place of `i`; it is the complex conjugate of `B₂`
for real `y, z` only. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
def coeffB₂' (y z : ℂ) : ℂ :=
  y * (z - y) * (1 + y ^ 2 - z ^ 2) -
    Complex.I / 2 * z * (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3)

/-- **The function `α(k_x, k_y)` as printed.** Source: arXiv:1507.08837, `alpha`, lines
1000–1006. -/
def bcsAlphaFun (y z kx ky : ℂ) : ℂ :=
  coeffA₀ y z + coeffA₁ y z * (Complex.cos (kx + ky) + Complex.cos (kx - ky)) +
    coeffA₂ y z * (Complex.cos (2 * kx) + Complex.cos (2 * ky)) +
    coeffA₃ y z * (Complex.cos (2 * kx + 2 * ky) + Complex.cos (2 * kx - 2 * ky))

/-- **The function `β(k_x, k_y)` as printed.** Source: arXiv:1507.08837, `beta`, lines
1008–1012. -/
def bcsBetaFun (t y z kx ky : ℂ) : ℂ :=
  2 * t ^ 2 * coeffB₁ y z * (Complex.sin kx - Complex.I * Complex.sin ky) +
    2 * t ^ 2 * coeffB₂ y z *
      (Complex.sin (kx + 2 * ky) - Complex.I * Complex.sin (ky - 2 * kx)) -
    2 * t ^ 2 * coeffB₂' y z *
      (Complex.sin (2 * ky - kx) + Complex.I * Complex.sin (ky + 2 * kx))

/-- The function `b(a, b)`, `a = cos k_x`, `b = cos k_y`, with
`β(k) = 2t² (sin k_x b(cos k_x, cos k_y) - i sin k_y b(cos k_y, cos k_x))`. -/
def betaFactor (y z a b : ℂ) : ℂ :=
  coeffB₁ y z + 2 * (y * (z - y) * (1 + y ^ 2 - z ^ 2)) * (2 * b ^ 2 - 1) -
    2 * (z * (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3)) * a * b

/-- **`α` is a difference of two squares**: `α = M² - Λ²` with
`M = y⁴ - 2y²z² + 2y² + z⁴ + 1 + (4y² - 2z²) cos k_x cos k_y` and
`Λ = 2y(1 + y² - z²)(cos k_x + cos k_y)`. -/
theorem bcsAlphaFun_eq (y z kx ky : ℂ) :
    bcsAlphaFun y z kx ky =
      (y ^ 4 - 2 * y ^ 2 * z ^ 2 + 2 * y ^ 2 + z ^ 4 + 1 +
          (4 * y ^ 2 - 2 * z ^ 2) * Complex.cos kx * Complex.cos ky) ^ 2 -
        (2 * y * (1 + y ^ 2 - z ^ 2) * (Complex.cos kx + Complex.cos ky)) ^ 2 := by
  have h1 := Complex.sin_sq kx
  have h2 := Complex.sin_sq ky
  rw [bcsAlphaFun, Complex.cos_add, Complex.cos_sub, Complex.cos_add (2 * kx),
    Complex.cos_sub (2 * kx), Complex.cos_two_mul, Complex.cos_two_mul, coeffA₀, coeffA₁, coeffA₂,
    coeffA₃]
  ring

theorem bcsBetaFun_eq (t y z kx ky : ℂ) :
    bcsBetaFun t y z kx ky =
      2 * t ^ 2 * (Complex.sin kx * betaFactor y z (Complex.cos kx) (Complex.cos ky) -
        Complex.I * Complex.sin ky * betaFactor y z (Complex.cos ky) (Complex.cos kx)) := by
  have h1 := Complex.sin_sq kx
  have h2 := Complex.sin_sq ky
  rw [bcsBetaFun, Complex.sin_add, Complex.sin_sub, Complex.sin_add, Complex.sin_sub,
    Complex.cos_two_mul, Complex.cos_two_mul, Complex.sin_two_mul, Complex.sin_two_mul, coeffB₂,
    coeffB₂', betaFactor, betaFactor]
  linear_combination (2 * t ^ 2 * z * (-2 * y + 2 * y ^ 3 + z - 3 * y ^ 2 * z + z ^ 3) *
    2 * Complex.cos kx * Complex.cos ky * Complex.sin kx) * Complex.I_sq

/-- **The functions under the rotation `Λk = (-k_y, k_x)`**: `α(Λk) = α(k)` and `β(Λk) = -iβ(k)`.
Source: arXiv:1507.08837, `rotalphabeta`, lines 1013–1016. -/
theorem bcsAlphaFun_rotation (y z kx ky : ℂ) :
    bcsAlphaFun y z (-ky) kx = bcsAlphaFun y z kx ky := by
  rw [bcsAlphaFun_eq, bcsAlphaFun_eq, Complex.cos_neg]
  ring

theorem bcsBetaFun_rotation (t y z kx ky : ℂ) :
    bcsBetaFun t y z (-ky) kx = -Complex.I * bcsBetaFun t y z kx ky := by
  rw [bcsBetaFun_eq, bcsBetaFun_eq, Complex.cos_neg, Complex.sin_neg]
  linear_combination (-2 * t ^ 2 * Complex.sin ky *
    betaFactor y z (Complex.cos ky) (Complex.cos kx)) * Complex.I_sq

/-! ### The functions of the state -/

/-- `b` at `z = Z` with `Z² = 2z²`, split into its even and odd part in `Z`. -/
private theorem betaFactor_eq {y z Z : ℂ} (h : Z ^ 2 = 2 * z ^ 2) (a b : ℂ) :
    betaFactor y Z a b =
      12 * a * b * y ^ 2 * z ^ 2 - 8 * a * b * z ^ 4 - 4 * a * b * z ^ 2 -
          4 * y ^ 2 * gg y z * b ^ 2 + y ^ 6 - 2 * y ^ 4 * z ^ 2 + 3 * y ^ 4 - 4 * y ^ 2 * z ^ 4 +
          3 * y ^ 2 + 8 * z ^ 6 + 4 * z ^ 4 + 2 * z ^ 2 + 1 +
        Z * (4 * y * gg y z * b ^ 2 - 4 * a * b * y * (y ^ 2 - 1) - 2 * y * dd y z) := by
  rw [betaFactor, coeffB₁, gg, dd]
  linear_combination (Z ^ 4 - 2 * Z ^ 3 * y - 2 * Z ^ 2 * a * b - Z ^ 2 * y ^ 2 +
    2 * Z ^ 2 * z ^ 2 + Z ^ 2 -
    4 * Z * b ^ 2 * y + 4 * Z * y ^ 3 - 4 * Z * y * z ^ 2 + 6 * a * b * y ^ 2 - 4 * a * b * z ^ 2 -
    2 * a * b + 4 * b ^ 2 * y ^ 2 - y ^ 4 - 2 * y ^ 2 * z ^ 2 + 4 * z ^ 4 + 2 * z ^ 2 + 1) * h

private theorem quadraticForm_three {e f : ℂ} (he : e ≠ 0) (hf : f ≠ 0) (y z : ℂ) {ηp : ℂ}
    (hp : ηp ^ 4 = -1) :
    (![1, ηp ^ 2, ηp, ηp ^ 3] : Fin 4 → ℂ) ⬝ᵥ
        (rotMomentum e e⁻¹ f f⁻¹ 0 y z z).adjugate *ᵥ ![1, ηp ^ 2, ηp, ηp ^ 3] =
      -2 * (ηp ^ 2 * ((e⁻¹ - e) / 2) *
          betaFactor y ((ηp - ηp ^ 3) * z) ((e + e⁻¹) / 2) ((f + f⁻¹) / 2) +
        ((f⁻¹ - f) / 2) *
          betaFactor y ((ηp - ηp ^ 3) * z) ((f + f⁻¹) / 2) ((e + e⁻¹) / 2)) := by
  have hZ : ((ηp - ηp ^ 3) * z) ^ 2 = 2 * z ^ 2 := by
    linear_combination (ηp ^ 2 - 2) * z ^ 2 * hp
  have h1 := minors_one he hf y z
  have h2 := minors_i he hf y z
  have h3 := minors_eta_sq he hf y z
  have h4 := minors_i_eta_sq he hf y z
  have h5 := minors_eta he hf y z
  have h6 := minors_i_eta he hf y z
  rw [betaFactor_eq hZ, betaFactor_eq hZ, dotProduct_adjugate_mulVec_four]
  generalize rotMomentum e e⁻¹ f f⁻¹ 0 y z z = N at *
  generalize (e⁻¹ - e) / 2 = A at *
  generalize (f⁻¹ - f) / 2 = B at *
  generalize (e + e⁻¹) / 2 = a at *
  generalize (f + f⁻¹) / 2 = b at *
  simp only [Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val, Fin.val_zero, Fin.val_one,
    Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl]
  rw [dd, gg] at *
  linear_combination h1 + ηp ^ 2 * h2 + ηp ^ 2 * h3 + ηp ^ 4 * h4 + ηp * h5 + ηp ^ 3 * h6 +
    (minorFour N 1 1 + ηp ^ 2 * minorFour N 3 3 + ηp * (minorFour N 1 3 + minorFour N 3 1) +
      2 * (4 * A * a * b * ηp * y ^ 3 * z - 4 * A * a * b * ηp * y * z - 4 * A * b ^ 2 * ηp * y ^ 3
      * z + 8 * A * b ^ 2 * ηp * y * z ^ 3 - 4 * A * b ^ 2 * ηp * y * z + 2 * A * ηp * y ^ 5 *
      z - 8 * A * ηp * y ^ 3 * z ^ 3 + 4 * A * ηp * y ^ 3 * z + 8 * A * ηp * y * z ^ 5 + 2 * A
      * ηp * y * z - 4 * B * a ^ 2 * y ^ 4 + 8 * B * a ^ 2 * y ^ 2 * z ^ 2 - 4 * B * a ^ 2 * y
      ^ 2 + 4 * B * a * b * y ^ 2 * z ^ 2 - 4 * B * a * b * z ^ 2 + B * y ^ 6 - 4 * B * y ^ 4
      * z ^ 2 + 3 * B * y ^ 4 + 4 * B * y ^ 2 * z ^ 4 - 4 * B * y ^ 2 * z ^ 2 + 3 * B * y ^ 2
      + 4 * B * z ^ 4 + B)) * hp

/-! ### The matrix `T(t, y, z)` -/

theorem apply_neg_e₁ (χ : AddChar (ZMod L × ZMod L) ℂ) : χ (-1, 0) = (χ (1, 0))⁻¹ := by
  have h := apply_mul_apply_neg χ (1, 0)
  rw [Prod.neg_mk, neg_zero] at h
  exact eq_inv_of_mul_eq_one_right h

theorem apply_neg_e₂ (χ : AddChar (ZMod L × ZMod L) ℂ) : χ (0, -1) = (χ (0, 1))⁻¹ := by
  have h := apply_mul_apply_neg χ (0, 1)
  rw [Prod.neg_mk, neg_zero] at h
  exact eq_inv_of_mul_eq_one_right h

theorem virtualMomentum_translationForm (ηp t y z : ℂ) (χ : AddChar (ZMod L × ZMod L) ℂ) :
    virtualMomentum (U1.translationForm ηp t y z) χ =
      rotMomentum (χ (1, 0)) (χ (1, 0))⁻¹ (χ (0, 1)) (χ (0, 1))⁻¹ 0 y (z / (√2 : ℝ))
        (z / (√2 : ℝ)) := by
  have h : virtualBlock (U1.translationForm ηp t y z) =
      virtualBlock (U1.rotForm ηp 1 1 t 0 y (z / (√2 : ℝ)) (z / (√2 : ℝ))) := by
    rw [U1.rotForm_one_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [virtualBlock, U1.translationForm, neg_div]
  rw [← apply_neg_e₁, ← apply_neg_e₂, ← virtualMomentum_rotForm ηp t, virtualMomentum, h,
    virtualMomentum]

private theorem sqrt_two_sq : (((√2 : ℝ) : ℂ)) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- The square of `exp(iπ/4)` is `i`. -/
theorem exp_quarter_sq : Complex.exp (Real.pi / 4 * Complex.I) ^ 2 = Complex.I := by
  rw [← Complex.exp_natCast_mul]
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I]
  congr 1
  push_cast
  ring

/-- `η_p = e^{iπ/4}` satisfies `η_p⁴ = -1`. Source: arXiv:1507.08837, lines 212–216. -/
theorem exp_quarter_pow_four : Complex.exp (Real.pi / 4 * Complex.I) ^ 4 = -1 := by
  rw [show 4 = 2 * 2 from rfl, pow_mul, exp_quarter_sq, Complex.I_sq]

private theorem exp_quarter_sub :
    Complex.exp (Real.pi / 4 * Complex.I) - Complex.exp (Real.pi / 4 * Complex.I) ^ 3 =
      (√2 : ℝ) := by
  have h : Complex.exp (Real.pi / 4 * Complex.I) = (√2 : ℝ) / 2 * (1 + Complex.I) := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring
  rw [pow_succ, exp_quarter_sq, h]
  linear_combination -((√2 : ℝ) / 2 : ℂ) * Complex.I_sq

section Momentum

variable {χ : AddChar (ZMod L × ZMod L) ℂ} {kx ky : ℂ}
  (hx : χ (1, 0) = Complex.exp (kx * Complex.I))
  (hy : χ (0, 1) = Complex.exp (ky * Complex.I))

include hx hy in
/-- **The function `α` of the state `|ψ(T(t, y, z))⟩` is the printed one**, for all complex `y, z`.
Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines 999–1029. -/
theorem alpha_translationForm (ηp t y z : ℂ) :
    alpha (U1.translationForm ηp t y z) χ = bcsAlphaFun y z kx ky := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hz : (z / (√2 : ℝ)) ^ 2 = z ^ 2 / 2 := by rw [div_pow, sqrt_two_sq]
  have hz4 : (z / (√2 : ℝ)) ^ 4 = z ^ 4 / 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hz]
    ring
  rw [alpha, virtualMomentum_translationForm, hx, hy,
    det_three (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), bcsAlphaFun_eq, dd, hz, hz4,
    ← Complex.exp_neg, ← Complex.exp_neg, ← neg_mul, ← neg_mul, ← Complex.cos, ← Complex.cos]
  ring

include hx hy in
/-- **The function `β` of the state `|ψ(T(t, y, z))⟩` is the printed one**, for all complex
`t, y, z` and `η_p = e^{iπ/4}`. Source: arXiv:1507.08837, Statement `th:BCScoeff`, lines
999–1029. -/
theorem beta_translationForm (t y z : ℂ) :
    beta (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z) χ =
      bcsBetaFun t y z kx ky := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  set ηp := Complex.exp (Real.pi / 4 * Complex.I) with hη
  have h3 : U1.translationForm ηp t y z 0 = t • ![1, ηp ^ 2, ηp, ηp ^ 3] := by
    ext i
    fin_cases i <;> simp [U1.translationForm, mul_comm]
  have hx' : (-χ) (1, 0) = Complex.exp (-kx * Complex.I) := by
    rw [AddChar.neg_apply, Prod.neg_mk, neg_zero, apply_neg_e₁, hx, ← Complex.exp_neg, neg_mul]
  have hy' : (-χ) (0, 1) = Complex.exp (-ky * Complex.I) := by
    rw [AddChar.neg_apply, Prod.neg_mk, neg_zero, apply_neg_e₂, hy, ← Complex.exp_neg, neg_mul]
  have hs : ∀ k : ℂ, (Complex.exp (k * Complex.I) - Complex.exp (-k * Complex.I)) / 2 =
      Complex.I * Complex.sin k := fun k ↦ by
    rw [Complex.sin]
    linear_combination (-(Complex.exp (-k * Complex.I) - Complex.exp (k * Complex.I)) / 2) *
      Complex.I_sq
  have hc : ∀ k : ℂ, (Complex.exp (-k * Complex.I) + Complex.exp (k * Complex.I)) / 2 =
      Complex.cos k := fun k ↦ by rw [Complex.cos, add_comm]
  rw [beta, h3, mulVec_smul, smul_dotProduct, dotProduct_smul, virtualMomentum_translationForm, hx',
    hy', quadraticForm_three (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) _ _
      exp_quarter_pow_four, exp_quarter_sub, mul_div_cancel₀ _ h2, ← Complex.exp_neg,
    ← Complex.exp_neg, ← neg_mul, ← neg_mul, neg_neg, neg_neg, hs, hs, hc, hc, exp_quarter_sq,
    bcsBetaFun_eq, smul_eq_mul, smul_eq_mul]
  linear_combination (-2 * t ^ 2 * Complex.sin kx *
    betaFactor y z (Complex.cos kx) (Complex.cos ky)) * Complex.I_sq

end Momentum

/-- **The amplitude `α̃` of an unpaired momentum**:
`α̃(k₀) = (1 - (y+z)²)(1 - (y-z)²)` for `k₀ = (0,0), (π,π)` and `α̃(k₀) = (1 - y² + z²)²` for
`k₀ = (π,0), (0,π)`. Source: arXiv:1507.08837, `alphagpls1`, lines 1041–1046. -/
theorem alphaUnpaired_translationForm (ηp t y z : ℂ) {χ : AddChar (ZMod L × ZMod L) ℂ}
    (hχ : -χ = χ) :
    alphaUnpaired (U1.translationForm ηp t y z) χ =
      if χ (1, 0) = χ (0, 1) then (1 - (y + z) ^ 2) * (1 - (y - z) ^ 2)
      else (1 - y ^ 2 + z ^ 2) ^ 2 := by
  have h2 : ((√2 : ℝ) : ℂ) ≠ 0 := by simp
  have hz : z ^ 2 = 2 * (z / (√2 : ℝ)) ^ 2 := by
    rw [div_pow, sqrt_two_sq]
    ring
  have h1 : ∀ x, χ x = 1 ∨ χ x = -1 := fun x ↦ by
    have h := apply_mul_apply_neg χ x
    rw [← AddChar.neg_apply, hχ] at h
    exact mul_self_eq_one_iff.mp h
  have h : (1 : ℂ) ≠ -1 := by norm_num
  rw [alphaUnpaired, virtualMomentum_translationForm, pfaffianFour]
  generalize z / (√2 : ℝ) = w at *
  rcases h1 (1, 0) with h3 | h3 <;> rcases h1 (0, 1) with h4 | h4 <;>
    simp only [h3, h4, h, h.symm, ite_true, ite_false, inv_one, inv_neg, rotMomentum, of_apply,
      cons_val', cons_val_zero, cons_val_one, cons_val]
  · linear_combination (2 + 2 * y ^ 2 - z ^ 2 - 2 * w ^ 2) * hz
  · linear_combination (-2 + 2 * y ^ 2 - z ^ 2 - 2 * w ^ 2) * hz
  · linear_combination (-2 + 2 * y ^ 2 - z ^ 2 - 2 * w ^ 2) * hz
  · linear_combination (2 + 2 * y ^ 2 - z ^ 2 - 2 * w ^ 2) * hz

variable [NeZero L]

/-- Every momentum is `χ(x) = e^{i(k_x x₁ + k_y x₂)}` with real `k_x, k_y`. -/
theorem exists_momentum (χ : AddChar (ZMod L × ZMod L) ℂ) :
    ∃ kx ky : ℝ, χ (1, 0) = Complex.exp (kx * Complex.I) ∧
      χ (0, 1) = Complex.exp (ky * Complex.I) := by
  have h : ∀ x, ∃ k : ℝ, χ x = Complex.exp (k * Complex.I) := fun x ↦
    ⟨Complex.arg (χ x), by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (χ x), AddChar.norm_apply χ x,
        Complex.ofReal_one, one_mul]⟩
  obtain ⟨kx, hx⟩ := h (1, 0)
  obtain ⟨ky, hy⟩ := h (0, 1)
  exact ⟨kx, ky, hx, hy⟩

/-- **The globally invariant state is a state of BCS type with the printed functions**, for all
complex `t, y, z` on every even torus:
`|ψ(T)⟩ = ∏_{k₀} α̃(k₀) ∏_{k ∈ Q} (α(k) + β(k) ψ†_k ψ†_{-k}) |Ω⟩`. Source: arXiv:1507.08837,
`BCSnnormd` and Statements `th:BCScoeff` and `th:unpaired`, lines 962–1045. -/
theorem projectedState_translationForm (hL : 2 ∣ L) (t y z : ℂ)
    {Q : Finset (AddChar (ZMod L × ZMod L) ℂ)}
    (hQ : ∀ χ ∈ Q, -χ ∉ Q) (hQ' : ∀ χ, -χ ≠ χ → χ ∈ Q ∨ -χ ∈ Q)
    {kx ky : AddChar (ZMod L × ZMod L) ℂ → ℂ}
    (hx : ∀ χ, χ (1, 0) = Complex.exp (kx χ * Complex.I))
    (hy : ∀ χ, χ (0, 1) = Complex.exp (ky χ * Complex.I)) :
    (state (stagger hL)
        (U1.translationForm (Complex.exp (Real.pi / 4 * Complex.I)) t y z)).projectedState 1 =
      prodVec ((∏ χ : AddChar (ZMod L × ZMod L) ℂ with -χ = χ,
          if χ (1, 0) = χ (0, 1) then (1 - (y + z) ^ 2) * (1 - (y - z) ^ 2)
          else (1 - y ^ 2 + z ^ 2) ^ 2) •
        bcsState (momentumModes (matterModes L)) (- ·) (fun χ ↦ bcsAlphaFun y z (kx χ) (ky χ))
          (fun χ ↦ bcsBetaFun t y z (kx χ) (ky χ)) Q 1) 1 := by
  rw [projectedState_eq_bcsState (stagger_add_e₁ hL) (stagger_add_e₂ hL) _ hQ hQ',
    show alpha _ = fun χ ↦ bcsAlphaFun y z (kx χ) (ky χ) from
      funext fun χ ↦ alpha_translationForm (hx χ) (hy χ) _ t y z,
    show beta _ = fun χ ↦ bcsBetaFun t y z (kx χ) (ky χ) from
      funext fun χ ↦ beta_translationForm (hx χ) (hy χ) t y z]
  congr 3
  exact Finset.prod_congr rfl fun χ hχ ↦
    alphaUnpaired_translationForm _ t y z (Finset.mem_filter.mp hχ).2

/-! ### Two points of the phase diagram -/

/-- **The magic point** `y = 1`, `z = √2`: `α = 16` and `β = 16 (2 - √2) t² (sin k_x - i sin k_y)`.
Source: arXiv:1507.08837, lines 1093–1100. -/
theorem bcs_magicPoint (t kx ky : ℂ) :
    bcsAlphaFun 1 (√2 : ℝ) kx ky = 16 ∧
      bcsBetaFun t 1 (√2 : ℝ) kx ky =
        16 * (2 - (√2 : ℝ)) * t ^ 2 * (Complex.sin kx - Complex.I * Complex.sin ky) := by
  have h := sqrt_two_sq
  have h3 : (((√2 : ℝ) : ℂ)) ^ 3 = 2 * (√2 : ℝ) := by rw [pow_succ, h]
  have h4 : (((√2 : ℝ) : ℂ)) ^ 4 = 4 := by rw [show 4 = 2 * 2 from rfl, pow_mul, h]; norm_num
  have hb : ∀ a b : ℂ, betaFactor 1 (√2 : ℝ) a b = 8 * (2 - (√2 : ℝ)) := fun a b ↦ by
    simp only [betaFactor, coeffB₁, h, h3, h4]
    ring
  constructor
  · rw [bcsAlphaFun_eq, h, h4]
    ring
  · rw [bcsBetaFun_eq, hb, hb]
    ring

/-- **The trivial point** `y = z = 0`: `α = 1` and `β = 2t² (sin k_x - i sin k_y)`. Source:
arXiv:1507.08837, lines 1127–1138. -/
theorem bcs_trivialPoint (t kx ky : ℂ) :
    bcsAlphaFun 0 0 kx ky = 1 ∧
      bcsBetaFun t 0 0 kx ky = 2 * t ^ 2 * (Complex.sin kx - Complex.I * Complex.sin ky) := by
  constructor
  · rw [bcsAlphaFun_eq]
    ring
  · rw [bcsBetaFun_eq, betaFactor, betaFactor, coeffB₁]
    ring

end StaggeredU1

end FermionicPEPS

end LGT
