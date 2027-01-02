/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Five polynomial inequalities

The sum of the `N`-th powers of the Dirac determinants over the center of `SU(3)`, for `N = 1, …,
5`, is a polynomial `sumN A C T τ` in `A = 2 cosh(μ_c/T)`, `C = cosh(3 μ/T)`, `T = |tr P|²` and `τ
= Re (tr P)³`; see `LGTLean/Models/SubsetMethod/Positivity.lean`. This file shows that these polynomials
are positive for `A ≥ 2`, `C ≥ 1`, `0 ≤ T`, `-T (1 + T) / 2 ≤ τ` and `T² + 18 T - 27 ≤ 8 τ`
(`sum1_pos`, …, `sum5_pos`).

**Method.** Put `A = 2 + a` and `C = 1 + κ` and expand in `a`; every coefficient is nonnegative.
For `T ≥ 1` put `T = 1 + r` and let `v` be the excess of `τ` over the second bound. For `T ≤ 1`
put `r = 1 - T` and let `v` be the excess over the first bound. In both cases the polynomial
becomes a sum of monomials with positive coefficients. For `N = 5` one summand is instead a
quintic in `κ`, written with a square. The expansions were computed by a computer algebra program
and are checked by `ring`.
-/

namespace LGT.SubsetMethod

/-- The part of the determinant with triality zero. -/
def partX (A C T : ℝ) : ℝ := 2 * C + A * (A ^ 2 - 3 + T)

/-- The real part of `Y Z`, for the parts `Y` and `Z` of the determinant with triality one and two.
-/
def partQ (A C T τ : ℝ) : ℝ :=
  A ^ 4 * T - 3 * A ^ 2 * T + 2 * A ^ 2 * τ + C * (2 * A ^ 3 * T - 4 * A * T + 2 * A * τ) + T
  ^ 2 + 4 * T - 4 * τ

/-- The real part of `(Y Z)²`. -/
def partQsq (A C T τ : ℝ) : ℝ :=
  A ^ 8 * T ^ 2 - 6 * A ^ 6 * T ^ 2 + 4 * A ^ 6 * T * τ + 2 * A ^ 4 * T ^ 3 + 17 * A ^ 4 * T ^
  2 - 20 * A ^ 4 * T * τ + 4 * A ^ 4 * τ ^ 2 - 2 * A ^ 2 * T ^ 3 + 4 * A ^ 2 * T ^ 2 * τ - 24
  * A ^ 2 * T ^ 2 + 40 * A ^ 2 * T * τ - 20 * A ^ 2 * τ ^ 2 + C ^ 2 * (4 * A ^ 6 * T ^ 2 - 16
  * A ^ 4 * T ^ 2 + 8 * A ^ 4 * T * τ - 4 * A ^ 2 * T ^ 3 + 16 * A ^ 2 * T ^ 2 - 16 * A ^ 2 *
  T * τ + 8 * A ^ 2 * τ ^ 2) + C * (4 * A ^ 7 * T ^ 2 - 20 * A ^ 5 * T ^ 2 + 12 * A ^ 5 * T *
  τ + 4 * A ^ 3 * T ^ 3 + 40 * A ^ 3 * T ^ 2 - 44 * A ^ 3 * T * τ + 8 * A ^ 3 * τ ^ 2 - 8 * A
  * T ^ 3 + 4 * A * T ^ 2 * τ - 32 * A * T ^ 2 + 48 * A * T * τ - 16 * A * τ ^ 2) + T ^ 4 + 8
  * T ^ 3 - 8 * T ^ 2 * τ + 16 * T ^ 2 - 32 * T * τ + 16 * τ ^ 2

/-- The real part of `Y³ + Z³`. -/
def partR (A C T τ : ℝ) : ℝ :=
  6 * A ^ 5 * τ + 4 * A ^ 3 * C ^ 2 * τ + 12 * A ^ 3 * T ^ 2 - 26 * A ^ 3 * τ - 24 * A * T ^ 2
  + 6 * A * T * τ + 24 * A * τ + C * (2 * A ^ 6 * τ + 6 * A ^ 4 * T ^ 2 - 6 * A ^ 4 * τ - 18 *
  A ^ 2 * T ^ 2 + 6 * A ^ 2 * T * τ + 12 * A ^ 2 * τ - 2 * T ^ 3 + 24 * T ^ 2 - 12 * T * τ + 4
  * τ ^ 2 - 16 * τ)

/-- The real part of `Y Z (Y³ + Z³)`. -/
def partQR (A C T τ : ℝ) : ℝ :=
  6 * A ^ 9 * T * τ + 8 * A ^ 7 * T ^ 3 - 44 * A ^ 7 * T * τ + 16 * A ^ 7 * τ ^ 2 - 24 * A ^ 5
  * T ^ 3 + 36 * A ^ 5 * T ^ 2 * τ + 126 * A ^ 5 * T * τ - 112 * A ^ 5 * τ ^ 2 + 24 * A ^ 3 *
  T ^ 4 + 48 * A ^ 3 * T ^ 3 - 140 * A ^ 3 * T ^ 2 * τ - 176 * A ^ 3 * T * τ + 224 * A ^ 3 * τ
  ^ 2 - 48 * A * T ^ 4 + 14 * A * T ^ 3 * τ - 64 * A * T ^ 3 + 144 * A * T ^ 2 * τ + 96 * A *
  T * τ - 8 * A * τ ^ 3 - 128 * A * τ ^ 2 + C ^ 3 * (8 * A ^ 6 * T * τ - 8 * A ^ 4 * T ^ 3 -
  16 * A ^ 4 * T * τ + 16 * A ^ 4 * τ ^ 2) + C ^ 2 * (4 * A ^ 9 * T * τ + 16 * A ^ 7 * T ^ 3 -
  16 * A ^ 7 * T * τ - 96 * A ^ 5 * T ^ 3 + 24 * A ^ 5 * T ^ 2 * τ + 36 * A ^ 5 * T * τ + 32 *
  A ^ 5 * τ ^ 2 - 16 * A ^ 3 * T ^ 4 + 192 * A ^ 3 * T ^ 3 - 80 * A ^ 3 * T ^ 2 * τ + 32 * A ^
  3 * T * τ ^ 2 - 64 * A ^ 3 * T * τ - 64 * A ^ 3 * τ ^ 2 + 32 * A * T ^ 4 - 12 * A * T ^ 3 *
  τ - 128 * A * T ^ 3 + 96 * A * T ^ 2 * τ - 64 * A * T * τ ^ 2 + 64 * A * T * τ + 16 * A * τ
  ^ 3) + C * (2 * A ^ 10 * T * τ + 6 * A ^ 8 * T ^ 3 + 4 * A ^ 8 * τ ^ 2 - 12 * A ^ 6 * T ^ 3
  + 20 * A ^ 6 * T ^ 2 * τ - 38 * A ^ 6 * T * τ - 8 * A ^ 6 * τ ^ 2 + 4 * A ^ 4 * T ^ 4 + 14 *
  A ^ 4 * T ^ 3 - 60 * A ^ 4 * T ^ 2 * τ + 16 * A ^ 4 * T * τ ^ 2 + 76 * A ^ 4 * T * τ - 12 *
  A ^ 4 * τ ^ 2 - 12 * A ^ 2 * T ^ 4 + 2 * A ^ 2 * T ^ 3 * τ - 48 * A ^ 2 * T ^ 3 + 120 * A ^
  2 * T ^ 2 * τ - 48 * A ^ 2 * T * τ ^ 2 + 8 * A ^ 2 * τ ^ 3 - 32 * A ^ 2 * τ ^ 2 - 2 * T ^ 5
  + 16 * T ^ 4 - 4 * T ^ 3 * τ + 96 * T ^ 3 + 4 * T ^ 2 * τ ^ 2 - 160 * T ^ 2 * τ + 64 * T * τ
  ^ 2 - 64 * T * τ - 16 * τ ^ 3 + 64 * τ ^ 2)

/-- The sum for one flavor. -/
def sum1 (A C T _τ : ℝ) : ℝ := partX A C T

/-- The sum for two flavors. -/
def sum2 (A C T τ : ℝ) : ℝ := partX A C T ^ 2 + 2 * partQ A C T τ

/-- The sum for three flavors. -/
def sum3 (A C T τ : ℝ) : ℝ := partX A C T ^ 3 + 6 * partX A C T * partQ A C T τ + partR A C T τ

/-- The sum for four flavors. -/
def sum4 (A C T τ : ℝ) : ℝ := partX A C T ^ 4 + 12 * partX A C T ^ 2 * partQ A C T τ +
  4 * partX A C T * partR A C T τ + 6 * partQsq A C T τ

/-- The sum for five flavors. -/
def sum5 (A C T τ : ℝ) : ℝ := partX A C T ^ 5 + 20 * partX A C T ^ 3 * partQ A C T τ +
  10 * partX A C T ^ 2 * partR A C T τ + 30 * partX A C T * partQsq A C T τ + 5 * partQR A C T τ

/-! ### One flavor -/

/-- The coefficient of `a ^ 0` in `sum1`. -/
def coeff1_0 (κ T _τ : ℝ) : ℝ :=
  2 * T + 2 * κ + 4

theorem coeff1_0_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 < coeff1_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff1_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      2 * r + 6 + 2 * κ := by
    unfold coeff1_0
    ring
  rw [h]
  positivity

theorem coeff1_0_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 < coeff1_0 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff1_0 κ T (-(T * (1 + T)) / 2 + v) =
      2 * T + 4 + 2 * κ := by
    unfold coeff1_0
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 1` in `sum1`. -/
def coeff1_1 (_κ T _τ : ℝ) : ℝ :=
  T + 9

theorem coeff1_1_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff1_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff1_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 * r + 10 := by
    unfold coeff1_1
    ring
  rw [h]
  positivity

theorem coeff1_1_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff1_1 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff1_1 κ T (-(T * (1 + T)) / 2 + v) =
      1 * T + 9 := by
    unfold coeff1_1
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 2` in `sum1`. -/
def coeff1_2 (_κ _T _τ : ℝ) : ℝ :=
  6

theorem coeff1_2_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff1_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff1_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      6 := by
    unfold coeff1_2
    ring
  rw [h]
  positivity

theorem coeff1_2_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff1_2 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff1_2 κ T (-(T * (1 + T)) / 2 + v) =
      6 := by
    unfold coeff1_2
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 3` in `sum1`. -/
def coeff1_3 (_κ _T _τ : ℝ) : ℝ :=
  1

theorem coeff1_3_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff1_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff1_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 := by
    unfold coeff1_3
    ring
  rw [h]
  positivity

theorem coeff1_3_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff1_3 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff1_3 κ T (-(T * (1 + T)) / 2 + v) =
      1 := by
    unfold coeff1_3
    ring
  rw [h]
  positivity

theorem sum1_eq (a κ T τ : ℝ) : sum1 (2 + a) (1 + κ) T τ =
      coeff1_0 κ T τ + a ^ 1 * coeff1_1 κ T τ + a ^ 2 * coeff1_2 κ T τ + a ^ 3 * coeff1_3
      κ T τ := by
  simp only [sum1, partX, coeff1_0, coeff1_1, coeff1_2, coeff1_3]
  ring

theorem sum1_pos_of_one_le {a κ r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < sum1 (2 + a) (1 + κ) (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  rw [sum1_eq]
  have h0 := coeff1_0_of_one_le hκ hr hv
  have h1 := coeff1_1_of_one_le hκ hr hv
  have h2 := coeff1_2_of_one_le hκ hr hv
  have h3 := coeff1_3_of_one_le hκ hr hv
  positivity

theorem sum1_pos_of_le_one {a κ T r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv
    : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < sum1 (2 + a) (1 + κ) T (-(T * (1 + T)) / 2 + v) := by
  rw [sum1_eq]
  have h0 := coeff1_0_of_le_one hκ hT hr hv hTr
  have h1 := coeff1_1_of_le_one hκ hT hr hv hTr
  have h2 := coeff1_2_of_le_one hκ hT hr hv hTr
  have h3 := coeff1_3_of_le_one hκ hT hr hv hTr
  positivity

/-! ### Two flavors -/

/-- The coefficient of `a ^ 0` in `sum2`. -/
def coeff2_0 (κ T τ : ℝ) : ℝ :=
  6 * T ^ 2 + 48 * T + 4 * κ ^ 2 + κ * (24 * T + 8 * τ + 16) + 16 * τ + 16

theorem coeff2_0_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < coeff2_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff2_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      8 * r ^ 2 + 100 * r + 16 * v + 54 + 1 * κ * r ^ 2 + 44 * κ * r + 8 * κ * v + 32 * κ
      + 4 * κ ^ 2 := by
    unfold coeff2_0
    ring
  rw [h]
  positivity

theorem coeff2_0_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < coeff2_0 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff2_0 κ T (-(T * (1 + T)) / 2 + v) =
      1 + 16 * v + 15 * r ^ 2 + 70 * T * r + 53 * T ^ 2 + 8 * κ * v + 16 * κ * r ^ 2 + 52
      * κ * T * r + 32 * κ * T ^ 2 + 4 * κ ^ 2 := by
    unfold coeff2_0
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 1` in `sum2`. -/
def coeff2_1 (κ T τ : ℝ) : ℝ :=
  4 * T ^ 2 + 124 * T + κ * (44 * T + 4 * τ + 36) + 20 * τ + 72

theorem coeff2_1_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff2_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff2_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      13 / 2 * r ^ 2 + 182 * r + 20 * v + 180 + 1 / 2 * κ * r ^ 2 + 54 * κ * r + 4 * κ * v
      + 76 * κ := by
    unfold coeff2_1
    ring
  rw [h]
  positivity

theorem coeff2_1_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff2_1 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff2_1 κ T (-(T * (1 + T)) / 2 + v) =
      20 * v + 72 * r ^ 2 + 258 * T * r + 180 * T ^ 2 + 4 * κ * v + 36 * κ * r ^ 2 + 114 *
      κ * T * r + 76 * κ * T ^ 2 := by
    unfold coeff2_1
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 2` in `sum2`. -/
def coeff2_2 (κ T τ : ℝ) : ℝ :=
  T ^ 2 + 108 * T + κ * (24 * T + 24) + 4 * τ + 129

theorem coeff2_2_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff2_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff2_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      3 / 2 * r ^ 2 + 120 * r + 4 * v + 234 + 24 * κ * r + 48 * κ := by
    unfold coeff2_2
    ring
  rw [h]
  positivity

theorem coeff2_2_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff2_2 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff2_2 κ T (-(T * (1 + T)) / 2 + v) =
      4 * v + 129 * r ^ 2 + 364 * T * r + 234 * T ^ 2 + 24 * κ * T + 24 * κ := by
    unfold coeff2_2
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 3` in `sum2`. -/
def coeff2_3 (κ T _τ : ℝ) : ℝ :=
  36 * T + κ * (4 * T + 4) + 116

theorem coeff2_3_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff2_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff2_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      36 * r + 152 + 4 * κ * r + 8 * κ := by
    unfold coeff2_3
    ring
  rw [h]
  positivity

theorem coeff2_3_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff2_3 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff2_3 κ T (-(T * (1 + T)) / 2 + v) =
      36 * T + 116 + 4 * κ * T + 4 * κ := by
    unfold coeff2_3
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 4` in `sum2`. -/
def coeff2_4 (_κ T _τ : ℝ) : ℝ :=
  4 * T + 54

theorem coeff2_4_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff2_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff2_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      4 * r + 58 := by
    unfold coeff2_4
    ring
  rw [h]
  positivity

theorem coeff2_4_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff2_4 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff2_4 κ T (-(T * (1 + T)) / 2 + v) =
      4 * T + 54 := by
    unfold coeff2_4
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 5` in `sum2`. -/
def coeff2_5 (_κ _T _τ : ℝ) : ℝ :=
  12

theorem coeff2_5_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff2_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff2_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      12 := by
    unfold coeff2_5
    ring
  rw [h]
  positivity

theorem coeff2_5_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff2_5 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff2_5 κ T (-(T * (1 + T)) / 2 + v) =
      12 := by
    unfold coeff2_5
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 6` in `sum2`. -/
def coeff2_6 (_κ _T _τ : ℝ) : ℝ :=
  1

theorem coeff2_6_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff2_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff2_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 := by
    unfold coeff2_6
    ring
  rw [h]
  positivity

theorem coeff2_6_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff2_6 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff2_6 κ T (-(T * (1 + T)) / 2 + v) =
      1 := by
    unfold coeff2_6
    ring
  rw [h]
  positivity

theorem sum2_eq (a κ T τ : ℝ) : sum2 (2 + a) (1 + κ) T τ =
      coeff2_0 κ T τ + a ^ 1 * coeff2_1 κ T τ + a ^ 2 * coeff2_2 κ T τ + a ^ 3 * coeff2_3
      κ T τ + a ^ 4 * coeff2_4 κ T τ + a ^ 5 * coeff2_5 κ T τ + a ^ 6 * coeff2_6 κ T τ := by
  simp only [sum2, partX, partQ, coeff2_0, coeff2_1, coeff2_2, coeff2_3, coeff2_4, coeff2_5,
    coeff2_6]
  ring

theorem sum2_pos_of_one_le {a κ r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < sum2 (2 + a) (1 + κ) (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  rw [sum2_eq]
  have h0 := coeff2_0_of_one_le hκ hr hv
  have h1 := coeff2_1_of_one_le hκ hr hv
  have h2 := coeff2_2_of_one_le hκ hr hv
  have h3 := coeff2_3_of_one_le hκ hr hv
  have h4 := coeff2_4_of_one_le hκ hr hv
  have h5 := coeff2_5_of_one_le hκ hr hv
  have h6 := coeff2_6_of_one_le hκ hr hv
  positivity

theorem sum2_pos_of_le_one {a κ T r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv
    : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < sum2 (2 + a) (1 + κ) T (-(T * (1 + T)) / 2 + v) := by
  rw [sum2_eq]
  have h0 := coeff2_0_of_le_one hκ hT hr hv hTr
  have h1 := coeff2_1_of_le_one hκ hT hr hv hTr
  have h2 := coeff2_2_of_le_one hκ hT hr hv hTr
  have h3 := coeff2_3_of_le_one hκ hT hr hv hTr
  have h4 := coeff2_4_of_le_one hκ hT hr hv hTr
  have h5 := coeff2_5_of_le_one hκ hT hr hv hTr
  have h6 := coeff2_6_of_le_one hκ hT hr hv hTr
  positivity

/-! ### Three flavors -/

/-- The coefficient of `a ^ 0` in `sum3`. -/
def coeff3_0 (κ T τ : ℝ) : ℝ :=
  18 * T ^ 3 + 360 * T ^ 2 + 120 * T * τ + 480 * T + 8 * κ ^ 3 + κ ^ 2 * (120 * T + 80 * τ +
  48) + κ * (-2 * T ^ 3 + 180 * T ^ 2 + 60 * T * τ + 480 * T + 4 * τ ^ 2 + 320 * τ + 96) + 4 *
  τ ^ 2 + 320 * τ + 64

theorem coeff3_0_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < coeff3_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 / 16 * r ^ 4 + 71 / 2 * r ^ 3 + 1 * r ^ 2 * v + 793 * r ^ 2 + 140 * r * v + 2214 *
      r + 4 * v ^ 2 + 432 * v + 486 + 1 / 16 * κ * r ^ 4 + 8 * κ * r ^ 3 + 1 * κ * r ^ 2 *
      v + 791 / 2 * κ * r ^ 2 + 80 * κ * r * v + 1704 * κ * r + 4 * κ * v ^ 2 + 372 * κ *
      v + 378 * κ + 10 * κ ^ 2 * r ^ 2 + 320 * κ ^ 2 * r + 80 * κ ^ 2 * v + 88 * κ ^ 2 + 8
      * κ ^ 3 := by
    unfold coeff3_0
    ring
  rw [h]
  positivity

theorem coeff3_0_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < coeff3_0 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_0 κ T (-(T * (1 + T)) / 2 + v) =
      1 + 4 * v ^ 2 + 320 * v * r ^ 2 + 756 * v * T * r + 432 * v * T ^ 2 + 63 * r ^ 4 +
      572 * T * r ^ 3 + 1479 * T ^ 2 * r ^ 2 + 1454 * T ^ 3 * r + 485 * T ^ 4 + 4 * κ * v
      ^ 2 + 320 * κ * v * r ^ 2 + 696 * κ * v * T * r + 372 * κ * v * T ^ 2 + 96 * κ * r ^
      4 + 704 * κ * T * r ^ 3 + 1527 * κ * T ^ 2 * r ^ 2 + 1296 * κ * T ^ 3 * r + 378 * κ
      * T ^ 4 + 80 * κ ^ 2 * v + 48 * κ ^ 2 * r ^ 2 + 176 * κ ^ 2 * T * r + 88 * κ ^ 2 * T
      ^ 2 + 8 * κ ^ 3 := by
    unfold coeff3_0
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 1` in `sum3`. -/
def coeff3_1 (κ T τ : ℝ) : ℝ :=
  18 * T ^ 3 + 1026 * T ^ 2 + 198 * T * τ + 2304 * T + κ ^ 2 * (252 * T + 72 * τ + 108) + κ *
  (432 * T ^ 2 + 72 * T * τ + 1656 * T + 720 * τ + 432) + 1152 * τ + 432

theorem coeff3_1_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff3_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      171 / 4 * r ^ 3 + 6975 / 4 * r ^ 2 + 198 * r * v + 7587 * r + 1350 * v + 2430 + 9 *
      κ * r ^ 3 + 711 * κ * r ^ 2 + 72 * κ * r * v + 4428 * κ * r + 792 * κ * v + 1728 * κ
      + 9 * κ ^ 2 * r ^ 2 + 432 * κ ^ 2 * r + 72 * κ ^ 2 * v + 288 * κ ^ 2 := by
    unfold coeff3_1
    ring
  rw [h]
  positivity

theorem coeff3_1_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff3_1 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_1 κ T (-(T * (1 + T)) / 2 + v) =
      198 * v * T + 1152 * v + 432 * r ^ 3 + 3024 * T * r ^ 2 + 5103 * T ^ 2 * r + 2430 *
      T ^ 3 + 72 * κ * v * T + 720 * κ * v + 432 * κ * r ^ 3 + 2592 * κ * T * r ^ 2 + 3924
      * κ * T ^ 2 * r + 1728 * κ * T ^ 3 + 72 * κ ^ 2 * v + 108 * κ ^ 2 * r ^ 2 + 432 * κ
      ^ 2 * T * r + 288 * κ ^ 2 * T ^ 2 := by
    unfold coeff3_1
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 2` in `sum3`. -/
def coeff3_2 (κ T τ : ℝ) : ℝ :=
  6 * T ^ 3 + 1062 * T ^ 2 + 90 * T * τ + 4518 * T + κ ^ 2 * (144 * T + 24 * τ + 72) + κ *
  (396 * T ^ 2 + 18 * T * τ + 2304 * T + 672 * τ + 774) + 1572 * τ + 1260

theorem coeff3_2_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff3_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      69 / 4 * r ^ 3 + 6051 / 4 * r ^ 2 + 90 * r * v + 10725 * r + 1662 * v + 5184 + 9 / 4
      * κ * r ^ 3 + 2109 / 4 * κ * r ^ 2 + 18 * κ * r * v + 4803 * κ * r + 690 * κ * v +
      2784 * κ + 3 * κ ^ 2 * r ^ 2 + 204 * κ ^ 2 * r + 24 * κ ^ 2 * v + 192 * κ ^ 2 := by
    unfold coeff3_2
    ring
  rw [h]
  positivity

theorem coeff3_2_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff3_2 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_2 κ T (-(T * (1 + T)) / 2 + v) =
      90 * v * T + 1572 * v + 1260 * r ^ 3 + 7512 * T * r ^ 2 + 11475 * T ^ 2 * r + 5184 *
      T ^ 3 + 18 * κ * v * T + 672 * κ * v + 774 * κ * r ^ 3 + 4290 * κ * T * r ^ 2 + 6309
      * κ * T ^ 2 * r + 2784 * κ * T ^ 3 + 24 * κ ^ 2 * v + 72 * κ ^ 2 * r ^ 2 + 276 * κ ^
      2 * T * r + 192 * κ ^ 2 * T ^ 2 := by
    unfold coeff3_2
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 3` in `sum3`. -/
def coeff3_3 (κ T τ : ℝ) : ℝ :=
  T ^ 3 + 495 * T ^ 2 + 12 * T * τ + 4641 * T + κ ^ 2 * (24 * T + 4 * τ + 12) + κ * (144 * T ^
  2 + 1680 * T + 376 * τ + 696) + 1006 * τ + 2073

theorem coeff3_3_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff3_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      5 / 2 * r ^ 3 + 2621 / 4 * r ^ 2 + 12 * r * v + 8167 * r + 1018 * v + 6192 + 191 * κ
      * r ^ 2 + 2908 * κ * r + 376 * κ * v + 2144 * κ + 1 / 2 * κ ^ 2 * r ^ 2 + 34 * κ ^ 2
      * r + 4 * κ ^ 2 * v + 32 * κ ^ 2 := by
    unfold coeff3_3
    ring
  rw [h]
  positivity

theorem coeff3_3_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff3_3 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_3 κ T (-(T * (1 + T)) / 2 + v) =
      12 * v * T + 1006 * v + 2073 * r ^ 3 + 10357 * T * r ^ 2 + 14481 * T ^ 2 * r + 6192
      * T ^ 3 + 376 * κ * v + 696 * κ * r ^ 2 + 2884 * κ * T * r + 2144 * κ * T ^ 2 + 4 *
      κ ^ 2 * v + 12 * κ ^ 2 * r ^ 2 + 46 * κ ^ 2 * T * r + 32 * κ ^ 2 * T ^ 2 := by
    unfold coeff3_3
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 4` in `sum3`. -/
def coeff3_4 (κ T τ : ℝ) : ℝ :=
  108 * T ^ 2 + 2664 * T + κ * (18 * T ^ 2 + 684 * T + 126 * τ + 324) + 306 * τ + 2106

theorem coeff3_4_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff3_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      585 / 4 * r ^ 2 + 3645 * r + 306 * v + 4572 + 135 / 4 * κ * r ^ 2 + 1035 * κ * r +
      126 * κ * v + 900 * κ := by
    unfold coeff3_4
    ring
  rw [h]
  positivity

theorem coeff3_4_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff3_4 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_4 κ T (-(T * (1 + T)) / 2 + v) =
      306 * v + 2106 * r ^ 2 + 6723 * T * r + 4572 * T ^ 2 + 126 * κ * v + 324 * κ * r ^ 2
      + 1269 * κ * T * r + 900 * κ * T ^ 2 := by
    unfold coeff3_4
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 5` in `sum3`. -/
def coeff3_5 (κ T τ : ℝ) : ℝ :=
  9 * T ^ 2 + 846 * T + κ * (144 * T + 24 * τ + 72) + 42 * τ + 1359

theorem coeff3_5_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff3_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      57 / 4 * r ^ 2 + 969 * r + 42 * v + 2172 + 3 * κ * r ^ 2 + 204 * κ * r + 24 * κ * v
      + 192 * κ := by
    unfold coeff3_5
    ring
  rw [h]
  positivity

theorem coeff3_5_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff3_5 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_5 κ T (-(T * (1 + T)) / 2 + v) =
      42 * v + 1359 * r ^ 2 + 3543 * T * r + 2172 * T ^ 2 + 24 * κ * v + 72 * κ * r ^ 2 +
      276 * κ * T * r + 192 * κ * T ^ 2 := by
    unfold coeff3_5
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 6` in `sum3`. -/
def coeff3_6 (κ T τ : ℝ) : ℝ :=
  138 * T + κ * (12 * T + 2 * τ + 6) + 2 * τ + 552

theorem coeff3_6_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff3_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 / 4 * r ^ 2 + 143 * r + 2 * v + 688 + 1 / 4 * κ * r ^ 2 + 17 * κ * r + 2 * κ * v +
      16 * κ := by
    unfold coeff3_6
    ring
  rw [h]
  positivity

theorem coeff3_6_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff3_6 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_6 κ T (-(T * (1 + T)) / 2 + v) =
      2 * v + 552 * r ^ 2 + 1241 * T * r + 688 * T ^ 2 + 2 * κ * v + 6 * κ * r ^ 2 + 23 *
      κ * T * r + 16 * κ * T ^ 2 := by
    unfold coeff3_6
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 7` in `sum3`. -/
def coeff3_7 (_κ T _τ : ℝ) : ℝ :=
  9 * T + 135

theorem coeff3_7_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff3_7 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_7 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      9 * r + 144 := by
    unfold coeff3_7
    ring
  rw [h]
  positivity

theorem coeff3_7_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff3_7 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_7 κ T (-(T * (1 + T)) / 2 + v) =
      9 * T + 135 := by
    unfold coeff3_7
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 8` in `sum3`. -/
def coeff3_8 (_κ _T _τ : ℝ) : ℝ :=
  18

theorem coeff3_8_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff3_8 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_8 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      18 := by
    unfold coeff3_8
    ring
  rw [h]
  positivity

theorem coeff3_8_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff3_8 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_8 κ T (-(T * (1 + T)) / 2 + v) =
      18 := by
    unfold coeff3_8
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 9` in `sum3`. -/
def coeff3_9 (_κ _T _τ : ℝ) : ℝ :=
  1

theorem coeff3_9_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff3_9 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff3_9 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 := by
    unfold coeff3_9
    ring
  rw [h]
  positivity

theorem coeff3_9_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff3_9 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff3_9 κ T (-(T * (1 + T)) / 2 + v) =
      1 := by
    unfold coeff3_9
    ring
  rw [h]
  positivity

theorem sum3_eq (a κ T τ : ℝ) : sum3 (2 + a) (1 + κ) T τ =
      coeff3_0 κ T τ + a ^ 1 * coeff3_1 κ T τ + a ^ 2 * coeff3_2 κ T τ + a ^ 3 * coeff3_3
      κ T τ + a ^ 4 * coeff3_4 κ T τ + a ^ 5 * coeff3_5 κ T τ + a ^ 6 * coeff3_6 κ T τ + a
      ^ 7 * coeff3_7 κ T τ + a ^ 8 * coeff3_8 κ T τ + a ^ 9 * coeff3_9 κ T τ := by
  simp only [sum3, partX, partQ, partR, coeff3_0, coeff3_1, coeff3_2, coeff3_3, coeff3_4, coeff3_5,
    coeff3_6, coeff3_7, coeff3_8, coeff3_9]
  ring

theorem sum3_pos_of_one_le {a κ r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < sum3 (2 + a) (1 + κ) (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  rw [sum3_eq]
  have h0 := coeff3_0_of_one_le hκ hr hv
  have h1 := coeff3_1_of_one_le hκ hr hv
  have h2 := coeff3_2_of_one_le hκ hr hv
  have h3 := coeff3_3_of_one_le hκ hr hv
  have h4 := coeff3_4_of_one_le hκ hr hv
  have h5 := coeff3_5_of_one_le hκ hr hv
  have h6 := coeff3_6_of_one_le hκ hr hv
  have h7 := coeff3_7_of_one_le hκ hr hv
  have h8 := coeff3_8_of_one_le hκ hr hv
  have h9 := coeff3_9_of_one_le hκ hr hv
  positivity

theorem sum3_pos_of_le_one {a κ T r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv
    : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < sum3 (2 + a) (1 + κ) T (-(T * (1 + T)) / 2 + v) := by
  rw [sum3_eq]
  have h0 := coeff3_0_of_le_one hκ hT hr hv hTr
  have h1 := coeff3_1_of_le_one hκ hT hr hv hTr
  have h2 := coeff3_2_of_le_one hκ hT hr hv hTr
  have h3 := coeff3_3_of_le_one hκ hT hr hv hTr
  have h4 := coeff3_4_of_le_one hκ hT hr hv hTr
  have h5 := coeff3_5_of_le_one hκ hT hr hv hTr
  have h6 := coeff3_6_of_le_one hκ hT hr hv hTr
  have h7 := coeff3_7_of_le_one hκ hT hr hv hTr
  have h8 := coeff3_8_of_le_one hκ hT hr hv hTr
  have h9 := coeff3_9_of_le_one hκ hT hr hv hTr
  positivity

/-! ### Four flavors -/

/-- The coefficient of `a ^ 0` in `sum4`. -/
def coeff4_0 (κ T τ : ℝ) : ℝ :=
  54 * T ^ 4 + 2016 * T ^ 3 + 672 * T ^ 2 * τ + 6720 * T ^ 2 + 32 * T * τ ^ 2 + 4480 * T * τ +
  3584 * T + 16 * κ ^ 4 + κ ^ 3 * (448 * T + 448 * τ + 128) + κ ^ 2 * (-112 * T ^ 3 + 1680 * T
  ^ 2 + 1120 * T * τ + 2688 * T + 224 * τ ^ 2 + 2688 * τ + 384) + κ * (-16 * T ^ 4 + 784 * T ^
  3 + 336 * T ^ 2 * τ + 6720 * T ^ 2 + 32 * T * τ ^ 2 + 4480 * T * τ + 5376 * T + 672 * τ ^ 2
  + 5376 * τ + 512) + 448 * τ ^ 2 + 3584 * τ + 256

theorem coeff4_0_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < coeff4_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 / 2 * r ^ 5 + 331 / 2 * r ^ 4 + 8 * r ^ 3 * v + 5132 * r ^ 3 + 952 * r ^ 2 * v +
      30792 * r ^ 2 + 32 * r * v ^ 2 + 8160 * r * v + 36936 * r + 480 * v ^ 2 + 7776 * v +
      4374 + 1 / 2 * κ * r ^ 5 + 57 * κ * r ^ 4 + 8 * κ * r ^ 3 * v + 2836 * κ * r ^ 3 +
      672 * κ * r ^ 2 * v + 26858 * κ * r ^ 2 + 32 * κ * r * v ^ 2 + 8608 * κ * r * v +
      37944 * κ * r + 704 * κ * v ^ 2 + 8784 * κ * v + 3888 * κ + 7 / 2 * κ ^ 2 * r ^ 4 +
      168 * κ ^ 2 * r ^ 3 + 56 * κ ^ 2 * r ^ 2 * v + 5964 * κ ^ 2 * r ^ 2 + 2240 * κ ^ 2 *
      r * v + 12992 * κ ^ 2 * r + 224 * κ ^ 2 * v ^ 2 + 3360 * κ ^ 2 * v + 1056 * κ ^ 2 +
      56 * κ ^ 3 * r ^ 2 + 1568 * κ ^ 3 * r + 448 * κ ^ 3 * v + 128 * κ ^ 3 + 16 * κ ^ 4 := by
    unfold coeff4_0
    ring
  rw [h]
  positivity

theorem coeff4_0_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < coeff4_0 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_0 κ T (-(T * (1 + T)) / 2 + v) =
      1 + 32 * v ^ 2 * T + 448 * v ^ 2 + 3584 * v * r ^ 3 + 14784 * v * T * r ^ 2 + 19008
      * v * T ^ 2 * r + 7776 * v * T ^ 3 + 255 * r ^ 5 + 3067 * T * r ^ 4 + 12518 * T ^ 2
      * r ^ 3 + 21374 * T ^ 3 * r ^ 2 + 16033 * T ^ 4 * r + 4373 * T ^ 5 + 32 * κ * v ^ 2
      * T + 672 * κ * v ^ 2 + 5376 * κ * v * r ^ 3 + 19936 * κ * v * T * r ^ 2 + 23376 * κ
      * v * T ^ 2 * r + 8784 * κ * v * T ^ 3 + 512 * κ * r ^ 5 + 5248 * κ * T * r ^ 4 +
      17832 * κ * T ^ 2 * r ^ 3 + 25848 * κ * T ^ 3 * r ^ 2 + 16632 * κ * T ^ 4 * r + 3888
      * κ * T ^ 5 + 224 * κ ^ 2 * v ^ 2 + 2688 * κ ^ 2 * v * r ^ 2 + 6272 * κ ^ 2 * v * T
      * r + 3360 * κ ^ 2 * v * T ^ 2 + 384 * κ ^ 2 * r ^ 4 + 2880 * κ ^ 2 * T * r ^ 3 +
      6168 * κ ^ 2 * T ^ 2 * r ^ 2 + 4672 * κ ^ 2 * T ^ 3 * r + 1056 * κ ^ 2 * T ^ 4 + 448
      * κ ^ 3 * v + 128 * κ ^ 3 * r ^ 2 + 480 * κ ^ 3 * T * r + 128 * κ ^ 3 * T ^ 2 + 16 *
      κ ^ 4 := by
    unfold coeff4_0
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 1` in `sum4`. -/
def coeff4_1 (κ T τ : ℝ) : ℝ :=
  72 * T ^ 4 + 6408 * T ^ 3 + 1320 * T ^ 2 * τ + 34080 * T ^ 2 + 16 * T * τ ^ 2 + 17600 * T *
  τ + 25216 * T + κ ^ 3 * (992 * T + 480 * τ + 288) + κ ^ 2 * (-96 * T ^ 3 + 5280 * T ^ 2 +
  2240 * T * τ + 10272 * T + 192 * τ ^ 2 + 7200 * τ + 1728) + κ * (-8 * T ^ 4 + 2616 * T ^ 3 +
  552 * T ^ 2 * τ + 27600 * T ^ 2 + 16 * T * τ ^ 2 + 13280 * T * τ + 29184 * T + 1008 * τ ^ 2
  + 23040 * τ + 3456) + 1104 * τ ^ 2 + 21120 * τ + 2304

theorem coeff4_1_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 / 4 * r ^ 5 + 529 / 2 * r ^ 4 + 4 * r ^ 3 * v + 13322 * r ^ 3 + 1680 * r ^ 2 * v +
      114661 * r ^ 2 + 16 * r * v ^ 2 + 25808 * r * v + 187164 * r + 1120 * v ^ 2 + 37800
      * v + 29160 + 1 / 4 * κ * r ^ 5 + 87 * κ * r ^ 4 + 4 * κ * r ^ 3 * v + 6498 * κ * r
      ^ 3 + 888 * κ * r ^ 2 * v + 81481 * κ * r ^ 2 + 16 * κ * r * v ^ 2 + 19472 * κ * r *
      v + 164892 * κ * r + 1024 * κ * v ^ 2 + 34824 * κ * v + 27000 * κ + 3 * κ ^ 2 * r ^
      4 + 304 * κ ^ 2 * r ^ 3 + 48 * κ ^ 2 * r ^ 2 * v + 12924 * κ ^ 2 * r ^ 2 + 3200 * κ
      ^ 2 * r * v + 40944 * κ ^ 2 * r + 192 * κ ^ 2 * v ^ 2 + 9056 * κ ^ 2 * v + 7936 * κ
      ^ 2 + 60 * κ ^ 3 * r ^ 2 + 2192 * κ ^ 3 * r + 480 * κ ^ 3 * v + 800 * κ ^ 3 := by
    unfold coeff4_1
    ring
  rw [h]
  positivity

theorem coeff4_1_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_1 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_1 κ T (-(T * (1 + T)) / 2 + v) =
      16 * v ^ 2 * T + 1104 * v ^ 2 + 21120 * v * r ^ 3 + 79856 * v * T * r ^ 2 + 96552 *
      v * T ^ 2 * r + 37800 * v * T ^ 3 + 2304 * r ^ 5 + 26176 * T * r ^ 4 + 96660 * T ^ 2
      * r ^ 3 + 153468 * T ^ 3 * r ^ 2 + 109836 * T ^ 4 * r + 29160 * T ^ 5 + 16 * κ * v ^
      2 * T + 1008 * κ * v ^ 2 + 23040 * κ * v * r ^ 3 + 81392 * κ * v * T * r ^ 2 + 93192
      * κ * v * T ^ 2 * r + 34824 * κ * v * T ^ 3 + 3456 * κ * r ^ 5 + 34944 * κ * T * r ^
      4 + 114908 * κ * T ^ 2 * r ^ 3 + 165828 * κ * T ^ 3 * r ^ 2 + 109404 * κ * T ^ 4 * r
      + 27000 * κ * T ^ 5 + 192 * κ ^ 2 * v ^ 2 + 7200 * κ ^ 2 * v * r ^ 2 + 16448 * κ ^ 2
      * v * T * r + 9056 * κ ^ 2 * v * T ^ 2 + 1728 * κ ^ 2 * r ^ 4 + 13584 * κ ^ 2 * T *
      r ^ 3 + 30992 * κ ^ 2 * T ^ 2 * r ^ 2 + 27024 * κ ^ 2 * T ^ 3 * r + 7936 * κ ^ 2 * T
      ^ 4 + 480 * κ ^ 3 * v + 288 * κ ^ 3 * r ^ 2 + 1328 * κ ^ 3 * T * r + 800 * κ ^ 3 * T
      ^ 2 := by
    unfold coeff4_1
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 2` in `sum4`. -/
def coeff4_2 (κ T τ : ℝ) : ℝ :=
  36 * T ^ 4 + 7812 * T ^ 3 + 864 * T ^ 2 * τ + 72036 * T ^ 2 + 27288 * T * τ + 77472 * T + κ
  ^ 3 * (576 * T + 192 * τ + 192) + κ ^ 2 * (-24 * T ^ 3 + 6696 * T ^ 2 + 1584 * T * τ + 15840
  * T + 48 * τ ^ 2 + 8160 * τ + 3096) + κ * (3216 * T ^ 3 + 288 * T ^ 2 * τ + 47952 * T ^ 2 +
  15840 * T * τ + 68112 * T + 480 * τ ^ 2 + 42000 * τ + 10080) + 888 * τ ^ 2 + 52896 * τ +
  9312

theorem coeff4_2_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1263 / 8 * r ^ 4 + 14298 * r ^ 3 + 1086 * r ^ 2 * v + 182823 * r ^ 2 + 33456 * r * v
      + 414288 * r + 888 * v ^ 2 + 79272 * v + 86508 + 87 / 2 * κ * r ^ 4 + 6288 * κ * r ^
      3 + 408 * κ * r ^ 2 * v + 108498 * κ * r ^ 2 + 18816 * κ * r * v + 300168 * κ * r +
      480 * κ * v ^ 2 + 57168 * κ * v + 71712 * κ + 3 / 4 * κ ^ 2 * r ^ 4 + 204 * κ ^ 2 *
      r ^ 3 + 12 * κ ^ 2 * r ^ 2 * v + 12090 * κ ^ 2 * r ^ 2 + 1824 * κ ^ 2 * r * v +
      51696 * κ ^ 2 * r + 48 * κ ^ 2 * v ^ 2 + 9648 * κ ^ 2 * v + 15912 * κ ^ 2 + 24 * κ ^
      3 * r ^ 2 + 1056 * κ ^ 3 * r + 192 * κ ^ 3 * v + 576 * κ ^ 3 := by
    unfold coeff4_2
    ring
  rw [h]
  positivity

theorem coeff4_2_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_2 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_2 κ T (-(T * (1 + T)) / 2 + v) =
      888 * v ^ 2 + 52896 * v * r ^ 2 + 132192 * v * T * r + 79272 * v * T ^ 2 + 9312 * r
      ^ 4 + 88272 * T * r ^ 3 + 241110 * T ^ 2 * r ^ 2 + 248832 * T ^ 3 * r + 86508 * T ^
      4 + 480 * κ * v ^ 2 + 42000 * κ * v * r ^ 2 + 99360 * κ * v * T * r + 57168 * κ * v
      * T ^ 2 + 10080 * κ * r ^ 4 + 87432 * κ * T * r ^ 3 + 220968 * κ * T ^ 2 * r ^ 2 +
      215352 * κ * T ^ 3 * r + 71712 * κ * T ^ 4 + 48 * κ ^ 2 * v ^ 2 + 8160 * κ ^ 2 * v *
      r ^ 2 + 17856 * κ ^ 2 * v * T * r + 9648 * κ ^ 2 * v * T ^ 2 + 3096 * κ ^ 2 * r ^ 4
      + 24144 * κ ^ 2 * T * r ^ 3 + 55692 * κ ^ 2 * T ^ 2 * r ^ 2 + 50544 * κ ^ 2 * T ^ 3
      * r + 15912 * κ ^ 2 * T ^ 4 + 192 * κ ^ 3 * v + 192 * κ ^ 3 * r ^ 2 + 864 * κ ^ 3 *
      T * r + 576 * κ ^ 3 * T ^ 2 := by
    unfold coeff4_2
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 3` in `sum4`. -/
def coeff4_3 (κ T τ : ℝ) : ℝ :=
  8 * T ^ 4 + 4672 * T ^ 3 + 240 * T ^ 2 * τ + 82272 * T ^ 2 + 21248 * T * τ + 136248 * T + κ
  ^ 3 * (96 * T + 32 * τ + 32) + κ ^ 2 * (4224 * T ^ 2 + 512 * T * τ + 12576 * T + 5216 * τ +
  2784) + κ * (1824 * T ^ 3 + 48 * T ^ 2 * τ + 45696 * T ^ 2 + 9920 * T * τ + 89976 * T + 64 *
  τ ^ 2 + 44024 * τ + 16584) + 256 * τ ^ 2 + 73272 * τ + 22288

theorem coeff4_3_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      42 * r ^ 4 + 8180 * r ^ 3 + 304 * r ^ 2 * v + 163797 * r ^ 2 + 23008 * r * v +
      528732 * r + 256 * v ^ 2 + 94248 * v + 150984 + 7 * κ * r ^ 4 + 3236 * κ * r ^ 3 +
      64 * κ * r ^ 2 * v + 83293 * κ * r ^ 2 + 10336 * κ * r * v + 311484 * κ * r + 64 * κ
      * v ^ 2 + 53864 * κ * v + 100152 * κ + 64 * κ ^ 2 * r ^ 3 + 6220 * κ ^ 2 * r ^ 2 +
      512 * κ ^ 2 * r * v + 34832 * κ ^ 2 * r + 5728 * κ ^ 2 * v + 13856 * κ ^ 2 + 4 * κ ^
      3 * r ^ 2 + 176 * κ ^ 3 * r + 32 * κ ^ 3 * v + 96 * κ ^ 3 := by
    unfold coeff4_3
    ring
  rw [h]
  positivity

theorem coeff4_3_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_3 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_3 κ T (-(T * (1 + T)) / 2 + v) =
      256 * v ^ 2 + 73272 * v * r ^ 2 + 167536 * v * T * r + 94248 * v * T ^ 2 + 22288 * r
      ^ 4 + 188764 * T * r ^ 3 + 467640 * T ^ 2 * r ^ 2 + 452196 * T ^ 3 * r + 150984 * T
      ^ 4 + 64 * κ * v ^ 2 + 44024 * κ * v * r ^ 2 + 97904 * κ * v * T * r + 53864 * κ * v
      * T ^ 2 + 16584 * κ * r ^ 4 + 134300 * κ * T * r ^ 3 + 322136 * κ * T ^ 2 * r ^ 2 +
      304580 * κ * T ^ 3 * r + 100152 * κ * T ^ 4 + 512 * κ ^ 2 * v * T + 5216 * κ ^ 2 * v
      + 2784 * κ ^ 2 * r ^ 3 + 18320 * κ ^ 2 * T * r ^ 2 + 29648 * κ ^ 2 * T ^ 2 * r +
      13856 * κ ^ 2 * T ^ 3 + 32 * κ ^ 3 * v + 32 * κ ^ 3 * r ^ 2 + 144 * κ ^ 3 * T * r +
      96 * κ ^ 3 * T ^ 2 := by
    unfold coeff4_3
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 4` in `sum4`. -/
def coeff4_4 (κ T τ : ℝ) : ℝ :=
  T ^ 4 + 1476 * T ^ 3 + 24 * T ^ 2 * τ + 55164 * T ^ 2 + 8824 * T * τ + 151104 * T + κ ^ 2 *
  (1488 * T ^ 2 + 64 * T * τ + 5376 * T + 1920 * τ + 1296) + κ * (480 * T ^ 3 + 25536 * T ^ 2
  + 3568 * T * τ + 74640 * T + 30576 * τ + 16848) + 24 * τ ^ 2 + 61248 * τ + 35073

theorem coeff4_4_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      35 / 8 * r ^ 4 + 2664 * r ^ 3 + 30 * r ^ 2 * v + 90660 * r ^ 2 + 8992 * r * v +
      432112 * r + 24 * v ^ 2 + 70048 * v + 172746 + 926 * κ * r ^ 3 + 40164 * κ * r ^ 2 +
      3568 * κ * r * v + 208944 * κ * r + 34144 * κ * v + 83360 * κ + 8 * κ ^ 2 * r ^ 3 +
      1896 * κ ^ 2 * r ^ 2 + 64 * κ ^ 2 * r * v + 13248 * κ ^ 2 * r + 1984 * κ ^ 2 * v +
      6176 * κ ^ 2 := by
    unfold coeff4_4
    ring
  rw [h]
  positivity

theorem coeff4_4_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_4 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_4 κ T (-(T * (1 + T)) / 2 + v) =
      24 * v ^ 2 + 8800 * v * T + 61248 * v + 35073 * r ^ 4 + 260772 * T * r ^ 3 + 592012
      * T ^ 2 * r ^ 2 + 539064 * T ^ 3 * r + 172746 * T ^ 4 + 3568 * κ * v * T + 30576 * κ
      * v + 16848 * κ * r ^ 3 + 109896 * κ * T * r ^ 2 + 177712 * κ * T ^ 2 * r + 83360 *
      κ * T ^ 3 + 64 * κ ^ 2 * v * T + 1920 * κ ^ 2 * v + 1296 * κ ^ 2 * r ^ 3 + 8304 * κ
      ^ 2 * T * r ^ 2 + 13216 * κ ^ 2 * T ^ 2 * r + 6176 * κ ^ 2 * T ^ 3 := by
    unfold coeff4_4
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 5` in `sum4`. -/
def coeff4_5 (κ T τ : ℝ) : ℝ :=
  240 * T ^ 3 + 22176 * T ^ 2 + 1944 * T * τ + 109800 * T + κ ^ 2 * (288 * T ^ 2 + 1152 * T +
  384 * τ + 288) + κ * (48 * T ^ 3 + 8208 * T ^ 2 + 792 * T * τ + 40680 * T + 15000 * τ +
  10872) + 31704 * τ + 38088

theorem coeff4_5_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      483 * r ^ 3 + 31962 * r ^ 2 + 1944 * r * v + 237048 * r + 33648 * v + 136656 + 147 *
      κ * r ^ 3 + 12306 * κ * r ^ 2 + 792 * κ * r * v + 95928 * κ * r + 15792 * κ * v +
      44016 * κ + 336 * κ ^ 2 * r ^ 2 + 2688 * κ ^ 2 * r + 384 * κ ^ 2 * v + 1344 * κ ^ 2 := by
    unfold coeff4_5
    ring
  rw [h]
  positivity

theorem coeff4_5_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_5 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_5 κ T (-(T * (1 + T)) / 2 + v) =
      1944 * v * T + 31704 * v + 38088 * r ^ 3 + 208212 * T * r ^ 2 + 307512 * T ^ 2 * r +
      136656 * T ^ 3 + 792 * κ * v * T + 15000 * κ * v + 10872 * κ * r ^ 3 + 65796 * κ * T
      * r ^ 2 + 99288 * κ * T ^ 2 * r + 44016 * κ * T ^ 3 + 384 * κ ^ 2 * v + 96 * κ ^ 2 *
      T ^ 2 + 960 * κ ^ 2 * T + 288 * κ ^ 2 := by
    unfold coeff4_5
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 6` in `sum4`. -/
def coeff4_6 (κ T τ : ℝ) : ℝ :=
  16 * T ^ 3 + 5244 * T ^ 2 + 208 * T * τ + 52656 * T + κ ^ 2 * (24 * T ^ 2 + 96 * T + 32 * τ
  + 24) + κ * (1392 * T ^ 2 + 112 * T * τ + 14640 * T + 5104 * τ + 4416) + 10080 * τ + 29148

theorem coeff4_6_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      42 * r ^ 3 + 7098 * r ^ 2 + 208 * r * v + 88704 * r + 10288 * v + 76776 + 14 * κ * r
      ^ 3 + 2324 * κ * r ^ 2 + 112 * κ * r * v + 30352 * κ * r + 5216 * κ * v + 15232 * κ
      + 28 * κ ^ 2 * r ^ 2 + 224 * κ ^ 2 * r + 32 * κ ^ 2 * v + 112 * κ ^ 2 := by
    unfold coeff4_6
    ring
  rw [h]
  positivity

theorem coeff4_6_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_6 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_6 κ T (-(T * (1 + T)) / 2 + v) =
      208 * v * T + 10080 * v + 29148 * r ^ 3 + 135060 * T * r ^ 2 + 182776 * T ^ 2 * r +
      76776 * T ^ 3 + 112 * κ * v * T + 5104 * κ * v + 4416 * κ * r ^ 3 + 25336 * κ * T *
      r ^ 2 + 36208 * κ * T ^ 2 * r + 15232 * κ * T ^ 3 + 32 * κ ^ 2 * v + 8 * κ ^ 2 * T ^
      2 + 80 * κ ^ 2 * T + 24 * κ ^ 2 := by
    unfold coeff4_6
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 7` in `sum4`. -/
def coeff4_7 (κ T τ : ℝ) : ℝ :=
  672 * T ^ 2 + 8 * T * τ + 16392 * T + κ * (96 * T ^ 2 + 8 * T * τ + 3336 * T + 1128 * τ +
  1080) + 1896 * τ + 15768

theorem coeff4_7_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_7 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_7 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 * r ^ 3 + 930 * r ^ 2 + 8 * r * v + 22488 * r + 1904 * v + 30928 + 1 * κ * r ^ 3 +
      258 * κ * r ^ 2 + 8 * κ * r * v + 6360 * κ * r + 1136 * κ * v + 3376 * κ := by
    unfold coeff4_7
    ring
  rw [h]
  positivity

theorem coeff4_7_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_7 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_7 κ T (-(T * (1 + T)) / 2 + v) =
      8 * v * T + 1896 * v + 15768 * r ^ 3 + 62748 * T * r ^ 2 + 77912 * T ^ 2 * r + 30928
      * T ^ 3 + 8 * κ * v * T + 1128 * κ * v + 1080 * κ * r ^ 3 + 6012 * κ * T * r ^ 2 +
      8312 * κ * T ^ 2 * r + 3376 * κ * T ^ 3 := by
    unfold coeff4_7
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 8` in `sum4`. -/
def coeff4_8 (κ T τ : ℝ) : ℝ :=
  36 * T ^ 2 + 3168 * T + κ * (432 * T + 144 * τ + 144) + 192 * τ + 5958

theorem coeff4_8_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_8 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_8 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      60 * r ^ 2 + 3720 * r + 192 * v + 8970 + 18 * κ * r ^ 2 + 792 * κ * r + 144 * κ * v
      + 432 * κ := by
    unfold coeff4_8
    ring
  rw [h]
  positivity

theorem coeff4_8_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_8 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_8 κ T (-(T * (1 + T)) / 2 + v) =
      192 * v + 5958 * r ^ 2 + 14988 * T * r + 8970 * T ^ 2 + 144 * κ * v + 144 * κ * r ^
      2 + 648 * κ * T * r + 432 * κ * T ^ 2 := by
    unfold coeff4_8
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 9` in `sum4`. -/
def coeff4_9 (κ T τ : ℝ) : ℝ :=
  344 * T + κ * (24 * T + 8 * τ + 8) + 8 * τ + 1528

theorem coeff4_9_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff4_9 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_9 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 * r ^ 2 + 364 * r + 8 * v + 1864 + 1 * κ * r ^ 2 + 44 * κ * r + 8 * κ * v + 24 * κ := by
    unfold coeff4_9
    ring
  rw [h]
  positivity

theorem coeff4_9_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff4_9 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_9 κ T (-(T * (1 + T)) / 2 + v) =
      8 * v + 1528 * r ^ 2 + 3396 * T * r + 1864 * T ^ 2 + 8 * κ * v + 8 * κ * r ^ 2 + 36
      * κ * T * r + 24 * κ * T ^ 2 := by
    unfold coeff4_9
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 10` in `sum4`. -/
def coeff4_10 (_κ T _τ : ℝ) : ℝ :=
  16 * T + 252

theorem coeff4_10_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff4_10 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_10 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      16 * r + 268 := by
    unfold coeff4_10
    ring
  rw [h]
  positivity

theorem coeff4_10_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff4_10 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_10 κ T (-(T * (1 + T)) / 2 + v) =
      16 * T + 252 := by
    unfold coeff4_10
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 11` in `sum4`. -/
def coeff4_11 (_κ _T _τ : ℝ) : ℝ :=
  24

theorem coeff4_11_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff4_11 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_11 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      24 := by
    unfold coeff4_11
    ring
  rw [h]
  positivity

theorem coeff4_11_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff4_11 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_11 κ T (-(T * (1 + T)) / 2 + v) =
      24 := by
    unfold coeff4_11
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 12` in `sum4`. -/
def coeff4_12 (_κ _T _τ : ℝ) : ℝ :=
  1

theorem coeff4_12_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff4_12 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff4_12 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 := by
    unfold coeff4_12
    ring
  rw [h]
  positivity

theorem coeff4_12_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff4_12 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff4_12 κ T (-(T * (1 + T)) / 2 + v) =
      1 := by
    unfold coeff4_12
    ring
  rw [h]
  positivity

theorem sum4_eq (a κ T τ : ℝ) : sum4 (2 + a) (1 + κ) T τ =
      coeff4_0 κ T τ + a ^ 1 * coeff4_1 κ T τ + a ^ 2 * coeff4_2 κ T τ + a ^ 3 * coeff4_3
      κ T τ + a ^ 4 * coeff4_4 κ T τ + a ^ 5 * coeff4_5 κ T τ + a ^ 6 * coeff4_6 κ T τ + a
      ^ 7 * coeff4_7 κ T τ + a ^ 8 * coeff4_8 κ T τ + a ^ 9 * coeff4_9 κ T τ + a ^ 10 *
      coeff4_10 κ T τ + a ^ 11 * coeff4_11 κ T τ + a ^ 12 * coeff4_12 κ T τ := by
  simp only [sum4, partX, partQ, partQsq, partR, coeff4_0, coeff4_1, coeff4_2, coeff4_3, coeff4_4,
    coeff4_5, coeff4_6, coeff4_7, coeff4_8, coeff4_9, coeff4_10, coeff4_11, coeff4_12]
  ring

theorem sum4_pos_of_one_le {a κ r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < sum4 (2 + a) (1 + κ) (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  rw [sum4_eq]
  have h0 := coeff4_0_of_one_le hκ hr hv
  have h1 := coeff4_1_of_one_le hκ hr hv
  have h2 := coeff4_2_of_one_le hκ hr hv
  have h3 := coeff4_3_of_one_le hκ hr hv
  have h4 := coeff4_4_of_one_le hκ hr hv
  have h5 := coeff4_5_of_one_le hκ hr hv
  have h6 := coeff4_6_of_one_le hκ hr hv
  have h7 := coeff4_7_of_one_le hκ hr hv
  have h8 := coeff4_8_of_one_le hκ hr hv
  have h9 := coeff4_9_of_one_le hκ hr hv
  have h10 := coeff4_10_of_one_le hκ hr hv
  have h11 := coeff4_11_of_one_le hκ hr hv
  have h12 := coeff4_12_of_one_le hκ hr hv
  positivity

theorem sum4_pos_of_le_one {a κ T r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv
    : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < sum4 (2 + a) (1 + κ) T (-(T * (1 + T)) / 2 + v) := by
  rw [sum4_eq]
  have h0 := coeff4_0_of_le_one hκ hT hr hv hTr
  have h1 := coeff4_1_of_le_one hκ hT hr hv hTr
  have h2 := coeff4_2_of_le_one hκ hT hr hv hTr
  have h3 := coeff4_3_of_le_one hκ hT hr hv hTr
  have h4 := coeff4_4_of_le_one hκ hT hr hv hTr
  have h5 := coeff4_5_of_le_one hκ hT hr hv hTr
  have h6 := coeff4_6_of_le_one hκ hT hr hv hTr
  have h7 := coeff4_7_of_le_one hκ hT hr hv hTr
  have h8 := coeff4_8_of_le_one hκ hT hr hv hTr
  have h9 := coeff4_9_of_le_one hκ hT hr hv hTr
  have h10 := coeff4_10_of_le_one hκ hT hr hv hTr
  have h11 := coeff4_11_of_le_one hκ hT hr hv hTr
  have h12 := coeff4_12_of_le_one hκ hT hr hv hTr
  positivity

/-! ### Five flavors -/

/-- The coefficient of `a ^ 0` in `sum5`. -/
def coeff5_0 (κ T τ : ℝ) : ℝ :=
  162 * T ^ 5 + 9720 * T ^ 4 + 3240 * T ^ 3 * τ + 60480 * T ^ 3 + 180 * T ^ 2 * τ ^ 2 + 40320
  * T ^ 2 * τ + 80640 * T ^ 2 + 5760 * T * τ ^ 2 + 80640 * T * τ + 23040 * T + 32 * κ ^ 5 + κ
  ^ 4 * (1440 * T + 1920 * τ + 320) + κ ^ 3 * (-1680 * T ^ 3 + 10080 * T ^ 2 + 10080 * T * τ +
  11520 * T + 3360 * τ ^ 2 + 15360 * τ + 1280) + κ ^ 2 * (-1440 * T ^ 4 - 120 * T ^ 3 * τ +
  8400 * T ^ 3 + 10080 * T ^ 2 * τ + 60480 * T ^ 2 + 2880 * T * τ ^ 2 + 60480 * T * τ + 34560
  * T + 160 * τ ^ 3 + 16800 * τ ^ 2 + 46080 * τ + 2560) + κ * (-90 * T ^ 5 + 1980 * T ^ 4 +
  1380 * T ^ 3 * τ + 53760 * T ^ 3 + 180 * T ^ 2 * τ ^ 2 + 40320 * T ^ 2 * τ + 120960 * T ^ 2
  + 8640 * T * τ ^ 2 + 120960 * T * τ + 46080 * T + 400 * τ ^ 3 + 26880 * τ ^ 2 + 61440 * τ +
  2560) + 160 * τ ^ 3 + 13440 * τ ^ 2 + 30720 * τ + 1024

theorem coeff5_0_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < coeff5_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_0 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      25 / 8 * r ^ 6 + 6351 / 8 * r ^ 5 + 105 / 2 * r ^ 4 * v + 487365 / 16 * r ^ 4 + 5970
      * r ^ 3 * v + 588695 / 2 * r ^ 3 + 240 * r ^ 2 * v ^ 2 + 88005 * r ^ 2 * v + 801765
      * r ^ 2 + 7320 * r * v ^ 2 + 253260 * r * v + 532170 * r + 160 * v ^ 3 + 18900 * v ^
      2 + 116640 * v + 39366 + 115 / 32 * κ * r ^ 6 + 765 / 2 * κ * r ^ 5 + 255 / 4 * κ *
      r ^ 4 * v + 299505 / 16 * κ * r ^ 4 + 5280 * κ * r ^ 3 * v + 277180 * κ * r ^ 3 +
      330 * κ * r ^ 2 * v ^ 2 + 105225 * κ * r ^ 2 * v + 1906305 / 2 * κ * r ^ 2 + 12000 *
      κ * r * v ^ 2 + 360240 * κ * r * v + 644760 * κ * r + 400 * κ * v ^ 3 + 34500 * κ *
      v ^ 2 + 153900 * κ * v + 5 / 16 * κ ^ 2 * r ^ 6 + 195 / 4 * κ ^ 2 * r ^ 5 + 15 / 2 *
      κ ^ 2 * r ^ 4 * v + 1950 * κ ^ 2 * r ^ 4 + 900 * κ ^ 2 * r ^ 3 * v + 68875 * κ ^ 2 *
      r ^ 3 + 60 * κ ^ 2 * r ^ 2 * v ^ 2 + 31920 * κ ^ 2 * r ^ 2 * v + 383325 * κ ^ 2 * r
      ^ 2 + 4080 * κ ^ 2 * r * v ^ 2 + 170520 * κ ^ 2 * r * v + 291660 * κ ^ 2 * r + 160 *
      κ ^ 2 * v ^ 3 + 19200 * κ ^ 2 * v ^ 2 + 77640 * κ ^ 2 * v + 105 / 2 * κ ^ 3 * r ^ 4
      + 1680 * κ ^ 3 * r ^ 3 + 840 * κ ^ 3 * r ^ 2 * v + 53580 * κ ^ 3 * r ^ 2 + 26880 * κ
      ^ 3 * r * v + 63360 * κ ^ 3 * r + 3360 * κ ^ 3 * v ^ 2 + 18720 * κ ^ 3 * v + 240 * κ
      ^ 4 * r ^ 2 + 6240 * κ ^ 4 * r + 1920 * κ ^ 4 * v + 2 * (κ * (4 * κ ^ 2 - 10 * κ -
      70) ^ 2 + 20 * κ ^ 3 + 2380 * κ ^ 2 + 13325 * κ) := by
    unfold coeff5_0
    ring
  rw [h]
  positivity

theorem coeff5_0_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < coeff5_0 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_0 κ T (-(T * (1 + T)) / 2 + v) =
      1 + 160 * v ^ 3 + 13440 * v ^ 2 * r ^ 2 + 32400 * v ^ 2 * T * r + 18900 * v ^ 2 * T
      ^ 2 + 30720 * v * r ^ 4 + 190080 * v * T * r ^ 3 + 407160 * v * T ^ 2 * r ^ 2 +
      364500 * v * T ^ 3 * r + 116640 * v * T ^ 4 + 1023 * r ^ 6 + 13818 * T * r ^ 5 +
      82065 * T ^ 2 * r ^ 4 + 218680 * T ^ 3 * r ^ 3 + 280650 * T ^ 4 * r ^ 2 + 170580 * T
      ^ 5 * r + 39365 * T ^ 6 + 400 * κ * v ^ 3 + 26880 * κ * v ^ 2 * r ^ 2 + 61800 * κ *
      v ^ 2 * T * r + 34500 * κ * v ^ 2 * T ^ 2 + 61440 * κ * v * r ^ 4 + 339840 * κ * v *
      T * r ^ 3 + 655980 * κ * v * T ^ 2 * r ^ 2 + 531360 * κ * v * T ^ 3 * r + 153900 * κ
      * v * T ^ 4 + 2560 * κ * r ^ 6 + 30720 * κ * T * r ^ 5 + 115230 * κ * T ^ 2 * r ^ 4
      + 193590 * κ * T ^ 3 * r ^ 3 + 150255 * κ * T ^ 4 * r ^ 2 + 43740 * κ * T ^ 5 * r +
      160 * κ ^ 2 * v ^ 3 + 16800 * κ ^ 2 * v ^ 2 * r ^ 2 + 36240 * κ ^ 2 * v ^ 2 * T * r
      + 19200 * κ ^ 2 * v ^ 2 * T ^ 2 + 46080 * κ ^ 2 * v * r ^ 4 + 228000 * κ ^ 2 * v * T
      * r ^ 3 + 398040 * κ ^ 2 * v * T ^ 2 * r ^ 2 + 293640 * κ ^ 2 * v * T ^ 3 * r +
      77640 * κ ^ 2 * v * T ^ 4 + 2560 * κ ^ 2 * r ^ 6 + 26880 * κ ^ 2 * T * r ^ 5 + 99840
      * κ ^ 2 * T ^ 2 * r ^ 4 + 163980 * κ ^ 2 * T ^ 3 * r ^ 3 + 122460 * κ ^ 2 * T ^ 4 *
      r ^ 2 + 34020 * κ ^ 2 * T ^ 5 * r + 3360 * κ ^ 3 * v ^ 2 + 15360 * κ ^ 3 * v * r ^ 2
      + 37440 * κ ^ 3 * v * T * r + 18720 * κ ^ 3 * v * T ^ 2 + 1280 * κ ^ 3 * r ^ 4 +
      8960 * κ ^ 3 * T * r ^ 3 + 18280 * κ ^ 3 * T ^ 2 * r ^ 2 + 9760 * κ ^ 3 * T ^ 3 * r
      + 1920 * κ ^ 4 * v + 320 * κ ^ 4 * r ^ 2 + 1120 * κ ^ 4 * T * r + 32 * κ ^ 5 * r ^ 2
      + 64 * κ ^ 5 * T * r + T ^ 2 * (2 * (κ * (4 * κ ^ 2 - 10 * κ - 70) ^ 2 + 20 * κ ^ 3
      + 2380 * κ ^ 2 + 13325 * κ)) := by
    unfold coeff5_0
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 1` in `sum5`. -/
def coeff5_1 (κ T τ : ℝ) : ℝ :=
  270 * T ^ 5 + 34110 * T ^ 4 + 7410 * T ^ 3 * τ + 325920 * T ^ 3 + 160 * T ^ 2 * τ ^ 2 +
  170240 * T ^ 2 * τ + 589120 * T ^ 2 + 16480 * T * τ ^ 2 + 499520 * T * τ + 213760 * T + κ ^
  4 * (3280 * T + 2240 * τ + 720) + κ ^ 3 * (-2240 * T ^ 3 + 35840 * T ^ 2 + 24640 * T * τ +
  46400 * T + 4480 * τ ^ 2 + 44800 * τ + 5760) + κ ^ 2 * (-2320 * T ^ 4 - 60 * T ^ 3 * τ +
  44800 * T ^ 3 + 27440 * T ^ 2 * τ + 290640 * T ^ 2 + 4640 * T * τ ^ 2 + 223440 * T * τ +
  199680 * T + 80 * τ ^ 3 + 39200 * τ ^ 2 + 215040 * τ + 17280) + κ * (-80 * T ^ 5 + 10480 * T
  ^ 4 + 3120 * T ^ 3 * τ + 261520 * T ^ 3 + 160 * T ^ 2 * τ ^ 2 + 140000 * T ^ 2 * τ + 732480
  * T ^ 2 + 18240 * T * τ ^ 2 + 598080 * T * τ + 346880 * T + 320 * τ ^ 3 + 92960 * τ ^ 2 +
  394240 * τ + 23040) + 200 * τ ^ 3 + 64960 * τ ^ 2 + 250880 * τ + 11520

theorem coeff5_1_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_1 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      185 / 64 * r ^ 6 + 25315 / 16 * r ^ 5 + 395 / 8 * r ^ 4 * v + 729905 / 8 * r ^ 4 +
      12785 * r ^ 3 * v + 4801415 / 4 * r ^ 3 + 235 * r ^ 2 * v ^ 2 + 300150 * r ^ 2 * v +
      17021745 / 4 * r ^ 2 + 18300 * r * v ^ 2 + 1233630 * r * v + 3575745 * r + 200 * v ^
      3 + 81000 * v ^ 2 + 765450 * v + 328050 + 25 / 8 * κ * r ^ 6 + 1475 / 2 * κ * r ^ 5
      + 55 * κ * r ^ 4 * v + 51585 * κ * r ^ 4 + 9160 * κ * r ^ 3 * v + 968410 * κ * r ^ 3
      + 280 * κ * r ^ 2 * v ^ 2 + 275440 * κ * r ^ 2 * v + 4359930 * κ * r ^ 2 + 20960 * κ
      * r * v ^ 2 + 1402320 * κ * r * v + 4053240 * κ * r + 320 * κ * v ^ 3 + 110400 * κ *
      v ^ 2 + 913680 * κ * v + 349920 * κ + 5 / 32 * κ ^ 2 * r ^ 6 + 595 / 8 * κ ^ 2 * r ^
      5 + 15 / 4 * κ ^ 2 * r ^ 4 * v + 18825 / 4 * κ ^ 2 * r ^ 4 + 1250 * κ ^ 2 * r ^ 3 *
      v + 389675 / 2 * κ ^ 2 * r ^ 3 + 30 * κ ^ 2 * r ^ 2 * v ^ 2 + 62860 * κ ^ 2 * r ^ 2
      * v + 2751625 / 2 * κ ^ 2 * r ^ 2 + 5240 * κ ^ 2 * r * v ^ 2 + 486860 * κ ^ 2 * r *
      v + 1578630 * κ ^ 2 * r + 80 * κ ^ 2 * v ^ 3 + 43600 * κ ^ 2 * v ^ 2 + 378420 * κ ^
      2 * v + 127980 * κ ^ 2 + 70 * κ ^ 3 * r ^ 4 + 3640 * κ ^ 3 * r ^ 3 + 1120 * κ ^ 3 *
      r ^ 2 * v + 126280 * κ ^ 3 * r ^ 2 + 47040 * κ ^ 3 * r * v + 237920 * κ ^ 3 * r +
      4480 * κ ^ 3 * v ^ 2 + 60480 * κ ^ 3 * v + 20800 * κ ^ 3 + 280 * κ ^ 4 * r ^ 2 +
      8880 * κ ^ 4 * r + 2240 * κ ^ 4 * v + 1760 * κ ^ 4 := by
    unfold coeff5_1
    ring
  rw [h]
  positivity

theorem coeff5_1_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_1 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_1 κ T (-(T * (1 + T)) / 2 + v) =
      200 * v ^ 3 + 64960 * v ^ 2 * r ^ 2 + 146100 * v ^ 2 * T * r + 81000 * v ^ 2 * T ^ 2
      + 250880 * v * r ^ 4 + 1438080 * v * T * r ^ 3 + 2897910 * v * T ^ 2 * r ^ 2 +
      2476170 * v * T ^ 3 * r + 765450 * v * T ^ 4 + 11520 * r ^ 6 + 157440 * T * r ^ 5 +
      844560 * T ^ 2 * r ^ 4 + 2061855 * T ^ 3 * r ^ 3 + 2489535 * T ^ 4 * r ^ 2 + 1454355
      * T ^ 5 * r + 328050 * T ^ 6 + 320 * κ * v ^ 3 + 92960 * κ * v ^ 2 * r ^ 2 + 203680
      * κ * v ^ 2 * T * r + 110400 * κ * v ^ 2 * T ^ 2 + 394240 * κ * v * r ^ 4 + 2082080
      * κ * v * T * r ^ 3 + 3909840 * κ * v * T ^ 2 * r ^ 2 + 3135600 * κ * v * T ^ 3 * r
      + 913680 * κ * v * T ^ 4 + 23040 * κ * r ^ 5 + 264960 * κ * T * r ^ 4 + 1089000 * κ
      * T ^ 2 * r ^ 3 + 1851120 * κ * T ^ 3 * r ^ 2 + 1351080 * κ * T ^ 4 * r + 349920 * κ
      * T ^ 5 + 80 * κ ^ 2 * v ^ 3 + 39200 * κ ^ 2 * v ^ 2 * r ^ 2 + 82920 * κ ^ 2 * v ^ 2
      * T * r + 43600 * κ ^ 2 * v ^ 2 * T ^ 2 + 215040 * κ ^ 2 * v * r ^ 4 + 1044400 * κ ^
      2 * v * T * r ^ 3 + 1826620 * κ ^ 2 * v * T ^ 2 * r ^ 2 + 1375620 * κ ^ 2 * v * T ^
      3 * r + 378420 * κ ^ 2 * v * T ^ 4 + 17280 * κ ^ 2 * r ^ 6 + 195840 * κ ^ 2 * T * r
      ^ 5 + 801200 * κ ^ 2 * T ^ 2 * r ^ 4 + 1532110 * κ ^ 2 * T ^ 3 * r ^ 3 + 1484410 * κ
      ^ 2 * T ^ 4 * r ^ 2 + 702930 * κ ^ 2 * T ^ 5 * r + 127980 * κ ^ 2 * T ^ 6 + 4480 * κ
      ^ 3 * v ^ 2 + 44800 * κ ^ 3 * v * r ^ 2 + 109760 * κ ^ 3 * v * T * r + 60480 * κ ^ 3
      * v * T ^ 2 + 5760 * κ ^ 3 * r ^ 4 + 47040 * κ ^ 3 * T * r ^ 3 + 108800 * κ ^ 3 * T
      ^ 2 * r ^ 2 + 87200 * κ ^ 3 * T ^ 3 * r + 20800 * κ ^ 3 * T ^ 4 + 2240 * κ ^ 4 * v +
      720 * κ ^ 4 * r ^ 2 + 3600 * κ ^ 4 * T * r + 1760 * κ ^ 4 * T ^ 2 := by
    unfold coeff5_1
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 2` in `sum5`. -/
def coeff5_2 (κ T τ : ℝ) : ℝ :=
  180 * T ^ 5 + 47880 * T ^ 4 + 6210 * T ^ 3 * τ + 745380 * T ^ 3 + 40 * T ^ 2 * τ ^ 2 +
  292280 * T ^ 2 * τ + 1896400 * T ^ 2 + 17040 * T * τ ^ 2 + 1333200 * T * τ + 895680 * T + κ
  ^ 4 * (1920 * T + 960 * τ + 480) + κ ^ 3 * (-1200 * T ^ 3 + 51200 * T ^ 2 + 22800 * T * τ +
  74880 * T + 2400 * τ ^ 2 + 55040 * τ + 10320) + κ ^ 2 * (-1200 * T ^ 4 + 87600 * T ^ 3 +
  29600 * T ^ 2 * τ + 606000 * T ^ 2 + 2400 * T * τ ^ 2 + 351600 * T * τ + 500400 * T + 36800
  * τ ^ 2 + 436800 * τ + 50400) + κ * (-20 * T ^ 5 + 18180 * T ^ 4 + 2410 * T ^ 3 * τ + 543780
  * T ^ 3 + 40 * T ^ 2 * τ ^ 2 + 200480 * T ^ 2 * τ + 1955400 * T ^ 2 + 13440 * T * τ ^ 2 +
  1278600 * T * τ + 1164480 * T + 40 * τ ^ 3 + 130040 * τ ^ 2 + 1117440 * τ + 93120) + 40 * τ
  ^ 3 + 128840 * τ ^ 2 + 912640 * τ + 59520

theorem coeff5_2_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_2 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      45 / 64 * r ^ 6 + 20055 / 16 * r ^ 5 + 95 / 8 * r ^ 4 * v + 931845 / 8 * r ^ 4 +
      10765 * r ^ 3 * v + 8584335 / 4 * r ^ 3 + 55 * r ^ 2 * v ^ 2 + 433630 * r ^ 2 * v +
      40235805 / 4 * r ^ 2 + 17420 * r * v ^ 2 + 2631150 * r * v + 10829295 * r + 40 * v ^
      3 + 145800 * v ^ 2 + 2252610 * v + 1246590 + 45 / 64 * κ * r ^ 6 + 8355 / 16 * κ * r
      ^ 5 + 95 / 8 * κ * r ^ 4 * v + 488745 / 8 * κ * r ^ 4 + 6065 * κ * r ^ 3 * v +
      6060735 / 4 * κ * r ^ 3 + 55 * κ * r ^ 2 * v ^ 2 + 311830 * κ * r ^ 2 * v + 35290305
      / 4 * κ * r ^ 2 + 13820 * κ * r * v ^ 2 + 2376750 * κ * r * v + 10885995 * κ * r +
      40 * κ * v ^ 3 + 143400 * κ * v ^ 2 + 2312010 * κ * v + 1319490 * κ + 75 / 2 * κ ^ 2
      * r ^ 5 + 9225 / 2 * κ ^ 2 * r ^ 4 + 600 * κ ^ 2 * r ^ 3 * v + 247050 * κ ^ 2 * r ^
      3 + 51400 * κ ^ 2 * r ^ 2 * v + 2184450 * κ ^ 2 * r ^ 2 + 2400 * κ ^ 2 * r * v ^ 2 +
      602000 * κ ^ 2 * r * v + 3411000 * κ ^ 2 * r + 39200 * κ ^ 2 * v ^ 2 + 739600 * κ ^
      2 * v + 464400 * κ ^ 2 + 75 / 2 * κ ^ 3 * r ^ 4 + 3150 * κ ^ 3 * r ^ 3 + 600 * κ ^ 3
      * r ^ 2 * v + 128730 * κ ^ 3 * r ^ 2 + 34800 * κ ^ 3 * r * v + 333480 * κ ^ 3 * r +
      2400 * κ ^ 3 * v ^ 2 + 73040 * κ ^ 3 * v + 59760 * κ ^ 3 + 120 * κ ^ 4 * r ^ 2 +
      4320 * κ ^ 4 * r + 960 * κ ^ 4 * v + 1440 * κ ^ 4 := by
    unfold coeff5_2
    ring
  rw [h]
  positivity

theorem coeff5_2_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_2 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_2 κ T (-(T * (1 + T)) / 2 + v) =
      40 * v ^ 3 + 128840 * v ^ 2 * r ^ 2 + 274660 * v ^ 2 * T * r + 145800 * v ^ 2 * T ^
      2 + 912640 * v * r ^ 4 + 4854920 * v * T * r ^ 3 + 9235350 * v * T ^ 2 * r ^ 2 +
      7545690 * v * T ^ 3 * r + 2252610 * v * T ^ 4 + 59520 * r ^ 6 + 796480 * T * r ^ 5 +
      3895290 * T ^ 2 * r ^ 4 + 8808075 * T ^ 3 * r ^ 3 + 10063845 * T ^ 4 * r ^ 2 +
      5660685 * T ^ 5 * r + 1246590 * T ^ 6 + 40 * κ * v ^ 3 + 130040 * κ * v ^ 2 * r ^ 2
      + 273460 * κ * v ^ 2 * T * r + 143400 * κ * v ^ 2 * T ^ 2 + 1117440 * κ * v * r ^ 4
      + 5618320 * κ * v * T * r ^ 3 + 10207350 * κ * v * T ^ 2 * r ^ 2 + 8018490 * κ * v *
      T ^ 3 * r + 2312010 * κ * v * T ^ 4 + 93120 * κ * r ^ 6 + 1164480 * κ * T * r ^ 5 +
      5215490 * κ * T ^ 2 * r ^ 4 + 10952175 * κ * T ^ 3 * r ^ 3 + 11767545 * κ * T ^ 4 *
      r ^ 2 + 6278985 * κ * T ^ 5 * r + 1319490 * κ * T ^ 6 + 2400 * κ ^ 2 * v ^ 2 * T +
      36800 * κ ^ 2 * v ^ 2 + 436800 * κ ^ 2 * v * r ^ 3 + 1625200 * κ ^ 2 * v * T * r ^ 2
      + 1930400 * κ ^ 2 * v * T ^ 2 * r + 739600 * κ ^ 2 * v * T ^ 3 + 50400 * κ ^ 2 * r ^
      5 + 534000 * κ ^ 2 * T * r ^ 4 + 1853000 * κ ^ 2 * T ^ 2 * r ^ 3 + 2775000 * κ ^ 2 *
      T ^ 3 * r ^ 2 + 1869400 * κ ^ 2 * T ^ 4 * r + 464400 * κ ^ 2 * T ^ 5 + 2400 * κ ^ 3
      * v ^ 2 + 55040 * κ ^ 3 * v * r ^ 2 + 130480 * κ ^ 3 * v * T * r + 73040 * κ ^ 3 * v
      * T ^ 2 + 10320 * κ ^ 3 * r ^ 4 + 88640 * κ ^ 3 * T * r ^ 3 + 216880 * κ ^ 3 * T ^ 2
      * r ^ 2 + 197720 * κ ^ 3 * T ^ 3 * r + 59760 * κ ^ 3 * T ^ 4 + 960 * κ ^ 4 * v + 480
      * κ ^ 4 * r ^ 2 + 2400 * κ ^ 4 * T * r + 1440 * κ ^ 4 * T ^ 2 := by
    unfold coeff5_2
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 3` in `sum5`. -/
def coeff5_3 (κ T τ : ℝ) : ℝ :=
  60 * T ^ 5 + 34950 * T ^ 4 + 2500 * T ^ 3 * τ + 944800 * T ^ 3 + 263940 * T ^ 2 * τ +
  3537180 * T ^ 2 + 7800 * T * τ ^ 2 + 2005980 * T * τ + 2238720 * T + κ ^ 4 * (320 * T + 160
  * τ + 80) + κ ^ 3 * (-320 * T ^ 3 + 36480 * T ^ 2 + 10880 * T * τ + 61440 * T + 640 * τ ^ 2
  + 37120 * τ + 9280) + κ ^ 2 * (-200 * T ^ 4 + 87840 * T ^ 3 + 15600 * T ^ 2 * τ + 717960 * T
  ^ 2 + 400 * T * τ ^ 2 + 313760 * T * τ + 714120 * T + 17520 * τ ^ 2 + 516960 * τ + 82920) +
  κ * (14400 * T ^ 4 + 800 * T ^ 3 * τ + 627760 * T ^ 3 + 152640 * T ^ 2 * τ + 3036720 * T ^ 2
  + 4000 * T * τ ^ 2 + 1565120 * T * τ + 2304400 * T + 97280 * τ ^ 2 + 1860800 * τ + 222880) +
  135000 * τ ^ 2 + 1948160 * τ + 187040

theorem coeff5_3_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_3 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      3955 / 8 * r ^ 5 + 330145 / 4 * r ^ 4 + 4450 * r ^ 3 * v + 2215020 * r ^ 3 + 346140
      * r ^ 2 * v + 28018425 / 2 * r ^ 2 + 7800 * r * v ^ 2 + 3239760 * r * v + 19591470 *
      r + 142800 * v ^ 2 + 3934980 * v + 2864970 + 325 / 2 * κ * r ^ 5 + 79725 / 2 * κ * r
      ^ 4 + 1800 * κ * r ^ 3 * v + 1393560 * κ * r ^ 3 + 200360 * κ * r ^ 2 * v + 10568460
      * κ * r ^ 2 + 4000 * κ * r * v ^ 2 + 2371200 * κ * r * v + 16891920 * κ * r + 101280
      * κ * v ^ 2 + 3376800 * κ * v + 2728080 * κ + 25 / 4 * κ ^ 2 * r ^ 5 + 2280 * κ ^ 2
      * r ^ 4 + 100 * κ ^ 2 * r ^ 3 * v + 182760 * κ ^ 2 * r ^ 3 + 22080 * κ ^ 2 * r ^ 2 *
      v + 2038390 * κ ^ 2 * r ^ 2 + 400 * κ ^ 2 * r * v ^ 2 + 433760 * κ ^ 2 * r * v +
      4094400 * κ ^ 2 * r + 17920 * κ ^ 2 * v ^ 2 + 810480 * κ ^ 2 * v + 774240 * κ ^ 2 +
      10 * κ ^ 3 * r ^ 4 + 1440 * κ ^ 3 * r ^ 3 + 160 * κ ^ 3 * r ^ 2 * v + 72560 * κ ^ 3
      * r ^ 2 + 14080 * κ ^ 3 * r * v + 239360 * κ ^ 3 * r + 640 * κ ^ 3 * v ^ 2 + 46720 *
      κ ^ 3 * v + 59520 * κ ^ 3 + 20 * κ ^ 4 * r ^ 2 + 720 * κ ^ 4 * r + 160 * κ ^ 4 * v +
      240 * κ ^ 4 := by
    unfold coeff5_3
    ring
  rw [h]
  positivity

theorem coeff5_3_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_3 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_3 κ T (-(T * (1 + T)) / 2 + v) =
      7800 * v ^ 2 * T + 135000 * v ^ 2 + 1948160 * v * r ^ 3 + 7715460 * v * T * r ^ 2 +
      9707580 * v * T ^ 2 * r + 3934980 * v * T ^ 3 + 187040 * r ^ 5 + 2199840 * T * r ^ 4
      + 8522820 * T ^ 2 * r ^ 3 + 14119110 * T ^ 3 * r ^ 2 + 10473300 * T ^ 4 * r +
      2864970 * T ^ 5 + 4000 * κ * v ^ 2 * T + 97280 * κ * v ^ 2 + 1860800 * κ * v * r ^ 3
      + 7050240 * κ * v * T * r ^ 2 + 8569440 * κ * v * T ^ 2 * r + 3376800 * κ * v * T ^
      3 + 222880 * κ * r ^ 5 + 2488400 * κ * T * r ^ 4 + 9072880 * κ * T ^ 2 * r ^ 3 +
      14335560 * κ * T ^ 3 * r ^ 2 + 10255680 * κ * T ^ 4 * r + 2728080 * κ * T ^ 5 + 400
      * κ ^ 2 * v ^ 2 * T + 17520 * κ ^ 2 * v ^ 2 + 516960 * κ ^ 2 * v * r ^ 3 + 1847120 *
      κ ^ 2 * v * T * r ^ 2 + 2141040 * κ ^ 2 * v * T ^ 2 * r + 810480 * κ ^ 2 * v * T ^ 3
      + 82920 * κ ^ 2 * r ^ 5 + 870240 * κ ^ 2 * T * r ^ 4 + 2958740 * κ ^ 2 * T ^ 2 * r ^
      3 + 4416000 * κ ^ 2 * T ^ 3 * r ^ 2 + 3018720 * κ ^ 2 * T ^ 4 * r + 774240 * κ ^ 2 *
      T ^ 5 + 640 * κ ^ 3 * v ^ 2 + 37120 * κ ^ 3 * v * r ^ 2 + 84480 * κ ^ 3 * v * T * r
      + 46720 * κ ^ 3 * v * T ^ 2 + 9280 * κ ^ 3 * r ^ 4 + 80000 * κ ^ 3 * T * r ^ 3 +
      196960 * κ ^ 3 * T ^ 2 * r ^ 2 + 185600 * κ ^ 3 * T ^ 3 * r + 59520 * κ ^ 3 * T ^ 4
      + 160 * κ ^ 4 * v + 80 * κ ^ 4 * r ^ 2 + 400 * κ ^ 4 * T * r + 240 * κ ^ 4 * T ^ 2 := by
    unfold coeff5_3
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 4` in `sum5`. -/
def coeff5_4 (κ T τ : ℝ) : ℝ :=
  10 * T ^ 5 + 14500 * T ^ 4 + 500 * T ^ 3 * τ + 728790 * T ^ 3 + 136300 * T ^ 2 * τ + 4230660
  * T ^ 2 + 1600 * T * τ ^ 2 + 1871460 * T * τ + 3713770 * T + κ ^ 3 * (-40 * T ^ 3 + 14160 *
  T ^ 2 + 2960 * T * τ + 26720 * T + 80 * τ ^ 2 + 14160 * τ + 4320) + κ ^ 2 * (49880 * T ^ 3 +
  4000 * T ^ 2 * τ + 532320 * T ^ 2 + 178520 * T * τ + 639840 * T + 4240 * τ ^ 2 + 400320 * τ
  + 84240) + κ * (5850 * T ^ 4 + 100 * T ^ 3 * τ + 436910 * T ^ 3 + 66700 * T ^ 2 * τ +
  3043140 * T ^ 2 + 400 * T * τ ^ 2 + 1225040 * T * τ + 2996880 * T + 43780 * τ ^ 2 + 2053440
  * τ + 350730) + 80420 * τ ^ 2 + 2706360 * τ + 399060

theorem coeff5_4_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_4 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      195 / 2 * r ^ 5 + 564905 / 16 * r ^ 4 + 900 * r ^ 3 * v + 2919895 / 2 * r ^ 3 +
      166305 * r ^ 2 * v + 25607355 / 2 * r ^ 2 + 1600 * r * v ^ 2 + 2552460 * r * v +
      23652000 * r + 82020 * v ^ 2 + 4550580 * v + 4454190 + 75 / 4 * κ * r ^ 5 + 246645 /
      16 * κ * r ^ 4 + 200 * κ * r ^ 3 * v + 827565 * κ * r ^ 3 + 80045 * κ * r ^ 2 * v +
      8400060 * κ * r ^ 2 + 400 * κ * r * v ^ 2 + 1578840 * κ * r * v + 17201250 * κ * r +
      44180 * κ * v ^ 2 + 3256920 * κ * v + 3532410 * κ + 2265 / 4 * κ ^ 2 * r ^ 4 + 85845
      * κ ^ 2 * r ^ 3 + 5060 * κ ^ 2 * r ^ 2 * v + 1242555 * κ ^ 2 * r ^ 2 + 207720 * κ ^
      2 * r * v + 3103500 * κ ^ 2 * r + 4240 * κ ^ 2 * v ^ 2 + 574360 * κ ^ 2 * v + 727680
      * κ ^ 2 + 5 / 4 * κ ^ 3 * r ^ 4 + 380 * κ ^ 3 * r ^ 3 + 20 * κ ^ 3 * r ^ 2 * v +
      24060 * κ ^ 3 * r ^ 2 + 3360 * κ ^ 3 * r * v + 94360 * κ ^ 3 * r + 80 * κ ^ 3 * v ^
      2 + 16960 * κ ^ 3 * v + 28120 * κ ^ 3 := by
    unfold coeff5_4
    ring
  rw [h]
  positivity

theorem coeff5_4_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_4 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_4 κ T (-(T * (1 + T)) / 2 + v) =
      1600 * v ^ 2 * T + 80420 * v ^ 2 + 2706360 * v * r ^ 3 + 9910120 * v * T * r ^ 2 +
      11755440 * v * T ^ 2 * r + 4550580 * v * T ^ 3 + 399060 * r ^ 5 + 4355890 * T * r ^
      4 + 15394815 * T ^ 2 * r ^ 3 + 23805225 * T ^ 3 * r ^ 2 + 16821270 * T ^ 4 * r +
      4454190 * T ^ 5 + 400 * κ * v ^ 2 * T + 43780 * κ * v ^ 2 + 2053440 * κ * v * r ^ 3
      + 7341580 * κ * v * T * r ^ 2 + 8545360 * κ * v * T ^ 2 * r + 3256920 * κ * v * T ^
      3 + 350730 * κ * r ^ 5 + 3723810 * κ * T * r ^ 4 + 12802785 * κ * T ^ 2 * r ^ 3 +
      19385825 * κ * T ^ 3 * r ^ 2 + 13488480 * κ * T ^ 4 * r + 3532410 * κ * T ^ 5 + 4240
      * κ ^ 2 * v ^ 2 + 400320 * κ ^ 2 * v * r ^ 2 + 974920 * κ ^ 2 * v * T * r + 574360 *
      κ ^ 2 * v * T ^ 2 + 84240 * κ ^ 2 * r ^ 4 + 776640 * κ ^ 2 * T * r ^ 3 + 2068440 * κ
      ^ 2 * T ^ 2 * r ^ 2 + 2104660 * κ ^ 2 * T ^ 3 * r + 727680 * κ ^ 2 * T ^ 4 + 80 * κ
      ^ 3 * v ^ 2 + 14160 * κ ^ 3 * v * r ^ 2 + 31200 * κ ^ 3 * v * T * r + 16960 * κ ^ 3
      * v * T ^ 2 + 4320 * κ ^ 3 * r ^ 4 + 36920 * κ ^ 3 * T * r ^ 3 + 90460 * κ ^ 3 * T ^
      2 * r ^ 2 + 85960 * κ ^ 3 * T ^ 3 * r + 28120 * κ ^ 3 * T ^ 4 := by
    unfold coeff5_4
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 5` in `sum5`. -/
def coeff5_5 (κ T τ : ℝ) : ℝ :=
  T ^ 5 + 3465 * T ^ 4 + 40 * T ^ 3 * τ + 354540 * T ^ 3 + 41200 * T ^ 2 * τ + 3393840 * T ^ 2
  + 120 * T * τ ^ 2 + 1123890 * T * τ + 4304745 * T + κ ^ 3 * (2880 * T ^ 2 + 480 * T * τ +
  5760 * T + 2880 * τ + 960) + κ ^ 2 * (16200 * T ^ 3 + 400 * T ^ 2 * τ + 257880 * T ^ 2 +
  68580 * T * τ + 372960 * T + 400 * τ ^ 2 + 211080 * τ + 54360) + κ * (1200 * T ^ 4 + 186480
  * T ^ 3 + 17440 * T ^ 2 * τ + 2055360 * T ^ 2 + 646560 * T * τ + 2705760 * T + 12640 * τ ^ 2
  + 1613280 * τ + 380880) + 27520 * τ ^ 2 + 2565660 * τ + 611049

theorem coeff5_5_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_5 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      63 / 8 * r ^ 5 + 73935 / 8 * r ^ 4 + 70 * r ^ 3 * v + 2561865 / 4 * r ^ 3 + 48830 *
      r ^ 2 * v + 32338215 / 4 * r ^ 2 + 120 * r * v ^ 2 + 1344370 * r * v + 20152395 * r
      + 27640 * v ^ 2 + 3675510 * v + 4964490 + 7155 / 2 * κ * r ^ 4 + 327960 * κ * r ^ 3
      + 20600 * κ * r ^ 2 * v + 4668660 * κ * r ^ 2 + 744640 * κ * r * v + 12329280 * κ *
      r + 12640 * κ * v ^ 2 + 2252000 * κ * v + 3065040 * κ + 225 / 4 * κ ^ 2 * r ^ 4 +
      52245 / 2 * κ ^ 2 * r ^ 3 + 500 * κ ^ 2 * r ^ 2 * v + 1033875 / 2 * κ ^ 2 * r ^ 2 +
      71380 * κ ^ 2 * r * v + 1566090 * κ ^ 2 * r + 400 * κ ^ 2 * v ^ 2 + 279260 * κ ^ 2 *
      v + 421740 * κ ^ 2 + 60 * κ ^ 3 * r ^ 3 + 4500 * κ ^ 3 * r ^ 2 + 480 * κ ^ 3 * r * v
      + 19440 * κ ^ 3 * r + 3360 * κ ^ 3 * v + 6240 * κ ^ 3 := by
    unfold coeff5_5
    ring
  rw [h]
  positivity

theorem coeff5_5_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_5 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_5 κ T (-(T * (1 + T)) / 2 + v) =
      120 * v ^ 2 * T + 27520 * v ^ 2 + 2565660 * v * r ^ 3 + 8793350 * v * T * r ^ 2 +
      9903280 * v * T ^ 2 * r + 3675510 * v * T ^ 3 + 611049 * r ^ 5 + 6077160 * T * r ^ 4
      + 19754095 * T ^ 2 * r ^ 3 + 28695600 * T ^ 3 * r ^ 2 + 19372095 * T ^ 4 * r +
      4964490 * T ^ 5 + 12640 * κ * v ^ 2 + 4800 * κ * v * T ^ 2 + 633920 * κ * v * T +
      1613280 * κ * v + 380880 * κ * r ^ 4 + 3422640 * κ * T * r ^ 3 + 8911240 * κ * T ^ 2
      * r ^ 2 + 8938880 * κ * T ^ 3 * r + 3065040 * κ * T ^ 4 + 400 * κ ^ 2 * v ^ 2 +
      68180 * κ ^ 2 * v * T + 211080 * κ ^ 2 * v + 54360 * κ ^ 2 * r ^ 4 + 484860 * κ ^ 2
      * T * r ^ 3 + 1246570 * κ ^ 2 * T ^ 2 * r ^ 2 + 1237910 * κ ^ 2 * T ^ 3 * r + 421740
      * κ ^ 2 * T ^ 4 + 480 * κ ^ 3 * v * T + 2880 * κ ^ 3 * v + 960 * κ ^ 3 * r ^ 3 +
      7200 * κ ^ 3 * T * r ^ 2 + 12720 * κ ^ 3 * T ^ 2 * r + 6240 * κ ^ 3 * T ^ 3 := by
    unfold coeff5_5
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 6` in `sum5`. -/
def coeff5_6 (κ T τ : ℝ) : ℝ :=
  450 * T ^ 4 + 109160 * T ^ 3 + 7080 * T ^ 2 * τ + 1857420 * T ^ 2 + 437970 * T * τ + 3575520
  * T + κ ^ 3 * (240 * T ^ 2 + 40 * T * τ + 480 * T + 240 * τ + 80) + κ ^ 2 * (2800 * T ^ 3 +
  83040 * T ^ 2 + 18040 * T * τ + 140880 * T + 74640 * τ + 22080) + κ * (100 * T ^ 4 + 47560 *
  T ^ 3 + 2880 * T ^ 2 * τ + 943980 * T ^ 2 + 235330 * T * τ + 1746840 * T + 2480 * τ ^ 2 +
  944220 * τ + 291480) + 5280 * τ ^ 2 + 1693860 * τ + 692110

theorem coeff5_6_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_6 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      2835 / 2 * r ^ 4 + 753905 / 4 * r ^ 3 + 8400 * r ^ 2 * v + 14439555 / 4 * r ^ 2 +
      478530 * r * v + 12488385 * r + 5280 * v ^ 2 + 2128350 * v + 4101030 + 1995 / 4 * κ
      * r ^ 4 + 347385 / 4 * κ * r ^ 3 + 3500 * κ * r ^ 2 * v + 7399155 / 4 * κ * r ^ 2 +
      253490 * κ * r * v + 6480465 * κ * r + 2480 * κ * v ^ 2 + 1177470 * κ * v + 1850010
      * κ + 5055 * κ ^ 2 * r ^ 3 + 148125 * κ ^ 2 * r ^ 2 + 18040 * κ ^ 2 * r * v + 529020
      * κ ^ 2 * r + 92680 * κ ^ 2 * v + 156120 * κ ^ 2 + 5 * κ ^ 3 * r ^ 3 + 375 * κ ^ 3 *
      r ^ 2 + 40 * κ ^ 3 * r * v + 1620 * κ ^ 3 * r + 280 * κ ^ 3 * v + 520 * κ ^ 3 := by
    unfold coeff5_6
    ring
  rw [h]
  positivity

theorem coeff5_6_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_6 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_6 κ T (-(T * (1 + T)) / 2 + v) =
      5280 * v ^ 2 + 1800 * v * T ^ 2 + 432690 * v * T + 1693860 * v + 692110 * r ^ 4 +
      5497030 * T * r ^ 3 + 13131255 * T ^ 2 * r ^ 2 + 12429135 * T ^ 3 * r + 4101030 * T
      ^ 4 + 2480 * κ * v ^ 2 + 400 * κ * v * T ^ 2 + 232850 * κ * v * T + 944220 * κ * v +
      291480 * κ * r ^ 4 + 2440650 * κ * T * r ^ 3 + 5927895 * κ * T ^ 2 * r ^ 2 + 5629455
      * κ * T ^ 3 * r + 1850010 * κ * T ^ 4 + 18040 * κ ^ 2 * v * T + 74640 * κ ^ 2 * v +
      22080 * κ ^ 2 * r ^ 3 + 169800 * κ ^ 2 * T * r ^ 2 + 310060 * κ ^ 2 * T ^ 2 * r +
      156120 * κ ^ 2 * T ^ 3 + 40 * κ ^ 3 * v * T + 240 * κ ^ 3 * v + 80 * κ ^ 3 * r ^ 3 +
      600 * κ ^ 3 * T * r ^ 2 + 1060 * κ ^ 3 * T ^ 2 * r + 520 * κ ^ 3 * T ^ 3 := by
    unfold coeff5_6
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 7` in `sum5`. -/
def coeff5_7 (κ T τ : ℝ) : ℝ :=
  25 * T ^ 4 + 20640 * T ^ 3 + 620 * T ^ 2 * τ + 692400 * T ^ 2 + 109200 * T * τ + 2147820 * T
  + κ ^ 2 * (200 * T ^ 3 + 17400 * T ^ 2 + 3200 * T * τ + 33000 * T + 16800 * τ + 5400) + κ *
  (6640 * T ^ 3 + 320 * T ^ 2 * τ + 289200 * T ^ 2 + 59200 * T * τ + 816720 * T + 320 * τ ^ 2
  + 418560 * τ + 157680) + 520 * τ ^ 2 + 781260 * τ + 589005

theorem coeff5_7_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_7 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_7 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      885 / 8 * r ^ 4 + 36420 * r ^ 3 + 750 * r ^ 2 * v + 1144455 * r ^ 2 + 113040 * r * v
      + 5709300 * r + 520 * v ^ 2 + 890040 * v + 2559330 + 45 * κ * r ^ 4 + 15120 * κ * r
      ^ 3 + 400 * κ * r ^ 2 * v + 520080 * κ * r ^ 2 + 61440 * κ * r * v + 2548800 * κ * r
      + 320 * κ * v ^ 2 + 477440 * κ * v + 792480 * κ + 600 * κ ^ 2 * r ^ 3 + 28500 * κ ^
      2 * r ^ 2 + 3200 * κ ^ 2 * r * v + 115200 * κ ^ 2 * r + 20000 * κ ^ 2 * v + 36000 *
      κ ^ 2 := by
    unfold coeff5_7
    ring
  rw [h]
  positivity

theorem coeff5_7_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_7 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_7 κ T (-(T * (1 + T)) / 2 + v) =
      520 * v ^ 2 + 100 * v * T ^ 2 + 108680 * v * T + 781260 * v + 589005 * r ^ 4 +
      4113210 * T * r ^ 3 + 9052900 * T ^ 2 * r ^ 2 + 8088180 * T ^ 3 * r + 2559330 * T ^
      4 + 320 * κ * v ^ 2 + 58880 * κ * v * T + 418560 * κ * v + 157680 * κ * r ^ 4 +
      1238160 * κ * T * r ^ 3 + 2818800 * κ * T ^ 2 * r ^ 2 + 2530880 * κ * T ^ 3 * r +
      792480 * κ * T ^ 4 + 3200 * κ ^ 2 * v * T + 16800 * κ ^ 2 * v + 5400 * κ ^ 2 * r ^ 3
      + 40800 * κ ^ 2 * T * r ^ 2 + 72800 * κ ^ 2 * T ^ 2 * r + 36000 * κ ^ 2 * T ^ 3 := by
    unfold coeff5_7
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 8` in `sum5`. -/
def coeff5_8 (κ T τ : ℝ) : ℝ :=
  2190 * T ^ 3 + 20 * T ^ 2 * τ + 172380 * T ^ 2 + 16680 * T * τ + 930420 * T + κ ^ 2 * (2160
  * T ^ 2 + 360 * T * τ + 4320 * T + 2160 * τ + 720) + κ * (390 * T ^ 3 + 20 * T ^ 2 * τ +
  56220 * T ^ 2 + 10020 * T * τ + 275400 * T + 20 * τ ^ 2 + 138300 * τ + 59580) + 20 * τ ^ 2 +
  249060 * τ + 378720

theorem coeff5_8_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_8 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_8 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      45 / 16 * r ^ 4 + 8685 / 2 * r ^ 3 + 25 * r ^ 2 * v + 254070 * r ^ 2 + 16820 * r * v
      + 1929330 * r + 20 * v ^ 2 + 265720 * v + 1217970 + 45 / 16 * κ * r ^ 4 + 1710 * κ *
      r ^ 3 + 25 * κ * r ^ 2 * v + 202365 / 2 * κ * r ^ 2 + 10160 * κ * r * v + 749700 * κ
      * r + 20 * κ * v ^ 2 + 148300 * κ * v + 243270 * κ + 45 * κ ^ 2 * r ^ 3 + 3375 * κ ^
      2 * r ^ 2 + 360 * κ ^ 2 * r * v + 14580 * κ ^ 2 * r + 2520 * κ ^ 2 * v + 4680 * κ ^
      2 := by
    unfold coeff5_8
    ring
  rw [h]
  positivity

theorem coeff5_8_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_8 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_8 κ T (-(T * (1 + T)) / 2 + v) =
      20 * v ^ 2 + 16660 * v * T + 249060 * v + 378720 * r ^ 4 + 2320770 * T * r ^ 3 +
      4729505 * T ^ 2 * r ^ 2 + 4005430 * T ^ 3 * r + 1217970 * T ^ 4 + 20 * κ * v ^ 2 +
      10000 * κ * v * T + 138300 * κ * v + 59580 * κ * r ^ 4 + 444570 * κ * T * r ^ 3 +
      958295 * κ * T ^ 2 * r ^ 2 + 816580 * κ * T ^ 3 * r + 243270 * κ * T ^ 4 + 360 * κ ^
      2 * v * T + 2160 * κ ^ 2 * v + 720 * κ ^ 2 * r ^ 3 + 5400 * κ ^ 2 * T * r ^ 2 + 9540
      * κ ^ 2 * T ^ 2 * r + 4680 * κ ^ 2 * T ^ 3 := by
    unfold coeff5_8
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 9` in `sum5`. -/
def coeff5_9 (κ T τ : ℝ) : ℝ :=
  100 * T ^ 3 + 27360 * T ^ 2 + 1410 * T * τ + 286470 * T + κ ^ 2 * (120 * T ^ 2 + 20 * T * τ
  + 240 * T + 120 * τ + 40) + κ * (6240 * T ^ 2 + 1040 * T * τ + 65280 * T + 32640 * τ +
  15280) + 53460 * τ + 183490

theorem coeff5_9_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_9 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_9 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1105 / 4 * r ^ 3 + 152175 / 4 * r ^ 2 + 1410 * r * v + 477255 * r + 54870 * v +
      442550 + 130 * κ * r ^ 3 + 13050 * κ * r ^ 2 + 1040 * κ * r * v + 160920 * κ * r +
      33680 * κ * v + 53120 * κ + 5 / 2 * κ ^ 2 * r ^ 3 + 375 / 2 * κ ^ 2 * r ^ 2 + 20 * κ
      ^ 2 * r * v + 810 * κ ^ 2 * r + 140 * κ ^ 2 * v + 260 * κ ^ 2 := by
    unfold coeff5_9
    ring
  rw [h]
  positivity

theorem coeff5_9_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_9 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_9 κ T (-(T * (1 + T)) / 2 + v) =
      1410 * v * T + 53460 * v + 183490 * r ^ 3 + 810210 * T * r ^ 2 + 1069875 * T ^ 2 * r
      + 442550 * T ^ 3 + 1040 * κ * v * T + 32640 * κ * v + 15280 * κ * r ^ 3 + 94800 * κ
      * T * r ^ 2 + 133160 * κ * T ^ 2 * r + 53120 * κ * T ^ 3 + 20 * κ ^ 2 * v * T + 120
      * κ ^ 2 * v + 40 * κ ^ 2 * r ^ 3 + 300 * κ ^ 2 * T * r ^ 2 + 530 * κ ^ 2 * T ^ 2 * r
      + 260 * κ ^ 2 * T ^ 3 := by
    unfold coeff5_9
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 10` in `sum5`. -/
def coeff5_10 (κ T τ : ℝ) : ℝ :=
  2500 * T ^ 2 + 50 * T * τ + 60880 * T + κ * (300 * T ^ 2 + 50 * T * τ + 10280 * T + 5140 * τ
  + 2520) + 7340 * τ + 66276

theorem coeff5_10_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_10 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_10 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      25 / 4 * r ^ 3 + 14195 / 4 * r ^ 2 + 50 * r * v + 84305 * r + 7390 * v + 122266 + 25
      / 4 * κ * r ^ 3 + 4295 / 4 * κ * r ^ 2 + 50 * κ * r * v + 23805 * κ * r + 5190 * κ *
      v + 7910 * κ := by
    unfold coeff5_10
    ring
  rw [h]
  positivity

theorem coeff5_10_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_10 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_10 κ T (-(T * (1 + T)) / 2 + v) =
      50 * v * T + 7340 * v + 66276 * r ^ 3 + 256038 * T * r ^ 2 + 312053 * T ^ 2 * r +
      122266 * T ^ 3 + 50 * κ * v * T + 5140 * κ * v + 2520 * κ * r ^ 3 + 15270 * κ * T *
      r ^ 2 + 20685 * κ * T ^ 2 * r + 7910 * κ * T ^ 3 := by
    unfold coeff5_10
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 11` in `sum5`. -/
def coeff5_11 (κ T τ : ℝ) : ℝ :=
  100 * T ^ 2 + 8460 * T + κ * (960 * T + 480 * τ + 240) + 580 * τ + 17490

theorem coeff5_11_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_11 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_11 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      345 / 2 * r ^ 2 + 10110 * r + 580 * v + 25470 + 60 * κ * r ^ 2 + 2160 * κ * r + 480
      * κ * v + 720 * κ := by
    unfold coeff5_11
    ring
  rw [h]
  positivity

theorem coeff5_11_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_11 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_11 κ T (-(T * (1 + T)) / 2 + v) =
      580 * v + 17490 * r ^ 2 + 43150 * T * r + 25470 * T ^ 2 + 480 * κ * v + 240 * κ * r
      ^ 2 + 1200 * κ * T * r + 720 * κ * T ^ 2 := by
    unfold coeff5_11
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 12` in `sum5`. -/
def coeff5_12 (κ T τ : ℝ) : ℝ :=
  690 * T + κ * (40 * T + 20 * τ + 10) + 20 * τ + 3260

theorem coeff5_12_of_one_le {κ r v : ℝ} (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 ≤ coeff5_12 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_12 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      5 / 2 * r ^ 2 + 740 * r + 20 * v + 3930 + 5 / 2 * κ * r ^ 2 + 90 * κ * r + 20 * κ *
      v + 30 * κ := by
    unfold coeff5_12
    ring
  rw [h]
  positivity

theorem coeff5_12_of_le_one {κ T r v : ℝ} (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 ≤ coeff5_12 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_12 κ T (-(T * (1 + T)) / 2 + v) =
      20 * v + 3260 * r ^ 2 + 7200 * T * r + 3930 * T ^ 2 + 20 * κ * v + 10 * κ * r ^ 2 +
      50 * κ * T * r + 30 * κ * T ^ 2 := by
    unfold coeff5_12
    subst hTr
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 13` in `sum5`. -/
def coeff5_13 (_κ T _τ : ℝ) : ℝ :=
  25 * T + 405

theorem coeff5_13_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff5_13 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_13 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      25 * r + 430 := by
    unfold coeff5_13
    ring
  rw [h]
  positivity

theorem coeff5_13_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff5_13 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_13 κ T (-(T * (1 + T)) / 2 + v) =
      25 * T + 405 := by
    unfold coeff5_13
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 14` in `sum5`. -/
def coeff5_14 (_κ _T _τ : ℝ) : ℝ :=
  30

theorem coeff5_14_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff5_14 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_14 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      30 := by
    unfold coeff5_14
    ring
  rw [h]
  positivity

theorem coeff5_14_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff5_14 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_14 κ T (-(T * (1 + T)) / 2 + v) =
      30 := by
    unfold coeff5_14
    ring
  rw [h]
  positivity

/-- The coefficient of `a ^ 15` in `sum5`. -/
def coeff5_15 (_κ _T _τ : ℝ) : ℝ :=
  1

theorem coeff5_15_of_one_le {κ r v : ℝ} (_hκ : 0 ≤ κ) (_hr : 0 ≤ r) (_hv : 0 ≤ v) :
    0 ≤ coeff5_15 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  have h : coeff5_15 κ (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) =
      1 := by
    unfold coeff5_15
    ring
  rw [h]
  positivity

theorem coeff5_15_of_le_one {κ T r v : ℝ} (_hκ : 0 ≤ κ) (_hT : 0 ≤ T) (_hr : 0 ≤ r) (_hv : 0 ≤ v)
    (_hTr : r = 1 - T) :
    0 ≤ coeff5_15 κ T (-(T * (1 + T)) / 2 + v) := by
  have h : coeff5_15 κ T (-(T * (1 + T)) / 2 + v) =
      1 := by
    unfold coeff5_15
    ring
  rw [h]
  positivity

theorem sum5_eq (a κ T τ : ℝ) : sum5 (2 + a) (1 + κ) T τ =
      coeff5_0 κ T τ + a ^ 1 * coeff5_1 κ T τ + a ^ 2 * coeff5_2 κ T τ + a ^ 3 * coeff5_3
      κ T τ + a ^ 4 * coeff5_4 κ T τ + a ^ 5 * coeff5_5 κ T τ + a ^ 6 * coeff5_6 κ T τ + a
      ^ 7 * coeff5_7 κ T τ + a ^ 8 * coeff5_8 κ T τ + a ^ 9 * coeff5_9 κ T τ + a ^ 10 *
      coeff5_10 κ T τ + a ^ 11 * coeff5_11 κ T τ + a ^ 12 * coeff5_12 κ T τ + a ^ 13 *
      coeff5_13 κ T τ + a ^ 14 * coeff5_14 κ T τ + a ^ 15 * coeff5_15 κ T τ := by
  simp only [sum5, partX, partQ, partQsq, partR, partQR, coeff5_0, coeff5_1, coeff5_2, coeff5_3,
    coeff5_4, coeff5_5, coeff5_6, coeff5_7, coeff5_8, coeff5_9, coeff5_10, coeff5_11, coeff5_12,
    coeff5_13, coeff5_14, coeff5_15]
  ring

theorem sum5_pos_of_one_le {a κ r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    0 < sum5 (2 + a) (1 + κ) (1 + r) (((1 + r) ^ 2 + 18 * (1 + r) - 27) / 8 + v) := by
  rw [sum5_eq]
  have h0 := coeff5_0_of_one_le hκ hr hv
  have h1 := coeff5_1_of_one_le hκ hr hv
  have h2 := coeff5_2_of_one_le hκ hr hv
  have h3 := coeff5_3_of_one_le hκ hr hv
  have h4 := coeff5_4_of_one_le hκ hr hv
  have h5 := coeff5_5_of_one_le hκ hr hv
  have h6 := coeff5_6_of_one_le hκ hr hv
  have h7 := coeff5_7_of_one_le hκ hr hv
  have h8 := coeff5_8_of_one_le hκ hr hv
  have h9 := coeff5_9_of_one_le hκ hr hv
  have h10 := coeff5_10_of_one_le hκ hr hv
  have h11 := coeff5_11_of_one_le hκ hr hv
  have h12 := coeff5_12_of_one_le hκ hr hv
  have h13 := coeff5_13_of_one_le hκ hr hv
  have h14 := coeff5_14_of_one_le hκ hr hv
  have h15 := coeff5_15_of_one_le hκ hr hv
  positivity

theorem sum5_pos_of_le_one {a κ T r v : ℝ} (ha : 0 ≤ a) (hκ : 0 ≤ κ) (hT : 0 ≤ T) (hr : 0 ≤ r) (hv
    : 0 ≤ v)
    (hTr : r = 1 - T) :
    0 < sum5 (2 + a) (1 + κ) T (-(T * (1 + T)) / 2 + v) := by
  rw [sum5_eq]
  have h0 := coeff5_0_of_le_one hκ hT hr hv hTr
  have h1 := coeff5_1_of_le_one hκ hT hr hv hTr
  have h2 := coeff5_2_of_le_one hκ hT hr hv hTr
  have h3 := coeff5_3_of_le_one hκ hT hr hv hTr
  have h4 := coeff5_4_of_le_one hκ hT hr hv hTr
  have h5 := coeff5_5_of_le_one hκ hT hr hv hTr
  have h6 := coeff5_6_of_le_one hκ hT hr hv hTr
  have h7 := coeff5_7_of_le_one hκ hT hr hv hTr
  have h8 := coeff5_8_of_le_one hκ hT hr hv hTr
  have h9 := coeff5_9_of_le_one hκ hT hr hv hTr
  have h10 := coeff5_10_of_le_one hκ hT hr hv hTr
  have h11 := coeff5_11_of_le_one hκ hT hr hv hTr
  have h12 := coeff5_12_of_le_one hκ hT hr hv hTr
  have h13 := coeff5_13_of_le_one hκ hT hr hv hTr
  have h14 := coeff5_14_of_le_one hκ hT hr hv hTr
  have h15 := coeff5_15_of_le_one hκ hT hr hv hTr
  positivity

theorem sum1_pos {A C T τ : ℝ} (hA : 2 ≤ A) (hC : 1 ≤ C) (hT : 0 ≤ T)
    (h1 : -(T * (1 + T)) / 2 ≤ τ) (h2 : T ^ 2 + 18 * T - 27 ≤ 8 * τ) : 0 < sum1 A C T τ := by
  rcases le_total 1 T with h | h
  · have := sum1_pos_of_one_le (a := A - 2) (κ := C - 1) (r := T - 1)
      (v := τ - (T ^ 2 + 18 * T - 27) / 8) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa using this
  · have := sum1_pos_of_le_one (a := A - 2) (κ := C - 1) (T := T) (r := 1 - T)
      (v := τ - -(T * (1 + T)) / 2) (by linarith) (by linarith) hT (by linarith) (by linarith) rfl
    simpa using this

theorem sum2_pos {A C T τ : ℝ} (hA : 2 ≤ A) (hC : 1 ≤ C) (hT : 0 ≤ T)
    (h1 : -(T * (1 + T)) / 2 ≤ τ) (h2 : T ^ 2 + 18 * T - 27 ≤ 8 * τ) : 0 < sum2 A C T τ := by
  rcases le_total 1 T with h | h
  · have := sum2_pos_of_one_le (a := A - 2) (κ := C - 1) (r := T - 1)
      (v := τ - (T ^ 2 + 18 * T - 27) / 8) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa using this
  · have := sum2_pos_of_le_one (a := A - 2) (κ := C - 1) (T := T) (r := 1 - T)
      (v := τ - -(T * (1 + T)) / 2) (by linarith) (by linarith) hT (by linarith) (by linarith) rfl
    simpa using this

theorem sum3_pos {A C T τ : ℝ} (hA : 2 ≤ A) (hC : 1 ≤ C) (hT : 0 ≤ T)
    (h1 : -(T * (1 + T)) / 2 ≤ τ) (h2 : T ^ 2 + 18 * T - 27 ≤ 8 * τ) : 0 < sum3 A C T τ := by
  rcases le_total 1 T with h | h
  · have := sum3_pos_of_one_le (a := A - 2) (κ := C - 1) (r := T - 1)
      (v := τ - (T ^ 2 + 18 * T - 27) / 8) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa using this
  · have := sum3_pos_of_le_one (a := A - 2) (κ := C - 1) (T := T) (r := 1 - T)
      (v := τ - -(T * (1 + T)) / 2) (by linarith) (by linarith) hT (by linarith) (by linarith) rfl
    simpa using this

theorem sum4_pos {A C T τ : ℝ} (hA : 2 ≤ A) (hC : 1 ≤ C) (hT : 0 ≤ T)
    (h1 : -(T * (1 + T)) / 2 ≤ τ) (h2 : T ^ 2 + 18 * T - 27 ≤ 8 * τ) : 0 < sum4 A C T τ := by
  rcases le_total 1 T with h | h
  · have := sum4_pos_of_one_le (a := A - 2) (κ := C - 1) (r := T - 1)
      (v := τ - (T ^ 2 + 18 * T - 27) / 8) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa using this
  · have := sum4_pos_of_le_one (a := A - 2) (κ := C - 1) (T := T) (r := 1 - T)
      (v := τ - -(T * (1 + T)) / 2) (by linarith) (by linarith) hT (by linarith) (by linarith) rfl
    simpa using this

theorem sum5_pos {A C T τ : ℝ} (hA : 2 ≤ A) (hC : 1 ≤ C) (hT : 0 ≤ T)
    (h1 : -(T * (1 + T)) / 2 ≤ τ) (h2 : T ^ 2 + 18 * T - 27 ≤ 8 * τ) : 0 < sum5 A C T τ := by
  rcases le_total 1 T with h | h
  · have := sum5_pos_of_one_le (a := A - 2) (κ := C - 1) (r := T - 1)
      (v := τ - (T ^ 2 + 18 * T - 27) / 8) (by linarith) (by linarith) (by linarith) (by linarith)
    simpa using this
  · have := sum5_pos_of_le_one (a := A - 2) (κ := C - 1) (T := T) (r := 1 - T)
      (v := τ - -(T * (1 + T)) / 2) (by linarith) (by linarith) hT (by linarith) (by linarith) rfl
    simpa using this

end LGT.SubsetMethod
