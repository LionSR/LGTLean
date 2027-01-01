/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.ClosedForm
import LGTLean.Examples.OneLink.DescriptionTree

/-!
# The generating function of the description trees

At `z = -x` and with the variable `T / (1 + x)³` for the number of vertices, the generating function
`Σ_n F_n(-x, 1) (T / (1 + x)³)ⁿ` of the description forests of type `(2, 2)` is
`c = (1 + x) (1 - K) ((1 - K) + x (1 + K)²) / ((1 - K) + x (1 + K))²`, where `K = O(T)` is the
implicit function `T = K (1 / (1 + K) + x / (1 - K))²` of the planar one-link integral
(`LGT.OneLink.Param.mk_forestSum_eq`).

Proof (the quadratic method). With `y = 1 + v` the generating function `F(v)` satisfies
`v F = v + q (1 + v)² ((1 - x v) F - F(0)) F`, which has one solution (`eq_of_catalytic`). For
`F(0) = c` the discriminant of this quadratic equation has the double root
`v = K / (1 + x + x K)` (`discriminant`), so that its square root is a power series and
the quadratic formula gives a solution; at `v = 0` it is `c`.
-/

open Finset PowerSeries

namespace LGT.OneLink

/-- The ring `ℝ⟦x⟧⟦v⟧⟦T⟧`. -/
abbrev Tri := ℝ⟦X⟧⟦X⟧⟦X⟧

/-- The inclusion of `ℝ⟦x⟧⟦T⟧`. -/
noncomputable def toTri : Biv →+* Tri := PowerSeries.map (C : ℝ⟦X⟧ →+* ℝ⟦X⟧⟦X⟧)

/-- The evaluation at `v = 0`. -/
noncomputable def atZero : Tri →+* Biv := PowerSeries.map constantCoeff

/-- The variable `v`. -/
noncomputable def vv : Tri := C X

@[simp] theorem atZero_toTri (f : Biv) : atZero (toTri f) = f := by
  ext1 n; simp [atZero, toTri]

@[simp] theorem atZero_vv : atZero vv = 0 := by simp [atZero, vv]

@[simp] theorem atZero_X : atZero X = X := by simp [atZero]

@[simp] theorem toTri_X : toTri X = X := by simp [toTri]

theorem constantCoeff_toTri (f : Biv) : constantCoeff (toTri f) = C (constantCoeff f) := by
  rw [toTri, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

/-- `1 / (1 + x)`. -/
noncomputable def invOne : Biv := C (1 + X)⁻¹

theorem invOne_mul : invOne * (1 + xx) = 1 := by
  have : (1 + xx : Biv) = C (1 + X) := by simp [xx]
  rw [invOne, this, ← map_mul, PowerSeries.inv_mul_cancel _ (by simp), map_one]

/-- The equation with the catalytic variable `v`. -/
def Catalytic (F : Tri) : Prop :=
  vv * F = vv + X * (toTri invOne ^ 3 * (1 + vv) ^ 2 *
    (((1 - toTri xx * vv) * F - toTri (atZero F)) * F))

theorem eq_of_catalytic {F G : Tri} (hF : Catalytic F) (hG : Catalytic G) : F = G := by
  have key (k : ℕ) : X ^ k ∣ F - G := by
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨d, hd⟩ := ih
      obtain rfl : F = G + X ^ k * d := by rw [← hd]; ring
      have h1 : vv * (X ^ k * d) = X ^ (k + 1) * (toTri invOne ^ 3 * (1 + vv) ^ 2 *
          (((1 - toTri xx * vv) * d - toTri (atZero d)) * (G + X ^ k * d) +
            ((1 - toTri xx * vv) * G - toTri (atZero G)) * d)) := by
        have h2 := hF
        have h3 := hG
        simp only [Catalytic, map_add, map_mul, map_pow, atZero_X, toTri_X] at h2 h3
        linear_combination h2 - h3
      rw [add_sub_cancel_left, X_pow_dvd_iff]
      intro n hn
      have h4 := X_pow_dvd_iff.mp (Dvd.intro _ h1.symm) n hn
      rw [vv, coeff_C_mul] at h4
      exact (mul_eq_zero.mp h4).resolve_left X_ne_zero
  ext1 n
  have := X_pow_dvd_iff.mp (key (n + 1)) n (Nat.lt_succ_self n)
  rwa [map_sub, sub_eq_zero] at this

/-- The generating function of the description forests, with `y = 1 + v`. -/
noncomputable def forestSeries : Tri :=
  mk fun n ↦ C ((1 + X)⁻¹ ^ 3) ^ n * forestSum n (-C X) (1 + X)

theorem atZero_forestSeries :
    atZero forestSeries = mk fun n ↦ ((1 + X : ℝ⟦X⟧)⁻¹ ^ 3) ^ n * forestSum n (-X) 1 := by
  ext1 n
  simp [atZero, forestSeries, map_forestSum]

theorem catalytic_forestSeries : Catalytic forestSeries := by
  set e : ℝ⟦X⟧⟦X⟧ := C ((1 + X)⁻¹ ^ 3) with he
  have h1 : toTri (atZero forestSeries) = mk fun n ↦ e ^ n * forestSum n (-C X) 1 := by
    rw [atZero_forestSeries]
    ext1 n
    simp only [toTri, coeff_map, coeff_mk, map_mul, map_forestSum, map_pow, map_neg, map_one, he]
  have h2 : toTri invOne ^ 3 * (1 + vv) ^ 2 = C (e * (1 + X) ^ 2) := by
    simp only [toTri, invOne, vv, he, map_C, map_mul, map_pow, map_add, map_one]
  have h3 : (1 - toTri xx * vv : Tri) = C (1 + -C X * X) := by
    simp [toTri, xx, vv]; ring
  rw [Catalytic, h1, h2, h3]
  ext1 n
  cases n with
  | zero => simp [vv, forestSeries]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, vv, coeff_C_mul, coeff_C, ite_eq_right (Nat.succ_ne_zero n),
      zero_add, coeff_C_mul, coeff_mul, forestSeries, coeff_mk]
    have h4 := forestSum_succ n (-C X : ℝ⟦X⟧⟦X⟧) (1 + X)
    rw [add_sub_cancel_left] at h4
    rw [mul_left_comm, h4, mul_sum, mul_sum]
    refine sum_congr rfl fun p hp ↦ ?_
    simp only [map_sub, coeff_C_mul, coeff_mk]
    rw [← mem_antidiagonal.mp hp]
    ring

/-- A power series with constant term one has a square root if two is invertible. -/
theorem exists_sq_eq {B : Type*} [CommRing B] {t : B} (ht : 2 * t = 1) {f : B⟦X⟧}
    (hf : constantCoeff f = 1) : ∃ S : B⟦X⟧, S ^ 2 = f ∧ constantCoeff S = 1 := by
  obtain ⟨h, hh⟩ : X ∣ f - 1 := by rw [X_dvd_iff]; simp [hf]
  obtain ⟨s, hs⟩ := exists_fixedPoint (fun s : B⟦X⟧ ↦ C t * (h - X * s ^ 2)) (by
    rintro k a b ⟨d, hd⟩
    obtain rfl : a = b + X ^ k * d := by rw [← hd]; ring
    exact ⟨-(C t * d * (2 * b + X ^ k * d)), by ring⟩)
  have ht' : 2 * C t = (1 : B⟦X⟧) := by
    rw [← map_ofNat (C : B →+* B⟦X⟧) 2, ← map_mul, ht, map_one]
  refine ⟨1 + X * s, ?_, by simp⟩
  linear_combination (-2 * X) * hs + X * (h - X * s ^ 2) * ht' - hh

/-- The discriminant of the catalytic equation, over a field. -/
private theorem discriminant_field {k : Type*} [Field k] {K x v T p r s g : k}
    (h1 : K * ((1 - K) + x * (1 + K)) ^ 2 = T * (1 - K ^ 2) ^ 2) (hp : p * (1 - K) = 1)
    (hr : r * ((1 - K) + x * (1 + K)) = 1) (hs : s * (1 + K) = 1) (hg : g * (1 + x) = 1) :
    (v + T * g ^ 3 * (1 + v) ^ 2 *
        ((1 + x) * (1 - K) * ((1 - K) + x * (1 + K) ^ 2) * r ^ 2)) ^ 2 -
      4 * (T * g ^ 3 * (1 + v) ^ 2 * (1 - x * v)) * v =
    ((1 + x + x * K) * v - K) ^ 2 * (p * s ^ 2 * g ^ 2) ^ 2 *
      (K * (K ^ 3 + 4 * K ^ 2 * x ^ 2 - 4 * K ^ 2 * x - 2 * K ^ 2 + 8 * K * x ^ 2 + K + 4 * x ^ 2 +
          4 * x) * v ^ 2 +
        2 * K * (-K ^ 3 * x + 4 * K ^ 2 * x ^ 2 - 3 * K ^ 2 * x - K ^ 2 + 8 * K * x ^ 2 + K * x +
          2 * K + 4 * x ^ 2 + 3 * x - 1) * v +
        (K ^ 2 * x + 2 * K * x - K + x + 1) ^ 2) := by
  have c1 : 1 - K ≠ 0 := right_ne_zero_of_mul_eq_one hp
  have c2 : 1 - K + x * (1 + K) ≠ 0 := right_ne_zero_of_mul_eq_one hr
  have c3 : 1 + K ≠ 0 := right_ne_zero_of_mul_eq_one hs
  have c4 : 1 + x ≠ 0 := right_ne_zero_of_mul_eq_one hg
  have c5 : 1 - K ^ 2 = (1 - K) * (1 + K) := by ring
  obtain rfl : p = 1 / (1 - K) := by field_simp; exact hp
  obtain rfl : r = 1 / (1 - K + x * (1 + K)) := by field_simp; exact hr
  obtain rfl : s = 1 / (1 + K) := by field_simp; exact hs
  obtain rfl : g = 1 / (1 + x) := by field_simp; exact hg
  obtain rfl : T = K * (1 - K + x * (1 + K)) ^ 2 / ((1 - K) * (1 + K)) ^ 2 := by
    rw [c5] at h1; field_simp; linear_combination -h1
  clear h1 hp hr hs hg c5
  field_simp
  ring

namespace Param

variable (P : Param)

/-- The value `c` of the generating function at `v = 0`. -/
noncomputable def forestValue : Biv :=
  (1 + xx) * (1 - P.K) * ((1 - P.K) + xx * (1 + P.K) ^ 2) * P.r ^ 2

theorem exists_inv_one_add_K : ∃ s : Biv, s * (1 + P.K) = 1 := by
  have : IsUnit (1 + P.K) := by simp [isUnit_iff_constantCoeff, P.K_zero]
  exact this.exists_left_inv

/-- **The generating function of the description forests** in the parameter `K` of the planar
one-link integral. -/
theorem mk_forestSum_eq :
    (PowerSeries.mk fun n ↦ ((1 + X : ℝ⟦X⟧)⁻¹ ^ 3) ^ n * forestSum n (-X) 1) =
      P.forestValue := by
  obtain ⟨s, hs⟩ := exists_inv_one_add_K P
  set K := toTri P.K with hK
  set x := toTri xx with hx
  set g := toTri invOne with hg
  set c := toTri P.forestValue with hc
  -- the regular factor of the discriminant
  let Q : Tri := (toTri P.p * toTri s ^ 2 * g ^ 2) ^ 2 * (1 + x) ^ 2 *
      (K * (K ^ 3 + 4 * K ^ 2 * x ^ 2 - 4 * K ^ 2 * x - 2 * K ^ 2 + 8 * K * x ^ 2 + K + 4 * x ^ 2 +
          4 * x) * vv ^ 2 +
        2 * K * (-K ^ 3 * x + 4 * K ^ 2 * x ^ 2 - 3 * K ^ 2 * x - K ^ 2 + 8 * K * x ^ 2 + K * x +
          2 * K + 4 * x ^ 2 + 3 * x - 1) * vv +
        (K ^ 2 * x + 2 * K * x - K + x + 1) ^ 2)
  have hgx : g * (1 + x) = 1 := by
    rw [hg, hx, ← map_one toTri, ← map_add, ← map_mul, invOne_mul]
  have hK0 : constantCoeff K = 0 := by rw [hK, constantCoeff_toTri, P.K_zero, map_zero]
  have hp0 : constantCoeff (toTri P.p) = 1 := by
    have := congrArg (fun f ↦ constantCoeff (toTri f)) P.hp
    simpa [← hK, hK0] using this
  have hs0 : constantCoeff (toTri s) = 1 := by
    have := congrArg (fun f ↦ constantCoeff (toTri f)) hs
    simpa [← hK, hK0] using this
  have hg0 : constantCoeff g * (1 + constantCoeff x) = 1 := by
    simpa using congrArg constantCoeff hgx
  have hQ0 : constantCoeff Q = 1 := by
    simp only [Q, map_mul, map_add, map_pow, map_sub, map_neg, map_ofNat, map_one, hK0, hp0, hs0]
    linear_combination (constantCoeff g ^ 3 * (1 + constantCoeff x) ^ 3 +
      constantCoeff g ^ 2 * (1 + constantCoeff x) ^ 2 + constantCoeff g * (1 + constantCoeff x) +
      1) * hg0
  obtain ⟨S, hS, hS0⟩ := exists_sq_eq (t := C (C (1 / 2 : ℝ))) (by
    rw [← map_ofNat (C : ℝ⟦X⟧ →+* ℝ⟦X⟧⟦X⟧) 2, ← map_ofNat (C : ℝ →+* ℝ⟦X⟧) 2, ← map_mul,
      ← map_mul]
    norm_num) hQ0
  -- the discriminant
  let b : Tri := vv + X * g ^ 3 * (1 + vv) ^ 2 * c
  let D : Tri := ((1 + x + x * K) * vv - K) * g * S
  have hdisc : b ^ 2 - 4 * (X * g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv)) * vv = D ^ 2 := by
    let φ : Tri →+* FractionRing Tri := algebraMap _ _
    have hφ : Function.Injective φ := IsFractionRing.injective _ _
    have t (f : Biv) (h : f = 0) : φ (toTri f) = 0 := by rw [h, map_zero, map_zero]
    have a1 : φ K * ((1 - φ K) + φ x * (1 + φ K)) ^ 2 = φ X * (1 - φ K ^ 2) ^ 2 := by
      have := congrArg (fun f ↦ φ (toTri f)) P.eq
      simpa using this
    have a2 : φ (toTri P.p) * (1 - φ K) = 1 := by
      simpa using congrArg (fun f ↦ φ (toTri f)) P.hp
    have a3 : φ (toTri P.r) * ((1 - φ K) + φ x * (1 + φ K)) = 1 := by
      simpa using congrArg (fun f ↦ φ (toTri f)) P.hr
    have a4 : φ (toTri s) * (1 + φ K) = 1 := by
      simpa using congrArg (fun f ↦ φ (toTri f)) hs
    have a5 : φ g * (1 + φ x) = 1 := by simpa using congrArg φ hgx
    have h := discriminant_field (v := φ vv) a1 a2 a3 a4 a5
    have hD : D ^ 2 = ((1 + x + x * K) * vv - K) ^ 2 * g ^ 2 * Q := by rw [← hS]; ring
    apply hφ
    rw [hD]
    simp only [b, Q, hc, forestValue, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
      map_neg, ← hK, ← hx]
    rw [h]
    linear_combination (-(((1 + φ x + φ x * φ K) * φ vv - φ K) ^ 2 *
      (φ (toTri P.p) * φ (toTri s) ^ 2 * φ g ^ 2) ^ 2 *
      (φ K * (φ K ^ 3 + 4 * φ K ^ 2 * φ x ^ 2 - 4 * φ K ^ 2 * φ x - 2 * φ K ^ 2 +
          8 * φ K * φ x ^ 2 + φ K + 4 * φ x ^ 2 + 4 * φ x) * φ vv ^ 2 +
        2 * φ K * (-φ K ^ 3 * φ x + 4 * φ K ^ 2 * φ x ^ 2 - 3 * φ K ^ 2 * φ x - φ K ^ 2 +
          8 * φ K * φ x ^ 2 + φ K * φ x + 2 * φ K + 4 * φ x ^ 2 + 3 * φ x - 1) * φ vv +
        (φ K ^ 2 * φ x + 2 * φ K * φ x - φ K + φ x + 1) ^ 2))) * (φ g * (1 + φ x) + 1) * a5
  -- the solution by the quadratic formula
  have hN : X ∣ b - D := by
    rw [X_dvd_iff]
    simp only [b, D, map_sub, map_add, map_mul, map_pow, map_one, hK0, hS0, constantCoeff_X]
    linear_combination (-constantCoeff vv) * hg0
  obtain ⟨n, hn⟩ := hN
  have hunit : IsUnit (2 * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv))) := by
    refine IsUnit.mul ?_ (((IsUnit.of_mul_eq_one _ hgx).pow 3).mul (.pow 2 ?_) |>.mul ?_)
    · refine IsUnit.of_mul_eq_one (C (C (C (1 / 2 : ℝ)))) ?_
      rw [← map_ofNat (C : ℝ⟦X⟧⟦X⟧ →+* Tri) 2, ← map_ofNat (C : ℝ⟦X⟧ →+* ℝ⟦X⟧⟦X⟧) 2,
        ← map_ofNat (C : ℝ →+* ℝ⟦X⟧) 2, ← map_mul, ← map_mul, ← map_mul]
      norm_num
    · simp [isUnit_iff_constantCoeff, vv]
    · simp [isUnit_iff_constantCoeff, vv, hx, toTri, xx]
  obtain ⟨w, hw⟩ := hunit.exists_right_inv
  set F : Tri := n * w with hF
  have hquad : X * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv)) * F ^ 2 - b * F + vv = 0 := by
    have h1 : 2 * (X * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv))) * F = b - D := by
      rw [hn, hF]; linear_combination X * n * hw
    have h2 : 4 * (X * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv))) ≠ 0 := by
      have : 4 * (X * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv))) =
        2 * X * (2 * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv))) := by ring
      rw [this]
      refine mul_ne_zero (mul_ne_zero ?_ X_ne_zero) hunit.ne_zero
      intro h
      have := congrArg (fun f : Tri ↦ constantCoeff (constantCoeff (constantCoeff f))) h
      simp only [map_ofNat, map_zero] at this
      norm_num at this
    refine (mul_eq_zero.mp
      (?_ : 4 * (X * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv))) * _ = 0)).resolve_left h2
    linear_combination (2 * (X * (g ^ 3 * (1 + vv) ^ 2 * (1 - x * vv))) * F + (b - D) - 2 * b) *
      h1 - hdisc
  -- the constant term in `T` is one
  have hF0 : constantCoeff F = 1 := by
    have h1 := congrArg constantCoeff hquad
    simp only [b, map_add, map_sub, map_mul, map_pow, constantCoeff_X, zero_mul, map_zero,
      add_zero, zero_sub] at h1
    have h2 : constantCoeff vv * (constantCoeff F - 1) = 0 := by linear_combination -h1
    have h3 : (constantCoeff vv : ℝ⟦X⟧⟦X⟧) ≠ 0 := by simp [vv, X_ne_zero]
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left h3)
  -- at `v = 0`
  have hFc : atZero F = P.forestValue := by
    have h1 := congrArg atZero hquad
    simp only [b, hc, hg, hx, map_add, map_sub, map_mul, map_pow, map_one, map_zero, atZero_X,
      atZero_vv, atZero_toTri, mul_zero, add_zero, zero_add, sub_zero, one_pow, mul_one] at h1
    have h2 : X * invOne ^ 3 * atZero F * (atZero F - P.forestValue) = 0 := by
      linear_combination h1
    have h3 : atZero F ≠ 0 := by
      intro h
      have h4 := congrArg constantCoeff h
      rw [atZero, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hF0] at h4
      simp at h4
    have h4 : invOne ≠ 0 := left_ne_zero_of_mul_eq_one invOne_mul
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (mul_ne_zero X_ne_zero (pow_ne_zero _ h4)) h3))
  have hcat : Catalytic F := by
    rw [Catalytic, hFc, ← hc, ← hg, ← hx]
    linear_combination -hquad
  rw [← atZero_forestSeries, eq_of_catalytic catalytic_forestSeries hcat, hFc]

end Param

end LGT.OneLink
