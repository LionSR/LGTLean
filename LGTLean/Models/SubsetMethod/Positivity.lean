/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SubsetMethod.Certificates
import LGTLean.Models.SubsetMethod.Determinant
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Positivity of the center subsets of one-dimensional QCD

J. Bloch, F. Bruckmann and T. Wettig, arXiv:1307.1416, gather the configurations `P ∈ SU(3)` of
one-dimensional QCD into subsets `{P, ωP, ω²P}` and their complex conjugates, `ω = exp(2πi/3)`. The
weight of a subset for `N_f` flavors is

`σ(Ω_P) = (1/6) ∑_k det^{N_f} D(P_k) + c.c.`  (equation `sigmaNf`).

The source proves `σ > 0` for `N_f = 1`. For more flavors, TeX lines 795–802: "there is no general
argument for the positivity of these real subset weights for arbitrary number of flavors. In fact,
we found that the subset weights are only strictly positive for small enough `N_f`. [...] This first
happens for `N_f ≈ 5.11`". Lines 1183–1184: "For `N_f = 2, …, 5` the real parts of the subset
weights are still positive."

This file proves the claim: `subsetWeight_pos` for `N_f = 1, …, 5`, every `P ∈ SU(3)`, every real
chemical potential and every mass, and `exists_subsetWeight_neg` for `N_f = 6`.

**Proof.** The determinant `D(z) = det (z P + z⁻¹ P† + A)` splits into parts `X, Y, Z` with triality
zero, one and two. The average of `D(ω^k z)^{N}` over `k` is a polynomial in `X`, `Y Z` and `Y³ +
Z³` (`average_pow`), and its real part is a polynomial in `A`, `cosh(3μ/T)`, `|tr P|²` and `Re (tr
P)³`. It is positive on the region allowed by the two inequalities for the trace of a matrix of
`SU(3)` (`LGTLean/Models/SubsetMethod/Certificates.lean`).
-/

open Matrix

namespace LGT.SubsetMethod

/-- The primitive third root of unity `ω = exp(2πi/3)`. -/
noncomputable def ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- **The weight of a center subset** for `Nf` flavors, `σ(Ω_P) = (1/6) ∑_k det^{Nf} D(P_k) + c.c.`
with `P_k = ω^k P`. Here `μ` and `μc` are the chemical potential and the effective mass divided by
the temperature, and the positive factor `2^{-3 N_t}` of the source for every flavor is left out. -/
noncomputable def subsetWeight (Nf : ℕ) (μ μc : ℝ) (P : Matrix (Fin 3) (Fin 3) ℂ) : ℂ :=
  (1 / 6) * ∑ k : Fin 3, diracDet (ω ^ (k : ℕ) • P) (Real.exp μ) (Real.exp (-μ))
      (2 * Real.cosh μc) ^ Nf +
    (starRingEnd ℂ) ((1 / 6) * ∑ k : Fin 3, diracDet (ω ^ (k : ℕ) • P) (Real.exp μ)
      (Real.exp (-μ)) (2 * Real.cosh μc) ^ Nf)

theorem ω_pow_three : ω ^ 3 = 1 := by
  rw [ω, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
  exact ⟨1, by push_cast; ring⟩

theorem ω_ne_one : ω ≠ 1 := by
  intro h
  rw [ω, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 : (1 : ℂ) = 3 * n := by
    have : (2 * Real.pi * Complex.I : ℂ) * 1 = (2 * Real.pi * Complex.I : ℂ) * (3 * n) := by
      linear_combination 3 * hn
    exact mul_left_cancel₀ h1 this
  have h3 : (1 : ℤ) = 3 * n := by exact_mod_cast h2
  omega

theorem ω_sum : ω ^ 2 + ω + 1 = 0 := by
  have h : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination ω_pow_three
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ω_ne_one)

theorem conj_ω_mul : (starRingEnd ℂ) ω * ω = 1 := by
  rw [ω, ← Complex.exp_conj, ← Complex.exp_add, Complex.exp_eq_one_iff]
  refine ⟨0, ?_⟩
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- The sum of powers over the center, for one to six flavors. -/
def averagePoly : ℕ → ℂ → ℂ → ℂ → ℂ
  | 1, X, _, _ => X
  | 2, X, Q, _ => X ^ 2 + 2 * Q
  | 3, X, Q, R => X ^ 3 + 6 * X * Q + R
  | 4, X, Q, R => X ^ 4 + 12 * X ^ 2 * Q + 4 * X * R + 6 * Q ^ 2
  | 5, X, Q, R => X ^ 5 + 20 * X ^ 3 * Q + 10 * X ^ 2 * R + 30 * X * Q ^ 2 + 5 * (Q * R)
  | 6, X, Q, R => X ^ 6 + 30 * X ^ 4 * Q + 20 * X ^ 3 * R + 90 * X ^ 2 * Q ^ 2 + 30 * X * (Q * R) +
      18 * Q ^ 3 + R ^ 2
  | _, _, _, _ => 0

/-- **The average over the center** of a power of `X + Y + Z`, where the three parts have triality
zero, one and two. -/
theorem average_pow (X Y Z : ℂ) {N : ℕ} (h1 : 1 ≤ N) (h6 : N ≤ 6) :
    (X + Y + Z) ^ N + (X + ω * Y + ω ^ 2 * Z) ^ N + (X + ω ^ 2 * Y + ω * Z) ^ N =
      3 * averagePoly N X (Y * Z) (Y ^ 3 + Z ^ 3) := by
  have h : ω ^ 2 = -1 - ω := by linear_combination ω_sum
  have p3 : ω ^ 3 = 1 := ω_pow_three
  have p4 : ω ^ 4 = ω := by linear_combination ω * p3
  have p5 : ω ^ 5 = -1 - ω := by linear_combination ω ^ 2 * p3 + h
  have p6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * p3
  have p7 : ω ^ 7 = ω := by linear_combination ω * p6
  have p8 : ω ^ 8 = -1 - ω := by linear_combination ω ^ 2 * p6 + h
  have p9 : ω ^ 9 = 1 := by linear_combination (ω ^ 6) * p3 + p6
  have p10 : ω ^ 10 = ω := by linear_combination ω * p9
  have p11 : ω ^ 11 = -1 - ω := by linear_combination ω ^ 2 * p9 + h
  have p12 : ω ^ 12 = 1 := by linear_combination (ω ^ 6 + 1) * p6
  interval_cases N <;> simp only [averagePoly] <;> ring_nf <;>
    simp only [h, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12] <;> ring

/-! ### The parts of the determinant -/

/-- The part of triality zero. -/
def complexX (z z' A t u : ℂ) : ℂ := z ^ 3 + z' ^ 3 + A * (A ^ 2 - 3 + t * u)

/-- The part of triality one. -/
def complexY (z z' A t u : ℂ) : ℂ := z * ((A ^ 2 - 2) * t + u ^ 2) + z' ^ 2 * (A * t)

/-- The part of triality two. -/
def complexZ (z z' A t u : ℂ) : ℂ := z ^ 2 * (A * u) + z' * ((A ^ 2 - 2) * u + t ^ 2)

/-- The determinant splits into the three parts, with `t = tr P` and `u` its conjugate. -/
theorem prod_eq_parts {a b c z z' : ℂ} (A : ℂ) (hz : z * z' = 1) (h : a * b * c = 1) :
    (z * a ^ 2 + A * a + z') * (z * b ^ 2 + A * b + z') * (z * c ^ 2 + A * c + z') =
      complexX z z' A (a + b + c) (a * b + b * c + c * a) +
      complexY z z' A (a + b + c) (a * b + b * c + c * a) +
      complexZ z z' A (a + b + c) (a * b + b * c + c * a) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hz' : z' = z⁻¹ := eq_inv_of_mul_eq_one_right hz
  have hc0 : a * b ≠ 0 := fun h0 ↦ by rw [h0] at h; simp at h
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hc0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hc0
  have hcc : c = (a * b)⁻¹ := eq_inv_of_mul_eq_one_left (by linear_combination h)
  rw [hz', hcc]
  simp only [complexX, complexY, complexZ]
  field_simp
  ring

theorem diracDet_smul (P : Matrix (Fin 3) (Fin 3) ℂ) (w z z' A : ℂ) :
    diracDet (w • P) z z' A = diracDet P (z * w) (z' * (starRingEnd ℂ) w) A := by
  rw [diracDet, diracDet, Matrix.conjTranspose_smul, smul_smul, smul_smul]
  rfl

/-- **The sum over the center** of the powers of the determinant. -/
theorem sum_center {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P ∈ specialUnitaryGroup (Fin 3) ℂ)
    {a b c z z' : ℂ} (A : ℂ) (hz : z * z' = 1) (h : a * b * c = 1) (hdet : ∀ x : ℂ,
      (P - x • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = (a - x) * (b - x) * (c - x))
    {N : ℕ} (h1 : 1 ≤ N) (h6 : N ≤ 6) :
    ∑ k : Fin 3, diracDet (ω ^ (k : ℕ) • P) z z' A ^ N =
      3 * averagePoly N (complexX z z' A (a + b + c) (a * b + b * c + c * a))
        (complexY z z' A (a + b + c) (a * b + b * c + c * a) *
          complexZ z z' A (a + b + c) (a * b + b * c + c * a))
        (complexY z z' A (a + b + c) (a * b + b * c + c * a) ^ 3 +
          complexZ z z' A (a + b + c) (a * b + b * c + c * a) ^ 3) := by
  have hω := ω_pow_three
  have hωc := conj_ω_mul
  have hc : (starRingEnd ℂ) ω = ω ^ 2 := by
    linear_combination ω ^ 2 * hωc - (starRingEnd ℂ) ω * hω
  have hD (w w' : ℂ) (hw : w * w' = 1) (hwc : (starRingEnd ℂ) w = w') :
      diracDet (w • P) z z' A = complexX (z * w) (z' * w') A (a + b + c) (a * b + b * c + c * a) +
        complexY (z * w) (z' * w') A (a + b + c) (a * b + b * c + c * a) +
        complexZ (z * w) (z' * w') A (a + b + c) (a * b + b * c + c * a) := by
    have h2 : z * w * (z' * w') = 1 := by linear_combination w * w' * hz + hw
    rw [diracDet_smul, hwc, diracDet_eq_prod hP A h2 hdet, prod_eq_parts A h2 h]
  rw [← average_pow _ _ _ h1 h6, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
  rw [hD 1 1 (by ring) (by simp), hD ω (ω ^ 2) (by linear_combination hω) hc,
    hD (ω ^ 2) ω (by linear_combination hω) (by
      rw [map_pow, hc]; linear_combination ω * hω)]
  have e4 : ω ^ 4 = ω := by linear_combination ω * hω
  have e6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hω
  congr 2
  · congr 1
    simp only [complexX, complexY, complexZ, mul_one]
  · congr 1
    simp only [complexX, complexY, complexZ, mul_pow, ← pow_mul]
    norm_num
    rw [hω, e4, e6]
    ring
  · simp only [complexX, complexY, complexZ, mul_pow, ← pow_mul]
    norm_num
    rw [hω, e4, e6]
    ring

/-! ### The real parts -/

section RealParts

variable {z z' t u : ℂ} {A C T τ : ℝ}

theorem YZ_eq (A : ℂ) (hz : z * z' = 1) : complexY z z' A t u * complexZ z z' A t u =
    z ^ 3 * (A * u * ((A ^ 2 - 2) * t + u ^ 2)) +
      ((A ^ 2 - 2) * t + u ^ 2) * ((A ^ 2 - 2) * u + t ^ 2) + A ^ 2 * t * u +
      z' ^ 3 * (A * t * ((A ^ 2 - 2) * u + t ^ 2)) := by
  simp only [complexY, complexZ]
  linear_combination (((A ^ 2 - 2) * t + u ^ 2) * ((A ^ 2 - 2) * u + t ^ 2) +
    A ^ 2 * t * u * (z * z' + 1)) * hz

theorem YZ_cube_eq (A : ℂ) (hz : z * z' = 1) :
    complexY z z' A t u ^ 3 + complexZ z z' A t u ^ 3 =
    z ^ 3 * ((A ^ 2 - 2) * t + u ^ 2) ^ 3 + 3 * ((A ^ 2 - 2) * t + u ^ 2) ^ 2 * (A * t) +
      3 * ((A ^ 2 - 2) * t + u ^ 2) * (A * t) ^ 2 * z' ^ 3 + (z' ^ 3) ^ 2 * (A * t) ^ 3 +
      ((z ^ 3) ^ 2 * (A * u) ^ 3 + 3 * z ^ 3 * (A * u) ^ 2 * ((A ^ 2 - 2) * u + t ^ 2) +
        3 * (A * u) * ((A ^ 2 - 2) * u + t ^ 2) ^ 2 + z' ^ 3 * ((A ^ 2 - 2) * u + t ^ 2) ^ 3) := by
  simp only [complexY, complexZ]
  generalize (A ^ 2 - 2) * t + u ^ 2 = c
  generalize (A ^ 2 - 2) * u + t ^ 2 = d
  linear_combination (3 * c ^ 2 * (A * t) * (z * z' + 1) + 3 * c * (A * t) ^ 2 * z' ^ 3 +
    3 * (A * u) * d ^ 2 * (z * z' + 1) + 3 * (A * u) ^ 2 * d * z ^ 3) * hz

theorem complexX_eq (hC : z ^ 3 + z' ^ 3 = 2 * (C : ℂ)) (hT : t * u = T) : complexX z z' A t u =
    partX A C T := by
  simp only [complexX, partX]
  push_cast
  rw [hC, hT]

/-- `Y Z` as a function of `w = z³` and `w' = z⁻³`. -/
def cubeQ (w w' A t u : ℂ) : ℂ :=
  w * (A * u * ((A ^ 2 - 2) * t + u ^ 2)) +
    ((A ^ 2 - 2) * t + u ^ 2) * ((A ^ 2 - 2) * u + t ^ 2) + A ^ 2 * t * u +
    w' * (A * t * ((A ^ 2 - 2) * u + t ^ 2))

/-- `Y³ + Z³` as a function of `w = z³` and `w' = z⁻³`. -/
def cubeR (w w' A t u : ℂ) : ℂ :=
  w * ((A ^ 2 - 2) * t + u ^ 2) ^ 3 + 3 * ((A ^ 2 - 2) * t + u ^ 2) ^ 2 * (A * t) +
    3 * ((A ^ 2 - 2) * t + u ^ 2) * (A * t) ^ 2 * w' + w' ^ 2 * (A * t) ^ 3 +
    (w ^ 2 * (A * u) ^ 3 + 3 * w * (A * u) ^ 2 * ((A ^ 2 - 2) * u + t ^ 2) +
      3 * (A * u) * ((A ^ 2 - 2) * u + t ^ 2) ^ 2 + w' * ((A ^ 2 - 2) * u + t ^ 2) ^ 3)

variable {w w' : ℂ} (hw : w * w' = 1) (hC : w + w' = 2 * (C : ℂ)) (hT : t * u = T)
  (hτ : t ^ 3 + u ^ 3 = 2 * (τ : ℂ))

include hw hC hT hτ

theorem cubeQ_add : cubeQ w w' A t u + cubeQ w w' A u t = 2 * (partQ A C T τ : ℂ) := by
  have hC' : (C : ℂ) = (w + w') / 2 := by linear_combination -hC / 2
  have hτ' : (τ : ℂ) = (t ^ 3 + u ^ 3) / 2 := by linear_combination -hτ / 2
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simp only [partQ, cubeQ]
  push_cast
  rw [hC', hτ', ← hT, eq_inv_of_mul_eq_one_right hw]
  field_simp
  ring

theorem cubeQ_sq_add : cubeQ w w' A t u ^ 2 + cubeQ w w' A u t ^ 2 =
    2 * (partQsq A C T τ : ℂ) := by
  have hC' : (C : ℂ) = (w + w') / 2 := by linear_combination -hC / 2
  have hτ' : (τ : ℂ) = (t ^ 3 + u ^ 3) / 2 := by linear_combination -hτ / 2
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simp only [partQsq, cubeQ]
  push_cast
  rw [hC', hτ', ← hT, eq_inv_of_mul_eq_one_right hw]
  field_simp
  ring

theorem cubeR_add : cubeR w w' A t u + cubeR w w' A u t = 2 * (partR A C T τ : ℂ) := by
  have hC' : (C : ℂ) = (w + w') / 2 := by linear_combination -hC / 2
  have hτ' : (τ : ℂ) = (t ^ 3 + u ^ 3) / 2 := by linear_combination -hτ / 2
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simp only [partR, cubeR]
  push_cast
  rw [hC', hτ', ← hT, eq_inv_of_mul_eq_one_right hw]
  field_simp
  ring

theorem cubeQR_add : cubeQ w w' A t u * cubeR w w' A t u + cubeQ w w' A u t * cubeR w w' A u t =
    2 * (partQR A C T τ : ℂ) := by
  have hC' : (C : ℂ) = (w + w') / 2 := by linear_combination -hC / 2
  have hτ' : (τ : ℂ) = (t ^ 3 + u ^ 3) / 2 := by linear_combination -hτ / 2
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  simp only [partQR, cubeQ, cubeR]
  push_cast
  rw [hC', hτ', ← hT, eq_inv_of_mul_eq_one_right hw]
  field_simp
  ring

end RealParts

/-! ### The weights -/

/-- The weight of a subset as a real polynomial, for one to five flavors. -/
def sumPoly : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 1 => sum1
  | 2 => sum2
  | 3 => sum3
  | 4 => sum4
  | 5 => sum5
  | _ => fun _ _ _ _ ↦ 0

theorem averagePoly_add {N : ℕ} (h1 : 1 ≤ N) (h5 : N ≤ 5) {X Q R Q' R' : ℂ} {A C T τ : ℝ}
    (hX : X = partX A C T) (hQ : Q + Q' = 2 * (partQ A C T τ : ℂ))
    (hQQ : Q ^ 2 + Q' ^ 2 = 2 * (partQsq A C T τ : ℂ))
    (hR : R + R' = 2 * (partR A C T τ : ℂ))
    (hQR : Q * R + Q' * R' = 2 * (partQR A C T τ : ℂ)) :
    averagePoly N X Q R + averagePoly N X Q' R' = 2 * (sumPoly N A C T τ : ℂ) := by
  interval_cases N <;>
    simp only [averagePoly, sumPoly, sum1, sum2, sum3, sum4, sum5, hX] <;> push_cast
  · ring
  · linear_combination 2 * hQ
  · linear_combination 6 * (partX A C T : ℂ) * hQ + hR
  · linear_combination 12 * (partX A C T : ℂ) ^ 2 * hQ + 4 * (partX A C T : ℂ) * hR + 6 * hQQ
  · linear_combination 20 * (partX A C T : ℂ) ^ 3 * hQ + 10 * (partX A C T : ℂ) ^ 2 * hR +
      30 * (partX A C T : ℂ) * hQQ + 5 * hQR

/-- **The weight of a center subset** as a polynomial in `A = 2 cosh(μ_c/T)`, `cosh(3 μ/T)`, `|tr
P|²` and `Re (tr P)³`. -/
theorem subsetWeight_eq {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P ∈ specialUnitaryGroup (Fin 3) ℂ)
    (μ μc : ℝ) {N : ℕ} (h1 : 1 ≤ N) (h5 : N ≤ 5) :
    subsetWeight N μ μc P = sumPoly N (2 * Real.cosh μc) (Real.cosh (3 * μ))
      (Complex.normSq P.trace) ((P.trace ^ 3).re) := by
  obtain ⟨a, b, c, ha, hb, hc, habc, htr, hdet⟩ := exists_eigenvalues hP
  have hu := conj_trace ha hb hc habc
  have hz : ((Real.exp μ : ℝ) : ℂ) * ((Real.exp (-μ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hw : ((Real.exp μ : ℝ) : ℂ) ^ 3 * ((Real.exp (-μ) : ℝ) : ℂ) ^ 3 = 1 := by
    rw [← mul_pow, hz, one_pow]
  have hC : ((Real.exp μ : ℝ) : ℂ) ^ 3 + ((Real.exp (-μ) : ℝ) : ℂ) ^ 3 =
      2 * ((Real.cosh (3 * μ) : ℝ) : ℂ) := by
    rw [Real.cosh_eq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul]
    push_cast
    ring_nf
  rw [htr]
  generalize hzz : ((Real.exp μ : ℝ) : ℂ) = z at *
  generalize hzz' : ((Real.exp (-μ) : ℝ) : ℂ) = z' at *
  have hzc : (starRingEnd ℂ) z = z := by rw [← hzz, Complex.conj_ofReal]
  have hzc' : (starRingEnd ℂ) z' = z' := by rw [← hzz', Complex.conj_ofReal]
  generalize ht : a + b + c = t at *
  generalize hu' : a * b + b * c + c * a = u at *
  have hut : (starRingEnd ℂ) u = t := by rw [← hu, Complex.conj_conj]
  have hT : t * u = ((Complex.normSq t : ℝ) : ℂ) := by rw [← hu, Complex.mul_conj]
  have hτ : t ^ 3 + u ^ 3 = 2 * (((t ^ 3).re : ℝ) : ℂ) := by
    rw [Complex.re_eq_add_conj, map_pow, hu]; ring
  have hT' : u * t = ((Complex.normSq t : ℝ) : ℂ) := by rw [mul_comm, hT]
  let A : ℝ := 2 * Real.cosh μc
  have hA : (2 * (Real.cosh μc : ℂ)) = (A : ℂ) := by simp only [A]; push_cast; rfl
  have hS := sum_center hP (A : ℂ) hz habc hdet h1 (h5.trans (by norm_num))
  rw [ht, hu'] at hS
  have hY : complexY z z' A t u * complexZ z z' A t u = cubeQ (z ^ 3) (z' ^ 3) A t u := YZ_eq _ hz
  have hR : complexY z z' A t u ^ 3 + complexZ z z' A t u ^ 3 = cubeR (z ^ 3) (z' ^ 3) A t u :=
    YZ_cube_eq _ hz
  have hX := complexX_eq (A := A) hC hT
  rw [hY, hR, hX] at hS
  have hSc : (starRingEnd ℂ) (averagePoly N (partX A (Real.cosh (3 * μ)) (Complex.normSq t))
      (cubeQ (z ^ 3) (z' ^ 3) A t u) (cubeR (z ^ 3) (z' ^ 3) A t u)) =
      averagePoly N (partX A (Real.cosh (3 * μ)) (Complex.normSq t))
        (cubeQ (z ^ 3) (z' ^ 3) A u t) (cubeR (z ^ 3) (z' ^ 3) A u t) := by
    have e1 : (starRingEnd ℂ) (cubeQ (z ^ 3) (z' ^ 3) A t u) = cubeQ (z ^ 3) (z' ^ 3) A u t := by
      simp only [cubeQ, map_add, map_mul, map_sub, map_pow, map_ofNat, hzc, hzc', hu, hut,
        Complex.conj_ofReal]
    have e2 : (starRingEnd ℂ) (cubeR (z ^ 3) (z' ^ 3) A t u) = cubeR (z ^ 3) (z' ^ 3) A u t := by
      simp only [cubeR, map_add, map_mul, map_sub, map_pow, map_ofNat, hzc, hzc', hu, hut,
        Complex.conj_ofReal]
    interval_cases N <;> simp only [averagePoly, map_add, map_mul, map_pow, map_ofNat, e1, e2,
      Complex.conj_ofReal]
  have hfin := averagePoly_add (N := N) h1 h5 rfl (cubeQ_add hw hC hT hτ (A := A))
    (cubeQ_sq_add hw hC hT hτ (A := A)) (cubeR_add hw hC hT hτ (A := A))
    (cubeQR_add hw hC hT hτ (A := A))
  rw [subsetWeight, hzz, hzz', hA, hS]
  simp only [map_mul, map_div₀, map_one, map_ofNat, hSc]
  linear_combination hfin / 2

/-- **The center subsets of one-dimensional QCD have positive weights for up to five flavors.** For
`N_f = 1, …, 5`, every Polyakov loop `P ∈ SU(3)`, every real chemical potential and every mass, the
weight `σ(Ω_P)` is real and positive. This is the claim of arXiv:1307.1416 for `N_f = 2, …, 5`. -/
theorem subsetWeight_pos {P : Matrix (Fin 3) (Fin 3) ℂ} (hP : P ∈ specialUnitaryGroup (Fin 3) ℂ)
    (μ μc : ℝ) {Nf : ℕ} (h1 : 1 ≤ Nf) (h5 : Nf ≤ 5) :
    ∃ w : ℝ, subsetWeight Nf μ μc P = w ∧ 0 < w := by
  refine ⟨_, subsetWeight_eq hP μ μc h1 h5, ?_⟩
  obtain ⟨a, b, c, ha, hb, hc, habc, htr, -⟩ := exists_eigenvalues hP
  have hA : 2 ≤ 2 * Real.cosh μc := by linarith [Real.one_le_cosh μc]
  have hC := Real.one_le_cosh (3 * μ)
  have hT := Complex.normSq_nonneg P.trace
  have h2 := neg_le_re_cube P.trace
  have h3 := deltoid_le ha hb hc habc
  rw [← htr] at h3
  interval_cases Nf
  · exact sum1_pos hA hC hT h2 h3
  · exact sum2_pos hA hC hT h2 h3
  · exact sum3_pos hA hC hT h2 h3
  · exact sum4_pos hA hC hT h2 h3
  · exact sum5_pos hA hC hT h2 h3

/-- **For six flavors there is a negative weight**: at zero mass, for `P = diag(1, -1, -1)` and the
chemical potential with `cosh(3 μ/T) = 9`, that is `μ/T ≈ 0.962`. -/
theorem exists_subsetWeight_neg : ∃ P ∈ specialUnitaryGroup (Fin 3) ℂ, ∃ μ : ℝ,
    subsetWeight 6 μ 0 P = -193393034 := by
  let P : Matrix (Fin 3) (Fin 3) ℂ := diagonal ![1, -1, -1]
  have hP : P ∈ specialUnitaryGroup (Fin 3) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_three, star_apply]
    · simp [P, det_diagonal, Fin.prod_univ_three]
  obtain ⟨x, hx⟩ : ∃ x : ℝ, Real.cosh x = 9 := ⟨Real.arcosh 9, Real.cosh_arcosh (by norm_num)⟩
  refine ⟨P, hP, x / 3, ?_⟩
  have hdet (y : ℂ) : (P - y • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det =
      (1 - y) * (-1 - y) * (-1 - y) := by
    simp [P, det_fin_three]
  have hz : ((Real.exp (x / 3) : ℝ) : ℂ) * ((Real.exp (-(x / 3)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  have hw : ((Real.exp (x / 3) : ℝ) : ℂ) ^ 3 * ((Real.exp (-(x / 3)) : ℝ) : ℂ) ^ 3 = 1 := by
    rw [← mul_pow, hz, one_pow]
  have hC : ((Real.exp (x / 3) : ℝ) : ℂ) ^ 3 + ((Real.exp (-(x / 3)) : ℝ) : ℂ) ^ 3 = 18 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have h9 : Real.exp x + Real.exp (-x) = 18 := by
      rw [Real.cosh_eq] at hx; linarith
    have h3 : ((3 : ℕ) : ℝ) * (x / 3) = x := by push_cast; ring
    have h4 : ((3 : ℕ) : ℝ) * -(x / 3) = -x := by push_cast; ring
    rw [h3, h4, ← Complex.ofReal_add, h9]
    norm_num
  have hS := sum_center hP (2 : ℂ) hz (by norm_num) hdet (N := 6) (by norm_num) le_rfl
  have hX : complexX (Real.exp (x / 3)) (Real.exp (-(x / 3))) 2 (1 + -1 + -1)
      (1 * -1 + -1 * -1 + -1 * 1) = 22 := by
    simp only [complexX]; linear_combination hC
  have hQ : cubeQ (((Real.exp (x / 3) : ℝ) : ℂ) ^ 3) (((Real.exp (-(x / 3)) : ℝ) : ℂ) ^ 3) 2
      (1 + -1 + -1) (1 * -1 + -1 * -1 + -1 * 1) = 41 := by
    simp only [cubeQ]; linear_combination 2 * hC
  have hR : cubeR (((Real.exp (x / 3) : ℝ) : ℂ) ^ 3) (((Real.exp (-(x / 3)) : ℝ) : ℂ) ^ 3) 2
      (1 + -1 + -1) (1 * -1 + -1 * -1 + -1 * 1) = -2822 := by
    simp only [cubeR]
    linear_combination (-13 - 8 * (((Real.exp (x / 3) : ℝ) : ℂ) ^ 3 +
      ((Real.exp (-(x / 3)) : ℝ) : ℂ) ^ 3 + 18)) * hC + 16 * hw
  have hQ' := (YZ_eq (t := 1 + -1 + -1) (u := 1 * -1 + -1 * -1 + -1 * 1) 2 hz).trans hQ
  have hR' := (YZ_cube_eq (t := 1 + -1 + -1) (u := 1 * -1 + -1 * -1 + -1 * 1) 2 hz).trans hR
  rw [hX, hQ', hR'] at hS
  have hval : ∑ k : Fin 3, diracDet (ω ^ (k : ℕ) • P) (Real.exp (x / 3)) (Real.exp (-(x / 3)))
      (2 * Real.cosh 0) ^ 6 = 3 * -193393034 := by
    rw [Real.cosh_zero, Complex.ofReal_one, mul_one, hS]
    norm_num [averagePoly]
  rw [subsetWeight, hval]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_neg]
  norm_num

end LGT.SubsetMethod
