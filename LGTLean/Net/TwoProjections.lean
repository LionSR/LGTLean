/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RealRotation
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.LinearCombination

/-!
# The gap of a sum of two operators of rank one

For real vectors `A`, `B` with `⟨A, A⟩ = a`, `⟨B, B⟩ = h`, `⟨A, B⟩ = m` let
`T = |A⟩⟨A| + |B⟩⟨B|` and `δ = √((a - h)² + 4 m²) > 0`.

* `LGT.exists_gap_two_rankOne`: **the largest eigenvalue of `T` is `t = (a + h + δ) / 2`, it is
  simple, and all others are at most `t - δ`**: there is a unit vector `Ω` with `T Ω = t Ω` and
  `t - T ≥ δ (1 - |Ω⟩⟨Ω|)`.

The statement mentions no gauge theory; the file belongs in QICLean.
-/

open Matrix

noncomputable section

namespace LGT

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The gap of two operators of rank one.** See the module docstring; the positivity is stated as
a product `Cᵀ C`. -/
theorem exists_gap_two_rankOne {A B : n → ℝ} {a h m : ℝ} (hA : A ⬝ᵥ A = a) (hB : B ⬝ᵥ B = h)
    (hm : A ⬝ᵥ B = m) (hδ : 0 < √((a - h) ^ 2 + (2 * m) ^ 2)) :
    ∃ Ω : n → ℝ, Ω ⬝ᵥ Ω = 1 ∧ (vecMulVec A A + vecMulVec B B) *ᵥ Ω =
        ((a + h + √((a - h) ^ 2 + (2 * m) ^ 2)) / 2) • Ω ∧
      ∃ C : Matrix n n ℝ, ((a + h + √((a - h) ^ 2 + (2 * m) ^ 2)) / 2) • (1 : Matrix n n ℝ) -
        (vecMulVec A A + vecMulVec B B) - √((a - h) ^ 2 + (2 * m) ^ 2) •
          (1 - vecMulVec Ω Ω) = Cᵀ * C := by
  obtain ⟨x, y, hxy, hD, hO⟩ := QubitField.exists_rotation (2 * m) (a - h)
  rw [add_comm ((2 * m) ^ 2)] at hD hO
  set δ := √((a - h) ^ 2 + (2 * m) ^ 2) with hδd
  have hB' : B ⬝ᵥ A = m := by rw [dotProduct_comm, hm]
  set V := x • A + y • B with hV
  set W := -y • A + x • B with hW
  set t := (a + h + δ) / 2 with ht
  set s := (a + h - δ) / 2 with hs
  have hVV : V ⬝ᵥ V = t := by
    simp only [hV, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hA, hB, hm, hB']
    rw [ht]
    linear_combination (x ^ 2 - y ^ 2) / 2 * hD + x * y * hO +
      ((a + h) / 2 + δ / 2 * (x ^ 2 + y ^ 2 + 1)) * hxy
  have hWW : W ⬝ᵥ W = s := by
    simp only [hW, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hA, hB, hm, hB']
    rw [hs]
    linear_combination -(x ^ 2 - y ^ 2) / 2 * hD - x * y * hO +
      ((a + h) / 2 - δ / 2 * (x ^ 2 + y ^ 2 + 1)) * hxy
  have hVW : V ⬝ᵥ W = 0 := by
    simp only [hV, hW, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, hA, hB, hm, hB']
    linear_combination -x * y * hD + (x ^ 2 - y ^ 2) / 2 * hO
  have hWV : W ⬝ᵥ V = 0 := by rw [dotProduct_comm, hVW]
  have hT : vecMulVec A A + vecMulVec B B = vecMulVec V V + vecMulVec W W := by
    ext i j
    simp only [Matrix.add_apply, vecMulVec_apply, hV, hW, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(A i * A j + B i * B j) * hxy
  have hs0 : 0 ≤ s := hWW ▸ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (W i)
  have ht0 : 0 < t := by linarith [show t = s + δ by rw [ht, hs]; ring]
  set Ω := (√t)⁻¹ • V with hΩ
  have hsq : (√t)⁻¹ * (√t)⁻¹ = t⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt ht0.le]
  have hΩΩ : Ω ⬝ᵥ Ω = 1 := by
    rw [hΩ, smul_dotProduct, dotProduct_smul, hVV, smul_eq_mul, smul_eq_mul, ← mul_assoc, hsq,
      inv_mul_cancel₀ ht0.ne']
  have hE : vecMulVec V V = t • vecMulVec Ω Ω := by
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, hΩ, Pi.smul_apply, smul_eq_mul]
    have h1 : t * ((√t)⁻¹ * (√t)⁻¹) = 1 := by rw [hsq, mul_inv_cancel₀ ht0.ne']
    linear_combination -(V i * V j) * h1
  have hWΩ : W ⬝ᵥ Ω = 0 := by rw [hΩ, dotProduct_smul, hWV, smul_zero]
  have hΩW : Ω ⬝ᵥ W = 0 := by rw [dotProduct_comm, hWΩ]
  refine ⟨Ω, hΩΩ, ?_, ?_⟩
  · rw [hT, hE, add_mulVec, smul_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, hΩΩ, hWΩ]
    simp
  · set N := s • (1 - vecMulVec Ω Ω) - vecMulVec W W with hN
    have hN1 : t • (1 : Matrix n n ℝ) - (vecMulVec A A + vecMulVec B B) -
        δ • (1 - vecMulVec Ω Ω) = N := by
      rw [hT, hE, hN]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [ht, hs]
      ring
    have hNt : Nᵀ = N := by
      rw [hN, transpose_sub, transpose_smul, transpose_sub, transpose_one, transpose_vecMulVec,
        transpose_vecMulVec]
    have hNN : N * N = s • N := by
      have h1 : vecMulVec Ω Ω * vecMulVec Ω Ω = vecMulVec Ω Ω := by
        rw [vecMulVec_mul_vecMulVec, hΩΩ, one_smul]
      have h2 : vecMulVec W W * vecMulVec W W = s • vecMulVec W W := by
        rw [vecMulVec_mul_vecMulVec, hWW, vecMulVec_smul]
      have h3 : vecMulVec Ω Ω * vecMulVec W W = 0 := by
        rw [vecMulVec_mul_vecMulVec, hΩW, zero_smul, vecMulVec_zero]
      have h4 : vecMulVec W W * vecMulVec Ω Ω = 0 := by
        rw [vecMulVec_mul_vecMulVec, hWΩ, zero_smul, vecMulVec_zero]
      have h5 : (1 - vecMulVec Ω Ω) * (1 - vecMulVec Ω Ω) = 1 - vecMulVec Ω Ω := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h1]
        simp
      have h6 : (1 - vecMulVec Ω Ω) * vecMulVec W W = vecMulVec W W := by
        rw [Matrix.sub_mul, h3, Matrix.one_mul, sub_zero]
      have h7 : vecMulVec W W * (1 - vecMulVec Ω Ω) = vecMulVec W W := by
        rw [Matrix.mul_sub, h4, Matrix.mul_one, sub_zero]
      rw [hN, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h2, Matrix.smul_mul, Matrix.mul_smul,
        h5, Matrix.smul_mul, h6, Matrix.mul_smul, h7]
      module
    rw [hN1]
    rcases hs0.eq_or_lt with h0 | h0
    · refine ⟨0, ?_⟩
      have h1 : W = 0 := funext fun i ↦ mul_self_eq_zero.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (W j)).1
          (hWW.trans h0.symm) i (Finset.mem_univ i)
      rw [hN, ← h0, h1]
      simp
    · refine ⟨(√s)⁻¹ • N, ?_⟩
      rw [transpose_smul, hNt, Matrix.smul_mul, Matrix.mul_smul, hNN, smul_smul, smul_smul,
        ← mul_inv, Real.mul_self_sqrt h0.le, inv_mul_cancel₀ h0.ne', one_smul]

end LGT

end
