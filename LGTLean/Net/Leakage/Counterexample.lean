/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# The printed long-time leakage bound fails for `r > 0`

Theorem `thm:long_time_bound` of Tong, Albert, McClean, Preskill and Su (arXiv:2110.06942,
`main_quantum.tex`, lines 825–836) states, for `H = H_W + H_R` with
`‖H_W Π_{[-Λ,Λ]}‖ ≤ χ (Λ + 1)^r` and `H_W` changing the quantum number by at most one, that
`‖Π̄_{[-Λ(t),Λ(t)]} e^{-itH} Π_{[-Λ₀,Λ₀]}‖ ≤ J / (2^{Δ-1} (Δ!)^{1-r})`, where
`J = ⌈((Λ₀^{1-r} + 2 χ |t| (1-r) (Δ-1))^{1/(1-r)} - Λ₀) / (Δ-1)⌉` and `Λ(t) = Λ₀ + J (Δ-1)`.

**Corrected (false-source, long-time bound):** For `r = 1/2`, `χ = 1`, `Λ₀ = 0`, `Δ = 2`, `t = 1` one has `J = 1` and
`Λ(1) = 1` (`ManyBody.Leakage.Counterexample.longTimeSteps_eq_one`), so the bound claimed for the
part of quantum number `≥ 2` is `1 / (2 √2) ≈ 0.354`. For the path of three levels,
`H_W |0⟩ = |1⟩`, `H_W |1⟩ = |0⟩ + |2⟩`, `H_W |2⟩ = |1⟩` and `H_R = 0`, the hypotheses hold
(`ManyBody.Leakage.Counterexample.path_apply_eq_zero`,
`ManyBody.Leakage.Counterexample.norm_path_mulVec_le`), and the amplitude of `|2⟩` in `e^{-iH} |0⟩`
is `(cos √2 - 1) / 2 ≈ -0.422` (`ManyBody.Leakage.Counterexample.exp_path_two_zero`), which is
larger (`ManyBody.Leakage.Counterexample.bound_lt_norm_exp_path`).

The error is in `eq:Tj_lower_bound` (lines 853–861): with
`T_j = T_{j-1} + 1 / (2 χ (Λ_{j-1} + 1)^r)` the integral comparison that is quoted gives a lower
bound by `∫ dw / w^r` over `[Λ₁, Λ_{J+1}]`, not over `[Λ₀, Λ_J]`, and for `Λ₀ = 0`, `Δ = 2`,
`J = 1` the inequality reads `1 / (2 χ) ≥ 1 / (2 χ (1 - r))`. For `r = 0` it is an equality and
the theorem holds. The conclusions that the source draws, of the form
`Λ(t)^{1-r} = Λ₀^{1-r} + O(χ t)`, are not affected; a correct bound with explicit constants is
`ManyBody.UnitaryFlow.IsEvolution.leakage_long_time`. See
`docs/paper-gaps/tamps22_long_time_leakage.tex`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped Nat

noncomputable section

namespace ManyBody

namespace Leakage

namespace Counterexample

/-- The number of time steps in `thm:long_time_bound` of arXiv:2110.06942 (lines 825–836), as
printed. The cutoff there is `Λ(t) = Λ₀ + J (Δ - 1)`, and the bound `J / (2^{Δ-1} (Δ!)^{1-r})`. -/
def longTimeSteps (χ r Λ₀ : ℝ) (Δ : ℕ) (t : ℝ) : ℤ :=
  ⌈1 / ((Δ : ℝ) - 1) *
    ((Λ₀ ^ (1 - r) + 2 * χ * |t| * (1 - r) * ((Δ : ℝ) - 1)) ^ (1 / (1 - r)) - Λ₀)⌉

/-- For `χ = 1`, `r = 1/2`, `Λ₀ = 0`, `Δ = 2` and `t = 1` the source uses one step. -/
theorem longTimeSteps_eq_one : longTimeSteps 1 (1 / 2) 0 2 1 = 1 := by
  have h : ((0 : ℝ) ^ (1 - 1 / 2 : ℝ)) = 0 := Real.zero_rpow (by norm_num)
  rw [longTimeSteps, h]
  norm_num

/-- The Hamiltonian of the counterexample: the path of three levels `0`, `1`, `2`. -/
def path : Matrix (Fin 3) (Fin 3) ℂ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]

theorem isHermitian_path : path.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [path, Matrix.conjTranspose_apply]

/-- The path changes the level by at most one. -/
theorem path_apply_eq_zero {i j : Fin 3} (h : 1 < |(i : ℤ) - j|) : path i j = 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [path]

/-- On the levels at most `Λ` the path has norm at most `(Λ + 1)^{1/2}`. -/
theorem norm_path_mulVec_le (L : ℕ) (x : Fin 3 → ℂ) (hx : ∀ i : Fin 3, L < i → x i = 0) :
    ‖WithLp.toLp 2 (path *ᵥ x)‖ ≤ ((L : ℝ) + 1) ^ (1 / 2 : ℝ) * ‖WithLp.toLp 2 x‖ := by
  rw [← Real.sqrt_eq_rpow, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have h0 : (path *ᵥ x) 0 = x 1 := by simp [path, mulVec, dotProduct, Fin.sum_univ_three]
  have h1 : (path *ᵥ x) 1 = x 0 + x 2 := by simp [path, mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : (path *ᵥ x) 2 = x 1 := by simp [path, mulVec, dotProduct, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, h0, h1, h2]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · rw [hx 1 (by simp), hx 2 (by simp)]
    simp
  · have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have h3 : ‖x 0 + x 2‖ ^ 2 ≤ 2 * (‖x 0‖ ^ 2 + ‖x 2‖ ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (x 0) (x 2)) 2
      nlinarith [sq_nonneg (‖x 0‖ - ‖x 2‖)]
    nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]

/-- **The evolved amplitude.** The component of `e^{-iH} |0⟩` on level `2` is
`(cos √2 - 1) / 2`. -/
theorem exp_path_two_zero :
    NormedSpace.exp (-Complex.I • path) 2 0 = ((Real.cos √2 - 1) / 2 : ℝ) := by
  set s : ℂ := ((√2 : ℝ) : ℂ) with hs
  have hss : s * s = 2 := by
    rw [hs, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  let P : Matrix (Fin 3) (Fin 3) ℂ := !![1, 1, 1; s, 0, -s; 1, -1, 1]
  let Q : Matrix (Fin 3) (Fin 3) ℂ :=
    !![1 / 4, s / 4, 1 / 4; 1 / 2, 0, -1 / 2; 1 / 4, -s / 4, 1 / 4]
  let d : Fin 3 → ℂ := ![-Complex.I * s, 0, Complex.I * s]
  have hPQ : P * Q = 1 := by
    have h : ∀ i j, (P * Q) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j +
        if i = 1 ∧ j = 1 then (s * s - 2) / 2 else 0 := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [P, Q, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
    ext i j
    rw [h, hss, sub_self, zero_div, ite_self, add_zero]
  have hQP : Q * P = 1 := mul_eq_one_comm.1 hPQ
  let u : (Matrix (Fin 3) (Fin 3) ℂ)ˣ := ⟨P, Q, hPQ, hQP⟩
  have hdiag : -Complex.I • path = (u : Matrix (Fin 3) (Fin 3) ℂ) * diagonal d *
      ((u⁻¹ : (Matrix (Fin 3) (Fin 3) ℂ)ˣ) : Matrix (Fin 3) (Fin 3) ℂ) := by
    change -Complex.I • path = P * diagonal d * Q
    have h : -Complex.I • path * P = P * diagonal d := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, d, path, Matrix.mul_apply, Fin.sum_univ_three] <;>
        linear_combination (Complex.I : ℂ) * hss
    rw [← h, Matrix.mul_assoc, hPQ, Matrix.mul_one]
  rw [hdiag, Matrix.exp_units_conj, Matrix.exp_diagonal]
  change (P * diagonal (NormedSpace.exp d) * Q) 2 0 = _
  have hexp : ∀ i, NormedSpace.exp d i = Complex.exp (d i) := fun i ↦ by
    rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, hexp]
  have h1 : Complex.exp (-Complex.I * s) = Complex.exp (-s * Complex.I) := by ring_nf
  have h2 : Complex.exp (Complex.I * s) = Complex.exp (s * Complex.I) := by ring_nf
  have hrhs : (((Real.cos √2 - 1) / 2 : ℝ) : ℂ) =
      ((Complex.exp (s * Complex.I) + Complex.exp (-s * Complex.I)) / 2 - 1) / 2 := by
    push_cast
    rw [Complex.cos]
  rw [hrhs, ← h1, ← h2]
  simp [P, Q, d]
  ring

/-- **The printed bound is violated.** At the parameters of
`ManyBody.Leakage.Counterexample.longTimeSteps_eq_one` the claimed bound `J / (2^{Δ-1} (Δ!)^{1-r})`
is smaller than the amplitude of `e^{-iH} |0⟩` on level `2`, which lies outside `[-Λ(1), Λ(1)]`,
`Λ(1) = 1`. -/
theorem bound_lt_norm_exp_path :
    (longTimeSteps 1 (1 / 2) 0 2 1 : ℝ) / (2 ^ (2 - 1) * (2 ! : ℝ) ^ (1 - 1 / 2 : ℝ)) <
      ‖NormedSpace.exp (-Complex.I • path) 2 0‖ := by
  rw [longTimeSteps_eq_one, exp_path_two_zero, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hcos : Real.cos √2 ≤ 0.18 := by
    have hb := Real.cos_bound (x := √2 / 2) (by
      rw [abs_of_pos (by positivity)]
      nlinarith)
    have h4 : |√2 / 2| ^ 4 = 1 / 4 := by
      rw [abs_of_pos (by positivity), show (√2 / 2) ^ 4 = (√2 * √2) ^ 2 / 16 by ring, hsq]
      norm_num
    have h5 : (√2 / 2) ^ 2 = 1 / 2 := by
      rw [show (√2 / 2) ^ 2 = √2 * √2 / 4 by ring, hsq]
      norm_num
    rw [h4, h5, abs_le] at hb
    have h6 := Real.cos_two_mul (√2 / 2)
    rw [show 2 * (√2 / 2) = √2 by ring] at h6
    rw [h6]
    nlinarith [hb.1, hb.2]
  have hrhs : (0.41 : ℝ) ≤ |(Real.cos √2 - 1) / 2| := by
    rw [abs_of_neg (by linarith)]
    linarith
  refine lt_of_lt_of_le ?_ hrhs
  have hpow : ((2 ! : ℕ) : ℝ) ^ (1 - 1 / 2 : ℝ) = √2 := by
    rw [Real.sqrt_eq_rpow]
    norm_num
  rw [hpow]
  have h14 : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [div_lt_iff₀ (by positivity)]
  push_cast
  nlinarith

end Counterexample

end Leakage

end ManyBody

end
