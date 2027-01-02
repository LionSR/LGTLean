/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkPotential
import LGTLean.Realization.UnitaryLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Roots of special unitary matrices near the identity

Let `U ∈ SU(N)` with `N ‖U - 1‖ < 4` in the Frobenius norm, and let `m ≥ 1`. This file proves that
there is `W ∈ SU(N)` with `W^m = U` and `‖W - 1‖ ≤ (π/2) ‖U - 1‖ / m`.

*Idea of the proof.* Diagonalize `U` with eigenvalues `e^{i x_j}`, `|x_j| ≤ π`, and let `W` have
the same eigenvectors and the eigenvalues `e^{i x_j / m}`. Since `|x| ≤ (π/2) |e^{i x} - 1|`, the
sum of the `x_j` has absolute value at most `(π/2) N ‖U - 1‖ < 2π`. It is a multiple of `2π`
because `det U = 1`, so it vanishes, and `det W = 1`.

## Main results

* `LGT.TransferMatrix.exists_pow_eq`
-/

open Matrix
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace LGT.TransferMatrix

open Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `|e^{i x} - 1| ≤ |x|` for real `x`. -/
theorem norm_exp_mul_I_sub_one_le (x : ℝ) : ‖Complex.exp (x * Complex.I) - 1‖ ≤ |x| := by
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x)
  rwa [mul_comm, Real.norm_eq_abs] at h

/-- `|x| ≤ (π/2) |e^{i x} - 1|` for `|x| ≤ π`. -/
theorem abs_le_norm_exp_sub_one {x : ℝ} (hx : |x| ≤ Real.pi) :
    |x| ≤ Real.pi / 2 * ‖Complex.exp (x * Complex.I) - 1‖ := by
  have h1 : ‖Complex.exp (x * Complex.I) - 1‖ = 2 * |Real.sin (x / 2)| := by
    have h := Complex.norm_exp_I_mul_ofReal_sub_one x
    rw [mul_comm, h, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  have h2 : 2 / Real.pi * |x / 2| ≤ |Real.sin (x / 2)| :=
    Real.mul_abs_le_abs_sin (by rw [abs_div, abs_two]; linarith)
  rw [h1]
  rw [abs_div, abs_two] at h2
  have hpi := Real.pi_pos
  calc |x| = Real.pi * (2 / Real.pi * (|x| / 2)) := by field_simp
    _ ≤ Real.pi * |Real.sin (x / 2)| := mul_le_mul_of_nonneg_left h2 hpi.le
    _ = _ := by ring

/-- The squared Frobenius norm of a diagonal matrix is `∑_i |z_i|²`. -/
theorem norm_diagonal_sq (z : n → ℂ) : ‖diagonal z‖ ^ 2 = ∑ i, ‖z i‖ ^ 2 := by
  rw [← inn_self, inn, diagonal_conjTranspose, diagonal_mul_diagonal, trace_diagonal,
    Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  norm_cast

/-- **Roots near the identity.** If `U ∈ SU(N)` satisfies `N ‖U - 1‖ < 4` in the Frobenius norm,
then for every `m ≥ 1` there is `W ∈ SU(N)` with `W^m = U` and `‖W - 1‖ ≤ (π/2) ‖U - 1‖ / m`. -/
theorem exists_pow_eq (U : specialUnitaryGroup n ℂ)
    (hU : Fintype.card n * ‖(U : Matrix n n ℂ) - 1‖ < 4) {m : ℕ} (hm : 0 < m) :
    ∃ W : specialUnitaryGroup n ℂ, W ^ m = U ∧
      ‖(W : Matrix n n ℂ) - 1‖ ≤ Real.pi / 2 * ‖(U : Matrix n n ℂ) - 1‖ / m := by
  obtain ⟨hUU, hdet⟩ := mem_specialUnitaryGroup_iff.1 U.property
  obtain ⟨V, θ₀, hV, hV', hUV⟩ := RepFunctions.exists_eq_conj_diagonal_exp hUU
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
  -- the principal angles
  let θ : n → ℝ := fun i ↦ (Complex.exp (θ₀ i * Complex.I)).arg
  have hθ : ∀ i, Complex.exp (θ i * Complex.I) = Complex.exp (θ₀ i * Complex.I) := fun i ↦ by
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp (θ₀ i * Complex.I))
    rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h
  have hθpi : ∀ i, |θ i| ≤ Real.pi := fun i ↦ Complex.abs_arg_le_pi _
  -- powers of the matrix with fractional angles
  let W : ℝ → Matrix n n ℂ := fun r ↦ V * diagonal (fun i ↦ Complex.exp ((r * θ i : ℝ) *
    Complex.I)) * Vᴴ
  have hW1 : W 1 = U := by
    simp only [W, one_mul, hθ]; exact hUV.symm
  have hsub : ∀ r, ‖W r - 1‖ ^ 2 = ∑ i, ‖Complex.exp ((r * θ i : ℝ) * Complex.I) - 1‖ ^ 2 :=
    fun r ↦ by
      have e : W r - 1 = V * diagonal (fun i ↦ Complex.exp ((r * θ i : ℝ) * Complex.I) - 1) * Vᴴ
          := by
        have e1 : diagonal (fun i ↦ Complex.exp ((r * θ i : ℝ) * Complex.I) - 1) =
            diagonal (fun i ↦ Complex.exp ((r * θ i : ℝ) * Complex.I)) - (1 : Matrix n n ℂ) := by
          rw [← diagonal_one, diagonal_sub]
        rw [e1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV']
      rw [e, norm_mul_unitary (by rw [conjTranspose_conjTranspose]; exact hV),
        norm_unitary_mul hV, norm_diagonal_sq]
  have hW1' : ‖(U : Matrix n n ℂ) - 1‖ ^ 2 =
      ∑ i, ‖Complex.exp ((θ i : ℝ) * Complex.I) - 1‖ ^ 2 := by
    rw [← hW1, hsub]; simp only [one_mul]
  have hi : ∀ i, ‖Complex.exp ((θ i : ℝ) * Complex.I) - 1‖ ≤ ‖(U : Matrix n n ℂ) - 1‖ := fun i ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hW1']
    exact Finset.single_le_sum
      (f := fun i ↦ ‖Complex.exp ((θ i : ℝ) * Complex.I) - 1‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hθU : ∀ i, |θ i| ≤ Real.pi / 2 * ‖Complex.exp ((θ i : ℝ) * Complex.I) - 1‖ := fun i ↦
    abs_le_norm_exp_sub_one (hθpi i)
  -- the angles add up to zero
  have hsum : ∑ i, θ i = 0 := by
    have h1 : Complex.exp ((∑ i, θ i : ℝ) * Complex.I) = 1 := by
      have h2 : (W 1).det = 1 := by rw [hW1]; exact hdet
      rw [RepFunctions.det_conj_diagonal hV', ← Complex.exp_sum, ← Finset.sum_mul] at h2
      simpa only [one_mul, Complex.ofReal_sum] using h2
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
    have hk' : ∑ i, θ i = k * (2 * Real.pi) := by
      have h3 : ((∑ i, θ i : ℝ) : ℂ) = ((k * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        rw [hk]; push_cast; ring
      exact_mod_cast h3
    have h4 : |∑ i, θ i| < 2 * Real.pi := by
      calc |∑ i, θ i| ≤ ∑ i, |θ i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : n, Real.pi / 2 * ‖(U : Matrix n n ℂ) - 1‖ := Finset.sum_le_sum fun i _ ↦
            (hθU i).trans (mul_le_mul_of_nonneg_left (hi i) (by positivity))
        _ = Real.pi / 2 * (Fintype.card n * ‖(U : Matrix n n ℂ) - 1‖) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
        _ < Real.pi / 2 * 4 := mul_lt_mul_of_pos_left hU (by positivity)
        _ = _ := by ring
    rw [hk', abs_mul, abs_of_pos Real.two_pi_pos] at h4
    have h5 : |(k : ℝ)| < 1 := by
      by_contra h; push Not at h
      nlinarith [Real.two_pi_pos]
    have h6 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h5)
    rw [hk', h6]; simp
  have hmem : W (1 / m) ∈ specialUnitaryGroup n ℂ := mem_specialUnitaryGroup_iff.2
    ⟨RepFunctions.mem_unitaryGroup_conj_diagonal hV' hV _, by
      rw [RepFunctions.det_conj_diagonal hV', ← Complex.exp_sum, ← Finset.sum_mul,
        ← Complex.ofReal_sum, ← Finset.mul_sum, hsum]
      simp⟩
  have hpow : ∀ j : ℕ, W (1 / m) ^ j = W (j / m) := fun j ↦ by
    induction j with
    | zero => simp [W, hV']
    | succ j ih =>
      rw [pow_succ, ih]
      simp only [W]
      rw [Matrix.mul_assoc, Matrix.mul_assoc V _ Vᴴ, ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul,
        ← Matrix.mul_assoc, Matrix.mul_assoc V, diagonal_mul_diagonal]
      congr 3
      funext i
      rw [← Complex.exp_add]
      congr 1
      push_cast; ring
  refine ⟨⟨W (1 / m), hmem⟩, Subtype.ext ?_, ?_⟩
  · rw [SubmonoidClass.coe_pow, hpow, div_self hm0.ne', hW1]
  · refine le_of_sq_le_sq ?_ (by positivity)
    change ‖W (1 / m) - 1‖ ^ 2 ≤ _
    rw [hsub, div_pow, mul_pow, hW1', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc _ ≤ |1 / m * θ i| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_exp_mul_I_sub_one_le _) 2
      _ = |θ i| ^ 2 / m ^ 2 := by rw [abs_mul, abs_of_pos (by positivity)]; ring
      _ ≤ (Real.pi / 2 * ‖Complex.exp ((θ i : ℝ) * Complex.I) - 1‖) ^ 2 / m ^ 2 := by
          gcongr; exact hθU i
      _ = _ := by rw [mul_pow]

end LGT.TransferMatrix
