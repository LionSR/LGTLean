/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IntegerGaussian.Sobolev

/-!
# The matrix of the Dirichlet Laplacian in a three-dimensional box

On the box `Sites l m n = Fin l × Fin m × Fin n` let `energy f g` be the sum of
`(f(y) - f(x)) (g(y) - g(x))` over the nearest-neighbour bonds `{x, y}`, where `f` and `g` are
extended by zero outside the box. Each bond inside the box and each bond from the box to an
outside site is counted once. We show that `energy` is bilinear, symmetric and positive definite,
and define

`precision a l m n = a (-Δ)`,

the matrix with `f·(precision a l m n) g = a · energy f g`. For `a > 0` it is positive definite,
so that it can serve as the precision of an integer Gaussian with weight
`exp (-π a · energy x x)`. Positivity follows from the Sobolev inequality
`ManyBody.IntegerGaussian.Box.sobolev`.

## Main definitions

* `ManyBody.IntegerGaussian.Box.form`: `energy` as a bilinear form.
* `ManyBody.IntegerGaussian.Box.precision`: its matrix, multiplied by `a`.

## Main results

* `ManyBody.IntegerGaussian.Box.precision_apply`: the quadratic form of the matrix.
* `ManyBody.IntegerGaussian.Box.precision_pos`: positive definiteness for `a > 0`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.IntegerGaussian.Box

variable {l m n : ℕ}

theorem pad_add (f g : Fin n → ℝ) (i : ℕ) :
    pad (fun k ↦ f k + g k) i = pad f i + pad g i := by
  cases i
  · simp [pad]
  · simp only [pad]
    split <;> simp

theorem pad_mul (c : ℝ) (f : Fin n → ℝ) (i : ℕ) :
    pad (fun k ↦ c * f k) i = c * pad f i := by
  cases i
  · simp [pad]
  · simp only [pad]
    split <;> simp

theorem line_add (f g h : Fin n → ℝ) :
    line (fun k ↦ f k + g k) h = line f h + line g h := by
  simp only [line, pad_add, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem line_mul (c : ℝ) (f g : Fin n → ℝ) :
    line (fun k ↦ c * f k) g = c * line f g := by
  simp only [line, pad_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

theorem line_comm (f g : Fin n → ℝ) : line f g = line g f :=
  sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem energy_add (f g h : Sites l m n → ℝ) : energy (f + g) h = energy f h + energy g h := by
  simp only [energy, Pi.add_apply, line_add, sum_add_distrib]
  ring

theorem energy_mul (c : ℝ) (f g : Sites l m n → ℝ) : energy (c • f) g = c * energy f g := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, line_mul, ← mul_sum, mul_add]

theorem energy_comm (f g : Sites l m n → ℝ) : energy f g = energy g f := by
  unfold energy
  congr 1
  · congr 1 <;> exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ line_comm _ _
  · exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ line_comm _ _

/-- The Dirichlet energy of a nonzero function is positive. -/
theorem energy_pos {f : Sites l m n → ℝ} (hf : f ≠ 0) : 0 < energy f f := by
  refine lt_of_le_of_ne (energy_nonneg f) fun h ↦ hf ?_
  have he := sobolev f
  rw [← h] at he
  ext i
  have hh : f i ^ 6 ≤ ∑ j, f j ^ 6 :=
    single_le_sum (f := fun j ↦ f j ^ 6) (fun _ _ ↦ by positivity) (mem_univ i)
  have hz : f i ^ 6 = 0 := le_antisymm (by linarith) (by positivity)
  exact eq_zero_of_pow_eq_zero hz

/-- The Dirichlet energy `energy` as a bilinear form on the real functions on the box. -/
def form (l m n : ℕ) : LinearMap.BilinForm ℝ (Sites l m n → ℝ) :=
  LinearMap.mk₂ ℝ energy energy_add energy_mul
    (by intro x y z; rw [energy_comm, energy_add, energy_comm y, energy_comm z])
    (by intro r x y; rw [energy_comm, energy_mul, energy_comm y, smul_eq_mul])

/-- The matrix of `a` times the Dirichlet energy. The integer Gaussian with this precision has the
weight `exp (-π a · energy x x)`. -/
def precision (a : ℝ) (l m n : ℕ) : Matrix (Sites l m n) (Sites l m n) ℝ :=
  a • (form l m n).toMatrix'

/-- `f·(precision a l m n) g = a · energy f g`. -/
theorem precision_apply (a : ℝ) (f g : Sites l m n → ℝ) :
    f ⬝ᵥ precision a l m n *ᵥ g = a * energy f g := by
  have h := Matrix.toBilin'_apply (form l m n).toMatrix' f g
  rw [Matrix.toBilin'_toMatrix'] at h
  change energy f g = _ at h
  rw [h]
  simp only [dotProduct, mulVec, precision, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- For `a > 0` the matrix `precision a l m n` is positive definite. -/
theorem precision_pos {a : ℝ} (ha : 0 < a) (l m n : ℕ) :
    (precision a l m n).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, precision, Matrix.smul_apply,
      LinearMap.BilinForm.toMatrix'_apply, form, LinearMap.mk₂_apply]
    rw [energy_comm]
  · intro x hx
    rw [star_trivial, precision_apply]
    exact mul_pos ha (energy_pos hx)

end ManyBody.IntegerGaussian.Box
