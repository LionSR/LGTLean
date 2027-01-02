/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.VariableRates

/-!
# Variables with a symmetric kernel for the new value

For finitely many variables `e` with values in a finite set `G`, rates `z e`, a matrix `K e` on `G`
for every variable and a real function `U` of the configurations, `LGT.KernelRates.op` is the
operator

`Σ_e z e K_e + U`, `(K_e f)(h) = Σ_g K e (h e) g f(h with the value g at e)`.

* `LGT.KernelRates.op_const`: for the matrix with all entries `1 / |G|` this is
  `LGT.VariableRates.op`.
* `LGT.KernelRates.sum_mul_mean`: a symmetric matrix gives a symmetric operator.
* `LGT.KernelRates.IsTop.sum_mul_op_le`: **the eigenvalue with a positive eigenvector bounds the
  quadratic form**, for symmetric matrices with entries `≥ 0`.
-/

open Finset Function

noncomputable section

namespace LGT.KernelRates

variable {G E : Type*} [Fintype G] [Fintype E] [DecidableEq E]

/-- The mean over the values of one variable, with a matrix. -/
def mean (K : G → G → ℝ) (e : E) (f : (E → G) → ℝ) (h : E → G) : ℝ :=
  ∑ g, K (h e) g * f (update h e g)

/-- The operator `Σ_e z e K_e + U`. -/
def op (z : E → ℝ) (K : E → G → G → ℝ) (U f : (E → G) → ℝ) (h : E → G) : ℝ :=
  ∑ e, z e * mean (K e) e f h + U h * f h

/-- `φ` is a positive eigenvector with the eigenvalue `l`. -/
structure IsTop (z : E → ℝ) (K : E → G → G → ℝ) (U : (E → G) → ℝ) (l : ℝ) (φ : (E → G) → ℝ) :
    Prop where
  pos : ∀ h, 0 < φ h
  op_eq : ∀ h, op z K U φ h = l * φ h

omit [Fintype E] in
theorem mean_const (e : E) (f : (E → G) → ℝ) :
    mean (fun _ _ ↦ (Fintype.card G : ℝ)⁻¹) e f = VariableRates.mean e f := by
  funext h
  rw [mean, VariableRates.mean, mul_sum]

/-- **The uniform choice of the new values.** -/
theorem op_const (z : E → ℝ) (U f : (E → G) → ℝ) :
    op z (fun _ _ _ ↦ (Fintype.card G : ℝ)⁻¹) U f = VariableRates.op z U f := by
  funext h
  simp only [op, VariableRates.op, mean_const]

/-- **The symmetry.** -/
theorem sum_mul_mean {K : G → G → ℝ} (hK : ∀ x y, K x y = K y x) (e : E) (f f' : (E → G) → ℝ) :
    ∑ h, f h * mean K e f' h = ∑ h, f' h * mean K e f h := by
  have h1 := VariableRates.sum_update e fun h h' : E → G ↦ f h * (K (h e) (h' e) * f' h')
  simp only [update_self] at h1
  simp only [mean, mul_sum]
  rw [h1]
  exact sum_congr rfl fun h _ ↦ sum_congr rfl fun g _ ↦ by rw [hK]; ring

/-- The quadratic form. -/
theorem sum_mul_op_eq (z : E → ℝ) (K : E → G → G → ℝ) (U f f' : (E → G) → ℝ) :
    ∑ h, f h * op z K U f' h =
      ∑ e, z e * ∑ h, f h * mean (K e) e f' h + ∑ h, U h * (f h * f' h) := by
  simp only [op, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring)
    (sum_congr rfl fun _ _ ↦ by ring)

/-- **The quadratic form is at most the eigenvalue** with a positive eigenvector. -/
theorem IsTop.sum_mul_op_le {z : E → ℝ} {K : E → G → G → ℝ} {U φ : (E → G) → ℝ} {l : ℝ}
    (hφ : IsTop z K U l φ) (hz : ∀ e, 0 ≤ z e) (hK : ∀ e x y, K e x y = K e y x)
    (hK0 : ∀ e x y, 0 ≤ K e x y) (f : (E → G) → ℝ) :
    ∑ x, f x * op z K U f x ≤ l * ∑ x, f x ^ 2 := by
  set w : (E → G) → ℝ := fun x ↦ f x ^ 2 / φ x with hw
  have hamgm : ∀ x y, f x * f y ≤ (w x * φ y + φ x * w y) / 2 := fun x y ↦ by
    have h1 := hφ.pos x
    have h2 := hφ.pos y
    have h3 : (w x * φ y + φ x * w y) / 2 - f x * f y =
        (f x * φ y - f y * φ x) ^ 2 / (2 * (φ x * φ y)) := by
      rw [hw]; field_simp; ring
    have h4 : 0 ≤ (f x * φ y - f y * φ x) ^ 2 / (2 * (φ x * φ y)) := by positivity
    linarith
  have hmean : ∀ e, ∑ x, f x * mean (K e) e f x ≤ ∑ x, w x * mean (K e) e φ x := fun e ↦ by
    have h1 : ∀ x, f x * mean (K e) e f x ≤
        (w x * mean (K e) e φ x + φ x * mean (K e) e w x) / 2 := fun x ↦ by
      simp only [mean, mul_sum]
      rw [← sum_add_distrib, sum_div]
      refine sum_le_sum fun g _ ↦ ?_
      have h3 := mul_le_mul_of_nonneg_left (hamgm x (update x e g)) (hK0 e (x e) g)
      linarith
    refine (sum_le_sum fun x _ ↦ h1 x).trans (le_of_eq ?_)
    rw [← sum_div, sum_add_distrib, sum_mul_mean (hK e) e φ w]
    ring
  have h2 : ∀ x, w x * φ x = f x * f x := fun x ↦ by
    have := (hφ.pos x).ne'
    rw [hw]; field_simp
  calc _ = _ := sum_mul_op_eq z K U f f
    _ ≤ ∑ e, z e * ∑ x, w x * mean (K e) e φ x + ∑ x, U x * (w x * φ x) := by
        simp only [h2]
        exact add_le_add_left (sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left (hmean e) (hz e)) _
    _ = ∑ x, w x * op z K U φ x := (sum_mul_op_eq z K U w φ).symm
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [hφ.op_eq, mul_left_comm, h2, sq]

end LGT.KernelRates

end
