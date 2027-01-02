/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkOrbit

/-!
# The energy form of the orbifold Hamiltonian on finitely many links

For finitely many complex links `Y_l` and a continuous potential `S ≥ 0`, the quadratic form of

  `-½ Δ + t² ∑_l (‖Y_l Y_lᴴ - 1‖² + κ |det Y_l - 1|²) + S`

on compactly supported real `C¹` functions, and its infimum `groundEnergy`. This is the orbifold
Hamiltonian `eq:Hamiltonian_orbifold`, `eq:H_add` of arXiv:2506.00755v4 in units of the scale of a
link, with `S` the plaquette terms.

All statements are variational; no self-adjoint operator is constructed. Real functions suffice for
the infimum.

## Main definitions

* `LGT.Orbifold.grad`: the gradient, one matrix for every link, with the squared norm
  `LGT.Orbifold.sqF` and the inner product `LGT.Orbifold.innF` of families of matrices.
* `LGT.Orbifold.massPotential`: the sum over the links of `‖Y_l Y_lᴴ - 1‖² + κ |det Y_l - 1|²`.
* `LGT.Orbifold.IsTest`: the compactly supported real `C¹` functions.
* `LGT.Orbifold.formOf`, `LGT.Orbifold.normSqF`: the form of `-½ Δ + W` and the squared `L²` norm.
* `LGT.Orbifold.groundEnergy`: the infimum of their quotient.

## Main results

* `LGT.Orbifold.groundEnergy_mul_le`, `LGT.Orbifold.le_groundEnergy`: the infimum is a lower bound
  of the Rayleigh quotients for `W ≥ 0`, and the largest one if a test function of positive norm
  exists.
* `LGT.Orbifold.mul_groundEnergy_le`: `s groundEnergy W ≤ groundEnergy (s W)` for `0 ≤ s ≤ 1` and a
  continuous potential `W ≥ 0`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### Gradients -/

/-- The gradient `(∇_l ψ(Y))_l` of a real function of the links, the family of matrices with
`Dψ(Y)[X] = ∑_l Re Tr ((∇_l ψ(Y))ᴴ X_l)`. -/
def grad (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) (l : L) : Matrix n n ℂ :=
  sharp (Laplace.restrictFactor (Matrix n n ℂ) l (fderiv ℝ ψ Y))

/-- The real inner product `∑_l Re Tr (X_lᴴ Y_l)` of families of matrices. -/
def innF (X Y : L → Matrix n n ℂ) : ℝ := ∑ l, inn (X l) (Y l)

/-- The defining property of the gradient: its inner product with `X` is the derivative in the
direction `X`. -/
theorem innF_grad (ψ : (L → Matrix n n ℂ) → ℝ) (Y X : L → Matrix n n ℂ) :
    innF (grad ψ Y) X = fderiv ℝ ψ Y X := by
  simp only [innF, grad, inn_sharp, Laplace.restrictFactor_apply]
  rw [← map_sum, Finset.univ_sum_single]

/-- The squared norm `∑_l ‖X_l‖²` of a family of matrices. -/
def sqF (X : L → Matrix n n ℂ) : ℝ := ∑ l, ‖X l‖ ^ 2

theorem innF_self (X : L → Matrix n n ℂ) : innF X X = sqF X :=
  Finset.sum_congr rfl fun _ _ ↦ inn_self _

theorem sqF_nonneg (X : L → Matrix n n ℂ) : 0 ≤ sqF X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem innF_comm (X Y : L → Matrix n n ℂ) : innF X Y = innF Y X :=
  Finset.sum_congr rfl fun _ _ ↦ inn_comm _ _

theorem innF_add_right (X Y Z : L → Matrix n n ℂ) : innF X (Y + Z) = innF X Y + innF X Z := by
  simp only [innF, Pi.add_apply, inn_add_right, Finset.sum_add_distrib]

theorem innF_smul_right (X Y : L → Matrix n n ℂ) (r : ℝ) : innF X (r • Y) = r * innF X Y := by
  simp only [innF, Pi.smul_apply, inn_smul_right, Finset.mul_sum]

theorem sqF_eq_zero {X : L → Matrix n n ℂ} (h : sqF X = 0) : X = 0 := by
  funext l
  have := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ sq_nonneg ‖X l‖).1 h l (Finset.mem_univ l)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

theorem sqF_smul (r : ℝ) (X : L → Matrix n n ℂ) : sqF (r • X) = r ^ 2 * sqF X := by
  rw [← innF_self, innF_smul_right, innF_comm, innF_smul_right, innF_self]; ring

theorem sqF_add_smul (X Y : L → Matrix n n ℂ) (r : ℝ) :
    sqF (X + r • Y) = sqF X + 2 * r * innF X Y + r ^ 2 * sqF Y := by
  rw [← innF_self, innF_add_right, innF_comm _ X, innF_comm _ (r • Y), innF_add_right,
    innF_add_right, innF_smul_right, innF_comm (r • Y) X, innF_smul_right, innF_self, innF_self,
    sqF_smul]
  ring

theorem continuous_grad {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ) :
    Continuous (grad ψ) :=
  continuous_pi fun l ↦ sharp.continuous.comp
    ((Laplace.restrictFactor (Matrix n n ℂ) l).continuous.comp (h.continuous_fderiv one_ne_zero))

theorem continuous_sqF : Continuous (sqF (n := n) (L := L)) :=
  continuous_finsetSum _ fun l _ ↦ (continuous_apply l).norm.pow 2

theorem continuous_sqF_grad {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ) :
    Continuous fun Y ↦ sqF (grad ψ Y) := continuous_sqF.comp (continuous_grad h)

theorem grad_eq_zero {ψ : (L → Matrix n n ℂ) → ℝ} {Y : L → Matrix n n ℂ}
    (h : fderiv ℝ ψ Y = 0) : grad ψ Y = 0 := by
  funext l
  simp [grad, h]

theorem hasCompactSupport_sqF_grad {ψ : (L → Matrix n n ℂ) → ℝ} (hs : HasCompactSupport ψ) :
    HasCompactSupport fun Y ↦ sqF (grad ψ Y) :=
  (hs.fderiv ℝ).mono fun Y hY h' ↦ hY (by
    change sqF (grad ψ Y) = 0
    rw [grad_eq_zero h']
    simp [sqF])

/-! ### The form -/

/-- The mass potential of all links, `∑_l (‖Y_l Y_lᴴ - 1‖² + κ |det Y_l - 1|²)`. -/
def massPotential (κ : ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  Laplace.sumPotential L (linkPotential κ) Y

/-- Compactly supported real `C¹` functions of the links. -/
structure IsTest (ψ : (L → Matrix n n ℂ) → ℝ) : Prop where
  /-- The function is continuously differentiable. -/
  contDiff : ContDiff ℝ 1 ψ
  /-- The function has compact support. -/
  hasCompactSupport : HasCompactSupport ψ

variable (μ : Measure (L → Matrix n n ℂ))

/-- The quadratic form `∫ (½ |∇ψ|² + W ψ²) dμ` of `-½ Δ + W`. -/
def formOf (W : (L → Matrix n n ℂ) → ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  ∫ Y, (1 / 2 * sqF (grad ψ Y) + W Y * ψ Y ^ 2) ∂μ

/-- The squared `L²` norm. -/
def normSqF (ψ : (L → Matrix n n ℂ) → ℝ) : ℝ := ∫ Y, ψ Y ^ 2 ∂μ

/-- The infimum of the Rayleigh quotients of `-½ Δ + W` over the compactly supported `C¹` functions
of positive norm. -/
def groundEnergy (W : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  sInf {e | ∃ ψ, IsTest ψ ∧ 0 < normSqF μ ψ ∧ e = formOf μ W ψ / normSqF μ ψ}

variable {μ} {W : (L → Matrix n n ℂ) → ℝ} {ψ : (L → Matrix n n ℂ) → ℝ}

theorem formOf_nonneg (hW : ∀ Y, 0 ≤ W Y) (ψ : (L → Matrix n n ℂ) → ℝ) : 0 ≤ formOf μ W ψ :=
  integral_nonneg fun Y ↦ add_nonneg (mul_nonneg (by norm_num) (sqF_nonneg _))
    (mul_nonneg (hW Y) (sq_nonneg _))

theorem normSqF_nonneg (ψ : (L → Matrix n n ℂ) → ℝ) : 0 ≤ normSqF μ ψ :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem groundEnergy_nonneg (hW : ∀ Y, 0 ≤ W Y) : 0 ≤ groundEnergy μ W := by
  refine Real.sInf_nonneg ?_
  rintro e ⟨φ, -, hφ, rfl⟩
  exact div_nonneg (formOf_nonneg hW _) hφ.le

/-- For `W ≥ 0` the ground energy is a lower bound of the form:
`groundEnergy W · ‖ψ‖² ≤ ⟨ψ, (-½ Δ + W) ψ⟩`. -/
theorem groundEnergy_mul_le (hW : ∀ Y, 0 ≤ W Y) (hψ : IsTest ψ) :
    groundEnergy μ W * normSqF μ ψ ≤ formOf μ W ψ := by
  rcases (normSqF_nonneg (μ := μ) ψ).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact formOf_nonneg hW _
  · rw [← le_div_iff₀ h]
    refine csInf_le ⟨0, ?_⟩ ⟨ψ, hψ, h, rfl⟩
    rintro e ⟨φ, -, hφ, rfl⟩
    exact div_nonneg (formOf_nonneg hW _) hφ.le

/-- For `W ≥ 0` a test function with `⟨ψ, (-½ Δ + W) ψ⟩ ≤ b ‖ψ‖²` and `‖ψ‖ > 0` shows
`groundEnergy W ≤ b`. -/
theorem groundEnergy_le (hW : ∀ Y, 0 ≤ W Y) (hψ : IsTest ψ) (h : 0 < normSqF μ ψ) {b : ℝ}
    (hb : formOf μ W ψ ≤ b * normSqF μ ψ) : groundEnergy μ W ≤ b :=
  le_of_mul_le_mul_right ((groundEnergy_mul_le hW hψ).trans hb) h

/-- A lower bound `b` of all Rayleigh quotients is a lower bound of the ground energy, provided that
some test function has positive norm. -/
theorem le_groundEnergy {b : ℝ} (hne : ∃ ψ, IsTest ψ ∧ 0 < normSqF μ ψ)
    (hb : ∀ ψ, IsTest ψ → b * normSqF μ ψ ≤ formOf μ W ψ) : b ≤ groundEnergy μ W := by
  obtain ⟨φ, hφ, hφ0⟩ := hne
  refine le_csInf ⟨_, φ, hφ, hφ0, rfl⟩ ?_
  rintro e ⟨ψ, hψ, h, rfl⟩
  rw [le_div_iff₀ h]
  exact hb ψ hψ

/-- For every `ε > 0` there is a test function of positive norm with a Rayleigh quotient at most
`groundEnergy W + ε`. -/
theorem exists_test_le (hne : ∃ ψ, IsTest ψ ∧ 0 < normSqF μ ψ)
    (W : (L → Matrix n n ℂ) → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, IsTest ψ ∧ 0 < normSqF μ ψ ∧ formOf μ W ψ ≤ (groundEnergy μ W + ε) * normSqF μ ψ := by
  obtain ⟨φ, hφ, hφ0⟩ := hne
  obtain ⟨e, ⟨ψ, hψ, h, rfl⟩, he⟩ := Real.lt_sInf_add_pos
    (s := {e | ∃ ψ, IsTest ψ ∧ 0 < normSqF μ ψ ∧ e = formOf μ W ψ / normSqF μ ψ})
    ⟨_, φ, hφ, hφ0, rfl⟩ hε
  exact ⟨ψ, hψ, h, (div_le_iff₀ h).1 he.le⟩

variable [IsFiniteMeasureOnCompacts μ]

theorem IsTest.integrable_mul_sq (hψ : IsTest ψ) (hW : Continuous W) :
    Integrable (fun Y ↦ W Y * ψ Y ^ 2) μ :=
  (hW.mul (hψ.contDiff.continuous.pow 2)).integrable_of_hasCompactSupport
    (hψ.hasCompactSupport.mono fun Y hY h' ↦ hY (by simp [h']))

theorem IsTest.integrable_sq (hψ : IsTest ψ) : Integrable (fun Y ↦ ψ Y ^ 2) μ := by
  simpa using hψ.integrable_mul_sq (μ := μ) (W := fun _ ↦ 1) continuous_const

theorem IsTest.integrable_grad (hψ : IsTest ψ) : Integrable (fun Y ↦ sqF (grad ψ Y)) μ :=
  (continuous_sqF_grad hψ.contDiff).integrable_of_hasCompactSupport
    (hasCompactSupport_sqF_grad hψ.hasCompactSupport)

theorem IsTest.integrable_form (hψ : IsTest ψ) (hW : Continuous W) :
    Integrable (fun Y ↦ 1 / 2 * sqF (grad ψ Y) + W Y * ψ Y ^ 2) μ :=
  (hψ.integrable_grad.const_mul _).add (hψ.integrable_mul_sq hW)

/-- Multiplying a continuous potential `W ≥ 0` by `0 ≤ s ≤ 1` lowers the ground energy at most by
the factor `s`: `s groundEnergy W ≤ groundEnergy (s W)`, if some test function has positive norm. -/
theorem mul_groundEnergy_le (hne : ∃ ψ, IsTest ψ ∧ 0 < normSqF μ ψ) (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    s * groundEnergy μ W ≤ groundEnergy μ fun Y ↦ s * W Y := by
  refine le_groundEnergy hne fun ψ hψ ↦ ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (groundEnergy_mul_le hW hψ) hs0).trans ?_
  rw [formOf, formOf, ← integral_const_mul]
  refine integral_mono ((hψ.integrable_form hWc).const_mul _)
    (hψ.integrable_form (continuous_const.mul hWc)) fun Y ↦ ?_
  have h := sqF_nonneg (grad ψ Y)
  simp only
  nlinarith

end LGT.Orbifold
