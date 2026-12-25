/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianForm

/-!
# The gradient along the group

The gradient of a function of the links along left multiplication by `SU(N)` is the projection of
`∇_l ψ(Y) Y_lᴴ` onto the Lie algebra (`LGT.Orbifold.groupGrad`). On unitary matrices half its square
is the electric energy density of the Kogut–Susskind Hamiltonian. It is bounded by the full gradient
together with the component along any vector orthogonal to the orbit
(`LGT.Orbifold.groupGrad_add_le`).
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

/-! ### The projection onto the Lie algebra -/

/-- The orthogonal projection of matrices onto the Lie algebra of `SU(N)`, the traceless
skew-Hermitian matrices. -/
def lieProj (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 / 2 : ℝ) • (A - Aᴴ) -
    ((((trace A).im / Fintype.card n : ℝ) : ℂ) * Complex.I) • (1 : Matrix n n ℂ)

theorem conjTranspose_lieProj (A : Matrix n n ℂ) : (lieProj A)ᴴ = -lieProj A := by
  rw [lieProj, conjTranspose_sub, conjTranspose_smul, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, conjTranspose_one, star_trivial]
  have : star ((((trace A).im / Fintype.card n : ℝ) : ℂ) * Complex.I) =
      -((((trace A).im / Fintype.card n : ℝ) : ℂ) * Complex.I) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [this, neg_smul, ← neg_sub A Aᴴ, smul_neg]
  abel

theorem trace_lieProj [Nonempty n] (A : Matrix n n ℂ) : trace (lieProj A) = 0 := by
  have hN : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := n)).ne'
  rw [lieProj, trace_sub, trace_smul, trace_sub, trace_conjTranspose, trace_smul, trace_one,
    smul_eq_mul, Complex.real_smul]
  have h1 : trace A - star (trace A) = 2 * ((trace A).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp; ring
  rw [h1]
  push_cast
  field_simp
  ring

/-- The projection is orthogonal: `⟨A, q A⟩ = ‖q A‖²`. -/
theorem inn_lieProj [Nonempty n] (A : Matrix n n ℂ) : inn A (lieProj A) = ‖lieProj A‖ ^ 2 := by
  set T := lieProj A with hT
  have hTs : Tᴴ = -T := conjTranspose_lieProj A
  have hTt : trace T = 0 := trace_lieProj A
  have h1 : inn Aᴴ T = -inn A T := by
    have e : trace (Aᴴᴴ * T) = -star (trace (Aᴴ * T)) := by
      rw [← trace_conjTranspose, conjTranspose_mul, hTs, Matrix.neg_mul, trace_neg, neg_neg,
        trace_mul_comm]
    rw [inn, inn, e]
    simp
  have h2 : inn ((((trace A).im / Fintype.card n : ℝ) : ℂ) • (Complex.I • (1 : Matrix n n ℂ))) T =
      0 := by
    rw [inn, conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_smul, hTt]
    simp
  have h3 : A - Aᴴ = (2 : ℝ) • (T + (((trace A).im / Fintype.card n : ℝ) : ℂ) •
      (Complex.I • (1 : Matrix n n ℂ))) := by
    rw [hT, lieProj, smul_smul]
    module
  have h4 : inn T (A - Aᴴ) = 2 * inn A T := by
    have : A - Aᴴ = A + (-1 : ℝ) • Aᴴ := by module
    rw [this, inn_add_right, inn_smul_right, inn_comm T A, inn_comm T Aᴴ, h1]; ring
  rw [h3, inn_smul_right, inn_add_right, inn_comm T (_ • _), h2, inn_self] at h4
  linarith

theorem continuous_lieProj : Continuous (lieProj (n := n)) := by
  have h1 : Continuous fun A : Matrix n n ℂ ↦ Aᴴ := (starL (n := n)).continuous
  have h2 : Continuous fun A : Matrix n n ℂ ↦ (((trace A).im / Fintype.card n : ℝ) : ℂ) *
      Complex.I :=
    (Complex.continuous_ofReal.comp ((Complex.continuous_im.comp
      continuous_id.matrix_trace).div_const _)).mul continuous_const
  have h3 : Continuous fun A : Matrix n n ℂ ↦ (1 / 2 : ℝ) • (A - Aᴴ) :=
    (continuous_const_smul (1 / 2 : ℝ)).comp (continuous_id.sub h1)
  exact h3.sub (h2.smul continuous_const)

/-! ### The electric energy density -/

/-- The gradient of `ψ` along the left action of the group, `q(∇_l ψ(Y) Y_lᴴ)` on every link. -/
def groupGrad (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) (l : L) : Matrix n n ℂ :=
  lieProj (grad ψ Y l * (Y l)ᴴ)

theorem continuous_groupGrad {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ) :
    Continuous (groupGrad ψ) :=
  continuous_pi fun l ↦ continuous_lieProj.comp
    (((continuous_apply l).comp (continuous_grad h)).mul
      ((starL (n := n)).continuous.comp (continuous_apply l)))

/-- The largest defect of the links. -/
def maxDefect (Y : L → Matrix n n ℂ) : ℝ := ∑ l, ‖defect (Y l)‖

theorem maxDefect_nonneg (Y : L → Matrix n n ℂ) : 0 ≤ maxDefect Y :=
  Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

theorem le_maxDefect (Y : L → Matrix n n ℂ) (l : L) : ‖defect (Y l)‖ ≤ maxDefect Y :=
  Finset.single_le_sum (f := fun l ↦ ‖defect (Y l)‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ l)

theorem continuous_maxDefect : Continuous (maxDefect (n := n) (L := L)) :=
  continuous_finsetSum _ fun l _ ↦
    ((contDiff_defect (m := 0)).continuous.comp (continuous_apply l)).norm

theorem norm_mul_sq_le (T Y : Matrix n n ℂ) :
    ‖T * Y‖ ^ 2 ≤ (1 + ‖defect Y‖) * ‖T‖ ^ 2 := by
  have h1 : ‖T * Y‖ ^ 2 = ‖T‖ ^ 2 + inn T (T * defect Y) := by
    rw [← inn_self, ← inn_self, inn, inn, inn, ← Complex.add_re, ← trace_add]
    congr 1
    rw [conjTranspose_mul, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm, defect]
    congr 1
    simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
    abel
  have h2 : inn T (T * defect Y) ≤ ‖T‖ * (‖T‖ * ‖defect Y‖) :=
    (le_abs_self _).trans ((abs_inn_le _ _).trans (by gcongr; exact norm_mul_le _ _))
  rw [h1]
  nlinarith

theorem innF_grad_groupGrad [Nonempty n] (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) :
    innF (grad ψ Y) (fun l ↦ groupGrad ψ Y l * Y l) = sqF (groupGrad ψ Y) := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h := inn_lieProj (grad ψ Y l * (Y l)ᴴ)
  change inn (grad ψ Y l) (lieProj (grad ψ Y l * (Y l)ᴴ) * Y l) =
    ‖lieProj (grad ψ Y l * (Y l)ᴴ)‖ ^ 2
  rw [← h, inn, inn, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    trace_mul_comm, ← Matrix.mul_assoc]

/-- **Bessel's inequality** for the gradient: the part along the group and the part along a vector
`W` orthogonal to the orbit. -/
theorem groupGrad_add_le [Nonempty n] (ψ : (L → Matrix n n ℂ) → ℝ) (Y W : L → Matrix n n ℂ)
    (hW : ∀ T : L → Matrix n n ℂ, (∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0) →
      innF W (fun l ↦ T l * Y l) = 0) :
    sqF W * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) + (fderiv ℝ ψ Y W) ^ 2 ≤
      sqF W * sqF (grad ψ Y) := by
  set G := grad ψ Y with hG
  set T := groupGrad ψ Y with hT
  set X : L → Matrix n n ℂ := fun l ↦ T l * Y l with hX
  have hd := maxDefect_nonneg Y
  have h1 : innF G X = sqF T := innF_grad_groupGrad ψ Y
  have h2 : sqF X ≤ (1 + maxDefect Y) * sqF T := by
    rw [sqF, sqF, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ (norm_mul_sq_le _ _).trans ?_
    gcongr
    exact le_maxDefect Y l
  have h3 : innF X W = 0 := by
    rw [innF_comm]
    exact hW T fun l ↦ ⟨conjTranspose_lieProj _, trace_lieProj _⟩
  have h4 : innF G W = fderiv ℝ ψ Y W := innF_grad ψ Y W
  have hT0 := sqF_nonneg T
  have hW0 := sqF_nonneg W
  -- expand `|G - a X - b W|² ≥ 0`
  have key : ∀ a b : ℝ, 0 ≤ sqF G - 2 * a * sqF T + a ^ 2 * sqF X -
      2 * b * fderiv ℝ ψ Y W + b ^ 2 * sqF W := by
    intro a b
    have h := sqF_nonneg (G + (-a) • X + (-b) • W)
    have e1 : innF (G + (-a) • X) W = fderiv ℝ ψ Y W := by
      rw [innF_comm, innF_add_right, innF_smul_right, innF_comm W X, h3, innF_comm, h4]; ring
    rw [sqF_add_smul, sqF_add_smul, e1, h1] at h
    linarith
  rcases hW0.eq_or_lt with h | h
  · have hWz : W = 0 := sqF_eq_zero h.symm
    rw [← h, hWz, map_zero]; simp
  · have hk := key (1 / (1 + maxDefect Y)) (fderiv ℝ ψ Y W / sqF W)
    have h5 : (1 / (1 + maxDefect Y)) ^ 2 * sqF X ≤ sqF T / (1 + maxDefect Y) := by
      calc _ ≤ (1 / (1 + maxDefect Y)) ^ 2 * ((1 + maxDefect Y) * sqF T) := by gcongr
        _ = _ := by field_simp
    have h6 : 2 * (1 / (1 + maxDefect Y)) * sqF T = 2 * (sqF T / (1 + maxDefect Y)) := by ring
    have h7 : 2 * (fderiv ℝ ψ Y W / sqF W) * fderiv ℝ ψ Y W =
        2 * ((fderiv ℝ ψ Y W) ^ 2 / sqF W) := by ring
    have h8 : (fderiv ℝ ψ Y W / sqF W) ^ 2 * sqF W = (fderiv ℝ ψ Y W) ^ 2 / sqF W := by field_simp
    rw [h6, h7, h8] at hk
    have h9 : sqF T / (1 + maxDefect Y) + (fderiv ℝ ψ Y W) ^ 2 / sqF W ≤ sqF G := by linarith
    calc _ = sqF W * (sqF T / (1 + maxDefect Y) + (fderiv ℝ ψ Y W) ^ 2 / sqF W) := by field_simp
      _ ≤ _ := by gcongr

/-- The gradient along the group is at most the gradient. -/
theorem groupGrad_div_le [Nonempty n] (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) :
    sqF (groupGrad ψ Y) / (1 + maxDefect Y) ≤ sqF (grad ψ Y) := by
  set G := grad ψ Y
  set T := groupGrad ψ Y
  set X : L → Matrix n n ℂ := fun l ↦ T l * Y l
  have hd := maxDefect_nonneg Y
  have hT0 := sqF_nonneg T
  have h1 : innF G X = sqF T := innF_grad_groupGrad ψ Y
  have h2 : sqF X ≤ (1 + maxDefect Y) * sqF T := by
    rw [sqF, sqF, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ (norm_mul_sq_le _ _).trans ?_
    gcongr
    exact le_maxDefect Y l
  have h := sqF_nonneg (G + (-(1 / (1 + maxDefect Y))) • X)
  rw [sqF_add_smul, h1] at h
  have h5 : (-(1 / (1 + maxDefect Y))) ^ 2 * sqF X ≤ sqF T / (1 + maxDefect Y) := by
    calc _ ≤ (-(1 / (1 + maxDefect Y))) ^ 2 * ((1 + maxDefect Y) * sqF T) := by gcongr
      _ = _ := by field_simp
  have h6 : 2 * -(1 / (1 + maxDefect Y)) * sqF T = -(2 * (sqF T / (1 + maxDefect Y))) := by ring
  rw [h6] at h
  linarith

end LGT.Orbifold
