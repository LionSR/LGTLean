/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.HamiltonianAverage

/-!
# The diamagnetic inequality for the average over the group

Let `f` be the square root of the average of `ψ²` over left multiplication of the links by `SU(N)`.
The gradient of `f` is orthogonal to the orbits. By the inequalities of Bessel and Cauchy–Schwarz
`|∇f|²` is at most the average of `|∇ψ|²` minus the gradient of `ψ` along the group
(`LGT.Orbifold.sqF_grad_radialPart_le`).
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
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {ψ : (L → Matrix n n ℂ) → ℝ}

/-- A `C¹` approximation of the square root of the average of `ψ²`. -/
def radialPart (η : ℝ) (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  √(average ν (fun Y ↦ ψ Y ^ 2) Y + η ^ 2) - η

theorem average_sq_nonneg (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) :
    0 ≤ average ν (fun Y ↦ ψ Y ^ 2) Y := integral_nonneg fun _ ↦ sq_nonneg _

theorem radialPart_sq_bounds {η : ℝ} (hη : 0 < η) (ψ : (L → Matrix n n ℂ) → ℝ)
    (Y : L → Matrix n n ℂ) :
    radialPart ν η ψ Y ^ 2 ≤ average ν (fun Y ↦ ψ Y ^ 2) Y ∧
      average ν (fun Y ↦ ψ Y ^ 2) Y - 2 * η * √(average ν (fun Y ↦ ψ Y ^ 2) Y) ≤
        radialPart ν η ψ Y ^ 2 := by
  have hA := average_sq_nonneg ν ψ Y
  rw [radialPart]
  set A := average ν (fun Y ↦ ψ Y ^ 2) Y
  set s := √(A + η ^ 2)
  set r := √A
  have h1 : s ^ 2 = A + η ^ 2 := Real.sq_sqrt (by positivity)
  have h2 : r ^ 2 = A := Real.sq_sqrt hA
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have h3 : η ≤ s := by nlinarith
  have h4 : s ≤ r + η := by nlinarith
  constructor <;> nlinarith

theorem hasCompactSupport_average {g : (L → Matrix n n ℂ) → ℝ} (hs : HasCompactSupport g) :
    HasCompactSupport (average ν g) := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  refine HasCompactSupport.intro (isCompact_closedBall (0 : L → Matrix n n ℂ) R) fun Y hY ↦ ?_
  have h0 : ∀ u : L → specialUnitaryGroup n ℂ, g (act u Y) = 0 := fun u ↦
    image_eq_zero_of_notMem_tsupport fun h' ↦ hY (by
      have h2 := hR h'
      rw [mem_closedBall_zero_iff, norm_act] at h2
      exact mem_closedBall_zero_iff.2 h2)
  simp [average, h0]

theorem hasCompactSupport_sq (h : HasCompactSupport ψ) : HasCompactSupport fun Y ↦ ψ Y ^ 2 :=
  h.mono fun Y hY h' ↦ hY (by simp [h'])

theorem isTest_radialPart {η : ℝ} (hη : 0 < η) (hψ : IsTest ψ) :
    IsTest (radialPart ν η ψ) where
  contDiff := (((contDiff_average_sq ν hψ.contDiff).add contDiff_const).sqrt fun Y ↦
    (add_pos_of_nonneg_of_pos (average_sq_nonneg ν ψ Y) (by positivity)).ne').sub contDiff_const
  hasCompactSupport :=
    (hasCompactSupport_average ν (hasCompactSupport_sq hψ.hasCompactSupport)).mono
      fun Y hY h' ↦ hY (by simp [radialPart, h', Real.sqrt_sq hη.le])

theorem fderiv_radialPart {η : ℝ} (hη : 0 < η) (hψ : IsTest ψ) (Y W : L → Matrix n n ℂ) :
    fderiv ℝ (radialPart ν η ψ) Y W =
      fderiv ℝ (average ν fun Y ↦ ψ Y ^ 2) Y W /
        (2 * √(average ν (fun Y ↦ ψ Y ^ 2) Y + η ^ 2)) := by
  have hpos : average ν (fun Y ↦ ψ Y ^ 2) Y + η ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (average_sq_nonneg ν ψ Y) (by positivity)).ne'
  have h1 := ((((contDiff_average_sq ν hψ.contDiff).differentiable one_ne_zero
    Y).hasFDerivAt.add_const (η ^ 2)).sqrt hpos).sub_const η
  have h2 : fderiv ℝ (radialPart ν η ψ) Y = _ := h1.fderiv
  rw [h2, _root_.smul_apply, smul_eq_mul]
  ring

/-- The gradient of the radial part is orthogonal to the orbit. -/
theorem innF_grad_radialPart_orbit [ν.IsHaarMeasure] {η : ℝ} (hη : 0 < η) (hψ : IsTest ψ)
    (Y T : L → Matrix n n ℂ) (hT : ∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0) :
    innF (grad (radialPart ν η ψ) Y) (fun l ↦ T l * Y l) = 0 := by
  rw [innF_grad, fderiv_radialPart ν hη hψ, fderiv_average_sq_orbit ν hψ.contDiff Y T hT,
    zero_div]

/-- Conjugation maps the Lie algebra to itself. -/
theorem innF_act_orbit (u : L → specialUnitaryGroup n ℂ) (Y W : L → Matrix n n ℂ)
    (hW : ∀ T : L → Matrix n n ℂ, (∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0) →
      innF W (fun l ↦ T l * Y l) = 0) (T : L → Matrix n n ℂ)
    (hT : ∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0) :
    innF (act u W) (fun l ↦ T l * act u Y l) = 0 := by
  rw [← hW (fun l ↦ (u l : Matrix n n ℂ)ᴴ * T l * (u l : Matrix n n ℂ)) fun l ↦ ⟨?_, ?_⟩]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [act, inn, conjTranspose_mul, Matrix.mul_assoc]
  · rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, (hT l).1]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · rw [trace_mul_comm, ← Matrix.mul_assoc, unitary_right, Matrix.one_mul, (hT l).2]

/-- The gradient without its part along the group. -/
def transverse (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  sqF (grad ψ Y) - sqF (groupGrad ψ Y) / (1 + maxDefect Y)

theorem continuous_transverse (h : ContDiff ℝ 1 ψ) : Continuous (transverse ψ) :=
  (continuous_sqF_grad h).sub ((continuous_sqF.comp (continuous_groupGrad h)).div
    (continuous_const.add continuous_maxDefect) fun Y ↦ by
      have := maxDefect_nonneg Y
      positivity)

/-- An elementary form of the inequality of Cauchy and Schwarz. -/
theorem two_mul_le_of_sq_le {p a x g N : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (hg : 0 ≤ g)
    (h : a ^ 2 ≤ x * g) : 2 * (p * a) ≤ x / N * p ^ 2 + N * g := by
  have hA : 0 ≤ x / N * p ^ 2 := by positivity
  have hB : 0 ≤ N * g := by positivity
  refine le_of_sq_le_sq ?_ (add_nonneg hA hB)
  have h1 : x / N * p ^ 2 * (N * g) = x * g * p ^ 2 := by field_simp
  have h2 : a ^ 2 * p ^ 2 ≤ x * g * p ^ 2 := by gcongr
  nlinarith [sq_nonneg (x / N * p ^ 2 - N * g)]

/-- **The diamagnetic inequality for the average over the group.** -/
theorem sqF_grad_radialPart_le [Nonempty n] [ν.IsHaarMeasure] {η : ℝ} (hη : 0 < η)
    (hψ : IsTest ψ) (Y : L → Matrix n n ℂ) :
    sqF (grad (radialPart ν η ψ) Y) ≤ average ν (transverse ψ) Y := by
  set W := grad (radialPart ν η ψ) Y with hW
  set x := sqF W with hx
  have hx0 : 0 ≤ x := sqF_nonneg _
  set A := average ν (fun Y ↦ ψ Y ^ 2) Y with hA
  have hA0 : 0 ≤ A := average_sq_nonneg ν ψ Y
  set N := √(A + η ^ 2) with hN
  have hN0 : 0 < N := Real.sqrt_pos.2 (by positivity)
  have hN2 : N ^ 2 = A + η ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : x = (∫ u : L → specialUnitaryGroup n ℂ,
      2 * (ψ (act u Y) * fderiv ℝ ψ (act u Y) (act u W)) ∂(Measure.pi fun _ ↦ ν)) / (2 * N) := by
    rw [hx, ← innF_self, hW, innF_grad, ← hW, fderiv_radialPart ν hη hψ, fderiv_average_sq ν hψ]
  have hpt : ∀ u : L → specialUnitaryGroup n ℂ,
      2 * (ψ (act u Y) * fderiv ℝ ψ (act u Y) (act u W)) ≤
        x / N * ψ (act u Y) ^ 2 + N * transverse ψ (act u Y) := by
    intro u
    have hb := groupGrad_add_le ψ (act u Y) (act u W)
      (innF_act_orbit u Y W fun T hT ↦ innF_grad_radialPart_orbit ν hη hψ Y T hT)
    rw [sqF_act] at hb
    refine two_mul_le_of_sq_le hN0 hx0 (sub_nonneg.2 (groupGrad_div_le ψ _)) ?_
    rw [transverse, mul_sub]
    linarith
  have hi1 := integrable_act ν (g := fun Y ↦ ψ Y ^ 2) (hψ.contDiff.continuous.pow 2) Y
  have hi2 := integrable_act ν (continuous_transverse hψ.contDiff) Y
  have h2 : (∫ u : L → specialUnitaryGroup n ℂ,
      2 * (ψ (act u Y) * fderiv ℝ ψ (act u Y) (act u W)) ∂(Measure.pi fun _ ↦ ν)) ≤
      x / N * A + N * average ν (transverse ψ) Y := by
    rw [hA, average, average, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _)]
    exact integral_mono ((continuous_act_deriv hψ.contDiff Y W).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) ((hi1.const_mul _).add (hi2.const_mul _)) hpt
  have h3 : x * (2 * N) ≤ x / N * A + N * average ν (transverse ψ) Y := by
    rw [eq_div_iff (by positivity)] at h1
    rw [h1]; exact h2
  have h4 : x / N * A ≤ x * N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg η] : A ≤ N ^ 2) hx0]
  have h5 : N * x ≤ N * average ν (transverse ψ) Y := by linarith
  exact le_of_mul_le_mul_left h5 hN0

end LGT.Orbifold
