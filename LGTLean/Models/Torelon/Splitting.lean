/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Torelon.LoopIntegral
import LGTLean.Models.Torelon.WilsonVertices

/-!
# The one-loop splitting of the torelon polarizations is positive

arXiv:2612.00849 studies `SU(2)` lattice gauge theory on `ℝ² × T²` with one unit of 't Hooft flux
and `N` sites in the compact directions. The lightest charged states, the torelons, have a vector
and a scalar polarization, and `Δ_N^{(1)} = lim L (m_V - m_S) / g_0²`. By Lemma `lem:polmatch`
there

`Δ_N^{(1)} = N / (2 sinh ω_0) [Σ_{22}(p) - Σ_{33}(p)]`,  `p = (i ω_0, 0, 0, π / N)`,

with the one-loop coefficient `Σ` of the inverse propagator of the color `1` in Feynman gauge. The
paper conjectures `Δ_N^{(1)} > 0` for all `N ≥ 2` (equation `conj:polsign`) and verifies it for
seven values of `N` by interval arithmetic. `splitting_pos` proves it for all `N ≥ 2`.

* `selfEnergy N l`: the coefficient `Σ_{ll}(p)` by the integrals of Appendix `app:polintegrals`:
  the gluon tadpole and bubble (equation `oneloopgluonterms`), the ghost bubble and tadpole, and
  the constant `1/6` of the Haar measure. The numerators are the Laurent polynomials of
  `LGTLean/Models/Torelon/WilsonVertices.lean`, computed from the Wilson vertices. The compact
  momenta of the colors `1, 2, 3` have the shifts `(0, 1/2), (1/2, 1/2), (1/2, 0)`, and in the terms
  with two propagators the temporal momentum runs over the contour `Im q₁ = - ω_0 / 2`, as in the
  source.
* `splitting N`: `Δ_N^{(1)}`, by the formula of the lemma.

*Proof.* On shell `cos p₁ + cos p₄ = cosh ω_0 + cos (π / N) = 2`. With `u = cos q₂ - cos q₃` the
numerators then become `0`, `(5/2) u`, `(5/2) u` for the terms with one propagator and the colors
`1, 2, 3`, and the same expression for the two bubbles. A shift of the temporal contour in the
tadpoles and the substitution `q ↦ -p - q` in the terms of the color `3` combine all terms into
`8 u W / (D D')` (`splitting_eq`), the integrand of `LGTLean/Models/Torelon/LoopIntegral.lean`.

**Scope restriction (one-loop formula):** the lemma `lem:polmatch`, which identifies the limit of
the physical mass difference with this expression, is not formalized; `splitting` is defined by the
expression. See `docs/paper-gaps/torelon_one_loop_splitting.tex`.
-/

open Finset MeasureTheory
open scoped Interval

namespace LGT.Torelon

/-! ### Definitions -/

/-- The compact momentum `2 π (y + a) / N` with the shift `a`. -/
noncomputable def compactMom (N : ℕ) (a : ℝ) (y : ℕ) : ℝ := 2 * Real.pi * (y + a) / N

/-- The average over the loop momentum: the sum over the `N²` compact momenta `(q₃, q₄)` with the
shifts `a, b`, divided by `N²`, and the integral over `[-π, π]²` divided by `(2 π)²`. -/
noncomputable def loopAverage (N : ℕ) (a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℂ) : ℂ :=
  1 / (N : ℂ) ^ 2 * ∑ y ∈ range N, ∑ z ∈ range N, 1 / (2 * (Real.pi : ℂ)) ^ 2 *
    ∫ q₂ in (-Real.pi)..Real.pi, ∫ q₁ in (-Real.pi)..Real.pi,
      f q₁ q₂ (compactMom N a y) (compactMom N b z)

/-- The momenta `(p₁, p₄, q₁, q₂, q₃, q₄)` with the external momentum on shell, `p₁ = i ω_0` and
`p₄ = π / N`. -/
noncomputable def momenta (N : ℕ) (q₁ : ℂ) (q₂ q₃ q₄ : ℝ) : Fin 6 → ℂ :=
  ![freeEnergy N * Complex.I, Real.pi / N, q₁, q₂, q₃, q₄]

/-- The integrand of the terms with one propagator. -/
noncomputable def tadpoleIntegrand (N : ℕ) (P : LPoly) (q₁ q₂ q₃ q₄ : ℝ) : ℂ :=
  P.eval (momenta N q₁ q₂ q₃ q₄) / invProp q₁ q₂ q₃ q₄

/-- The integrand of the terms with two propagators, on the contour `Im q₁ = - ω_0 / 2`, with
`q' = -p - q`. -/
noncomputable def bubbleIntegrand (N : ℕ) (P : LPoly) (θ q₂ q₃ q₄ : ℝ) : ℂ :=
  P.eval (momenta N (θ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄) /
    (invProp (θ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄ *
      invProp (-(freeEnergy N * Complex.I) - (θ - freeEnergy N / 2 * Complex.I)) (-q₂) (-q₃)
        (-(Real.pi / N) - q₄))

/-- **The one-loop coefficient `Σ_{ll}(p)` of the inverse propagator** in Feynman gauge,
arXiv:2612.00849, Appendix `app:polintegrals`, for the color `1` and the link direction `l`
(`1` for the direction `2`, `2` for the direction `3`). -/
noncomputable def selfEnergy (N : ℕ) (l : Fin 4) : ℂ :=
  loopAverage N 0 (1 / 2) (tadpoleIntegrand N (tadpoleNum l 1)) +
    loopAverage N (1 / 2) (1 / 2) (tadpoleIntegrand N (tadpoleNum l 2)) +
    loopAverage N (1 / 2) 0 (tadpoleIntegrand N (tadpoleNum l 3)) +
    loopAverage N (1 / 2) (1 / 2) (bubbleIntegrand N (bubbleNum l 2 3)) +
    loopAverage N (1 / 2) 0 (bubbleIntegrand N (bubbleNum l 3 2)) + 1 / 6

/-- **The one-loop splitting `Δ_N^{(1)}`** of the torelon polarizations, arXiv:2612.00849,
Lemma `lem:polmatch`. -/
noncomputable def splitting (N : ℕ) : ℂ :=
  N / (2 * Real.sinh (freeEnergy N)) * (selfEnergy N 1 - selfEnergy N 2)

/-! ### Continuity and linearity -/

theorem continuous_eval {T : Type*} [TopologicalSpace T] {z : T → Fin 6 → ℂ}
    (hz : ∀ i, Continuous fun t ↦ z t i) (P : LPoly) : Continuous fun t ↦ P.eval (z t) := by
  induction P with
  | nil => simp only [LPoly.eval_nil]; exact continuous_const
  | cons m P ih =>
    simp only [LPoly.eval_cons, Freq.val]
    have := hz 0; have := hz 1; have := hz 2; have := hz 3; have := hz 4; have := hz 5
    fun_prop

theorem loopAverage_congr {N : ℕ} {a b : ℝ} {f g : ℝ → ℝ → ℝ → ℝ → ℂ}
    (h : ∀ y < N, ∀ z < N, ∀ q₁ q₂, f q₁ q₂ (compactMom N a y) (compactMom N b z) =
      g q₁ q₂ (compactMom N a y) (compactMom N b z)) :
    loopAverage N a b f = loopAverage N a b g := by
  unfold loopAverage
  congr 1
  refine sum_congr rfl fun y hy ↦ sum_congr rfl fun z hz ↦ ?_
  simp only [h y (mem_range.mp hy) z (mem_range.mp hz)]

/-- An integrand that is continuous in the noncompact momenta on the grid. -/
def GridContinuous (N : ℕ) (a b : ℝ) (f : ℝ → ℝ → ℝ → ℝ → ℂ) : Prop :=
  ∀ y < N, ∀ z < N,
    Continuous fun q : ℝ × ℝ ↦ f q.2 q.1 (compactMom N a y) (compactMom N b z)

theorem loopAverage_linear {N : ℕ} {a b : ℝ} {f g : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hf : GridContinuous N a b f) (hg : GridContinuous N a b g) (c : ℂ) :
    loopAverage N a b f + c * loopAverage N a b g =
      loopAverage N a b fun q₁ q₂ q₃ q₄ ↦ f q₁ q₂ q₃ q₄ + c * g q₁ q₂ q₃ q₄ := by
  unfold loopAverage
  rw [mul_left_comm c, ← mul_add, mul_sum, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun y hy ↦ ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z hz ↦ ?_
  have hf' := hf y (mem_range.mp hy) z (mem_range.mp hz)
  have hg' := hg y (mem_range.mp hy) z (mem_range.mp hz)
  rw [mul_left_comm c, ← mul_add]
  congr 1
  have hin (q₂ : ℝ) : ∫ q₁ in (-Real.pi)..Real.pi,
      (f q₁ q₂ (compactMom N a y) (compactMom N b z) +
        c * g q₁ q₂ (compactMom N a y) (compactMom N b z)) =
      (∫ q₁ in (-Real.pi)..Real.pi, f q₁ q₂ (compactMom N a y) (compactMom N b z)) +
        c * ∫ q₁ in (-Real.pi)..Real.pi, g q₁ q₂ (compactMom N a y) (compactMom N b z) := by
    have h1 : Continuous fun q₁ ↦ f q₁ q₂ (compactMom N a y) (compactMom N b z) :=
      hf'.comp (by fun_prop : Continuous fun q₁ : ℝ ↦ (q₂, q₁))
    have h2 : Continuous fun q₁ ↦ g q₁ q₂ (compactMom N a y) (compactMom N b z) :=
      hg'.comp (by fun_prop : Continuous fun q₁ : ℝ ↦ (q₂, q₁))
    rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _)
      ((h2.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul]
  simp only [hin]
  have h3 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun q₂ q₁ ↦ f q₁ q₂ (compactMom N a y) (compactMom N b z)) hf' (-Real.pi) Real.pi
  have h4 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    (f := fun q₂ q₁ ↦ g q₁ q₂ (compactMom N a y) (compactMom N b z)) hg' (-Real.pi) Real.pi
  rw [intervalIntegral.integral_add (h3.intervalIntegrable _ _)
    ((h4.const_mul c).intervalIntegrable _ _), intervalIntegral.integral_const_mul]

/-! ### The contour shift and the reflection -/

/-- The integral of a propagator over the temporal momentum does not depend on the imaginary part of
the contour. -/
theorem integral_inv_sub_cos {C η : ℝ} (hC : 2 * Real.cosh η < C) :
    ∫ θ in (-Real.pi)..Real.pi, 1 / ((C : ℂ) - 2 * Complex.cos (θ + η * Complex.I)) =
      ∫ t in Set.Ioi (0 : ℝ), ((Real.exp (-(t * C)) * (2 * Real.pi * bessel 0 t) : ℝ) : ℂ) := by
  set δ := C - 2 * Real.cosh η with hδ
  have hδ0 : 0 < δ := by linarith
  have hre (θ : ℝ) : δ ≤ ((C : ℂ) - 2 * Complex.cos (θ + η * Complex.I)).re := by
    have h : ((C : ℂ) - 2 * Complex.cos (θ + η * Complex.I)).re =
        C - 2 * (Real.cos θ * Real.cosh η) := by
      rw [Complex.cos_add_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, Complex.sin_ofReal_re,
        Complex.cos_ofReal_im, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    rw [h, hδ]
    have := mul_le_of_le_one_left (Real.cosh_pos η).le (Real.cos_le_one θ)
    linarith
  let E : ℝ → ℝ → ℂ := fun θ t ↦
    Complex.exp (-(t * ((C : ℂ) - 2 * Complex.cos (θ + η * Complex.I))))
  have hE : Integrable (fun x : ℝ × ℝ ↦ E x.1 x.2) (momMeasure.prod laplaceMeasure) := by
    have hg : Integrable (fun x : ℝ × ℝ ↦ (1 : ℝ) * Real.exp (-δ * x.2))
        (momMeasure.prod laplaceMeasure) :=
      (integrable_const (1 : ℝ)).mul_prod (integrableOn_exp_mul_Ioi (by linarith) 0)
    refine hg.mono' (by fun_prop : Continuous fun x : ℝ × ℝ ↦ E x.1 x.2).aestronglyMeasurable ?_
    have hae : ∀ᵐ x : ℝ × ℝ ∂(momMeasure.prod laplaceMeasure), 0 < x.2 :=
      Measure.quasiMeasurePreserving_snd.ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ h ↦ h)
    filter_upwards [hae] with x hx
    rw [one_mul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul]
    refine Real.exp_le_exp.mpr ?_
    linarith [mul_le_mul_of_nonneg_left (hre x.1) hx.le]
  have h1 (θ : ℝ) : 1 / ((C : ℂ) - 2 * Complex.cos (θ + η * Complex.I)) =
      ∫ t, E θ t ∂laplaceMeasure :=
    (integral_exp_neg_mul_eq_inv (hδ0.trans_le (hre θ))).symm
  simp only [h1]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]), integral_integral_swap hE]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := ht
  have h2 (θ : ℝ) : E θ t = ((Real.exp (-(t * C)) : ℝ) : ℂ) *
      Complex.exp (((t * Real.exp (-η) : ℝ) : ℂ) * Complex.exp (θ * Complex.I) +
        ((t * Real.exp η : ℝ) : ℂ) * Complex.exp (-(θ * Complex.I))) := by
    simp only [E]
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have e3 : Complex.exp ((θ + η * Complex.I) * Complex.I) =
        Complex.exp (-η) * Complex.exp (θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; linear_combination (η : ℂ) * Complex.I_sq
    have e4 : Complex.exp (-(θ + η * Complex.I) * Complex.I) =
        Complex.exp η * Complex.exp (-(θ * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; linear_combination (-(η : ℂ)) * Complex.I_sq
    rw [Complex.cos, e3, e4]
    push_cast
    ring
  have h3 : √(t * Real.exp (-η) * (t * Real.exp η)) = t := by
    rw [show t * Real.exp (-η) * (t * Real.exp η) = t ^ 2 * (Real.exp (-η) * Real.exp η) by ring,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, Real.sqrt_sq ht0.le]
  simp only [h2]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    integral_exp_circle (by positivity) (by positivity), h3]
  push_cast
  ring

theorem compactMom_half (N y : ℕ) : compactMom N (1 / 2) y = gridMom N y := by
  rw [compactMom, gridMom]; ring

/-- The substitution `(q₁, q₂, q₄) ↦ (-q₁, -q₂, -π / N - q₄)` maps the average with integer momenta
`q₄` to one with half-shifted momenta. -/
theorem loopAverage_reflect {N : ℕ} (hN : 0 < N) (a : ℝ) {f : ℝ → ℝ → ℝ → ℝ → ℂ}
    (hf : ∀ q₁ q₂ q₃ q₄, f q₁ q₂ q₃ (q₄ + 2 * Real.pi) = f q₁ q₂ q₃ q₄) :
    loopAverage N a 0 f = loopAverage N a (1 / 2)
      fun q₁ q₂ q₃ q₄ ↦ f (-q₁) (-q₂) q₃ (-(Real.pi / N) - q₄) := by
  unfold loopAverage
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← sum_range_reflect]
  refine sum_congr rfl fun z hz ↦ ?_
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hz' : ((N - 1 - z : ℕ) : ℝ) = N - 1 - z := by
    have := mem_range.mp hz
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
  have hq : compactMom N 0 (N - 1 - z) =
      (-(Real.pi / N) - compactMom N (1 / 2) z) + 2 * Real.pi := by
    rw [compactMom, compactMom, hz']
    field_simp
    ring
  congr 1
  rw [hq]
  simp only [hf]
  set b := -(Real.pi / N) - compactMom N (1 / 2) z
  have h1 := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun q₂ ↦ ∫ q₁ in (-Real.pi)..Real.pi, f q₁ q₂ (compactMom N a y) b)
  rw [neg_neg] at h1
  rw [← h1]
  refine intervalIntegral.integral_congr fun q₂ _ ↦ ?_
  have h2 := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
    (fun q₁ ↦ f q₁ (-q₂) (compactMom N a y) b)
  rw [neg_neg] at h2
  exact h2.symm

/-! ### The propagators on the grid -/

theorem compactMom_cos_le {N y : ℕ} (hy : y < N) :
    Real.cos (compactMom N (1 / 2) y) ≤ 1 - 2 * sinSq N := by
  rw [compactMom_half, ← cos_pi_div]; exact cos_gridMom_le hy

theorem invProp_real_ne_zero {N : ℕ} (hN : 2 ≤ N) (q₁ q₂ q₃ q₄ : ℝ)
    (h : Real.cos q₃ + Real.cos q₄ ≤ 2 - 2 * sinSq N) : invProp q₁ q₂ q₃ q₄ ≠ 0 := by
  have h1 := re_invProp q₁ 0 q₂ q₃ q₄
  rw [Real.cosh_zero, Complex.ofReal_zero, zero_mul, add_zero] at h1
  intro h0
  rw [h0, Complex.zero_re] at h1
  linarith [sinSq_pos hN, Real.cos_le_one q₁, Real.cos_le_one q₂]

theorem invProp_right_ne_zero {N : ℕ} (hN : 2 ≤ N) {y : ℕ} (hy : y < N) (θ q₂ q₄ : ℝ) :
    invProp (θ + freeEnergy N / 2 * Complex.I) q₂ (compactMom N (1 / 2) y) q₄ ≠ 0 := by
  have h := le_re_invProp_right hN hy θ q₂ q₄
  rw [compactMom_half]
  intro h0
  rw [h0, Complex.zero_re] at h
  linarith [sinSq_pos hN]

theorem invProp_left_eq (θ ω q₂ q₃ q₄ : ℝ) : invProp (θ - ω / 2 * Complex.I) q₂ q₃ q₄ =
    invProp ((-θ : ℝ) + ω / 2 * Complex.I) q₂ q₃ q₄ := by
  rw [invProp, invProp, ← Complex.cos_neg (θ - ω / 2 * Complex.I)]
  push_cast
  ring_nf

theorem invProp_left_ne_zero {N : ℕ} (hN : 2 ≤ N) {y : ℕ} (hy : y < N) (θ q₂ q₄ : ℝ) :
    invProp (θ - freeEnergy N / 2 * Complex.I) q₂ (compactMom N (1 / 2) y) q₄ ≠ 0 := by
  rw [invProp_left_eq]; exact invProp_right_ne_zero hN hy _ _ _

theorem cos_eq_of_eq_neg {a b : ℂ} (h : a = -b) : Complex.cos a = Complex.cos b := by
  rw [h, Complex.cos_neg]

theorem invProp_reversed (N : ℕ) (θ q₂ q₃ q₄ : ℝ) :
    invProp (-(freeEnergy N * Complex.I) - (θ - freeEnergy N / 2 * Complex.I)) (-q₂) (-q₃)
        (-(Real.pi / N) - q₄) =
      invProp (θ + freeEnergy N / 2 * Complex.I) q₂ q₃ (q₄ + Real.pi / N : ℝ) := by
  rw [invProp, invProp, Complex.cos_neg, Complex.cos_neg,
    cos_eq_of_eq_neg (b := θ + freeEnergy N / 2 * Complex.I) (by ring),
    cos_eq_of_eq_neg (a := -(Real.pi / N) - q₄) (b := (q₄ + Real.pi / N : ℝ)) (by push_cast; ring)]

theorem continuous_invProp {T : Type*} [TopologicalSpace T] {f₁ f₂ f₃ f₄ : T → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) :
    Continuous fun t ↦ invProp (f₁ t) (f₂ t) (f₃ t) (f₄ t) := by
  unfold invProp
  fun_prop

theorem continuous_eval_momenta (N : ℕ) (P : LPoly) (ω q₃ q₄ : ℝ) :
    Continuous fun q : ℝ × ℝ ↦ P.eval (momenta N (q.2 - ω * Complex.I) q.1 q₃ q₄) := by
  refine continuous_eval (fun i ↦ ?_) P
  fin_cases i <;> simp only [momenta] <;> dsimp <;> fun_prop

theorem gridContinuous_tadpole {N : ℕ} {a b : ℝ} (P : LPoly)
    (h : ∀ y < N, ∀ z < N, ∀ q₁ q₂ : ℝ,
      invProp q₁ q₂ (compactMom N a y) (compactMom N b z) ≠ 0) :
    GridContinuous N a b (tadpoleIntegrand N P) := by
  intro y hy z hz
  unfold tadpoleIntegrand
  have h1 := continuous_eval_momenta N P 0 (compactMom N a y) (compactMom N b z)
  simp only [Complex.ofReal_zero, zero_mul, sub_zero] at h1
  refine h1.div (continuous_invProp ?_ ?_ ?_ ?_) fun q ↦ h y hy z hz q.2 q.1 <;> fun_prop

theorem gridContinuous_bubble {N : ℕ} (hN : 2 ≤ N) (b : ℝ) (P : LPoly) :
    GridContinuous N (1 / 2) b (bubbleIntegrand N P) := by
  intro y hy z hz
  unfold bubbleIntegrand
  have h1 := continuous_eval_momenta N P (freeEnergy N / 2) (compactMom N (1 / 2) y)
    (compactMom N b z)
  push_cast at h1
  refine h1.div ((continuous_invProp ?_ ?_ ?_ ?_).mul (continuous_invProp ?_ ?_ ?_ ?_))
    fun q ↦ mul_ne_zero (invProp_left_ne_zero hN hy _ _ _) ?_
  any_goals fun_prop
  rw [invProp_reversed]
  exact invProp_right_ne_zero hN hy _ _ _

/-! ### The numerators on shell -/

theorem cos_extMom_temporal (N : ℕ) :
    Complex.cos (freeEnergy N * Complex.I) = 1 + 2 * (sinSq N : ℂ) := by
  rw [Complex.cos_mul_I, ← Complex.ofReal_cosh, cosh_freeEnergy]; push_cast; ring

theorem cos_extMom_compact (N : ℕ) :
    Complex.cos (Real.pi / N) = 1 - 2 * (sinSq N : ℂ) := by
  have h := congrArg (fun x : ℝ ↦ (x : ℂ)) (cos_pi_div N)
  push_cast at h
  exact h

/-- The on-shell relation `cos p₁ + cos p₄ = 2`. -/
theorem eval_extCos (N : ℕ) (q₁ : ℂ) (q₂ q₃ q₄ : ℝ) :
    extCos.eval (momenta N q₁ q₂ q₃ q₄) = 1 := by
  have h1 : (extMom 0).val (momenta N q₁ q₂ q₃ q₄) = freeEnergy N * Complex.I := by
    simp [extMom, Freq.val, momenta]
  have h2 : (extMom 3).val (momenta N q₁ q₂ q₃ q₄) = Real.pi / N := by
    simp [extMom, Freq.val, momenta]
  rw [extCos, LPoly.eval_smul, LPoly.eval_append, LPoly.eval_cos, LPoly.eval_cos, h1, h2,
    cos_extMom_temporal, cos_extMom_compact]
  push_cast
  ring

theorem eval_const (z : Fin 6 → ℂ) (c : ℚ) : LPoly.eval z [(0, c)] = c := by
  rw [LPoly.eval_cons, LPoly.eval_nil, Freq.val_zero]; simp

theorem eval_cosDiff (N : ℕ) (q₁ : ℂ) (q₂ q₃ q₄ : ℝ) :
    cosDiff.eval (momenta N q₁ q₂ q₃ q₄) = Complex.cos q₂ - Complex.cos q₃ := by
  have h1 : (loopMom 1).val (momenta N q₁ q₂ q₃ q₄) = q₂ := by simp [loopMom, Freq.val, momenta]
  have h2 : (loopMom 2).val (momenta N q₁ q₂ q₃ q₄) = q₃ := by simp [loopMom, Freq.val, momenta]
  rw [cosDiff, LPoly.eval_append, LPoly.eval_smul, LPoly.eval_cos, LPoly.eval_cos, h1, h2]
  push_cast
  ring

theorem eval_tadpoleClosed (N : ℕ) (q₁ : ℂ) (q₂ q₃ q₄ : ℝ) :
    tadpoleClosed.eval (momenta N q₁ q₂ q₃ q₄) =
      5 / 2 * (Complex.cos q₂ - Complex.cos q₃) := by
  rw [tadpoleClosed, LPoly.eval_mul, LPoly.eval_append, eval_const, eval_extCos, eval_cosDiff]
  push_cast
  ring

/-- The bubble numerator on shell and on the contour. -/
noncomputable def bubbleReal (N : ℕ) (θ q₂ q₃ q₄ : ℝ) : ℂ :=
  (Complex.cos q₂ - Complex.cos q₃) * (5 * (Complex.cos q₂ + Complex.cos q₃) - 4 +
    (4 * (√(1 + sinSq N) : ℝ) ^ 3 - 3 * (√(1 + sinSq N) : ℝ)) * Complex.cos θ +
    (4 * (√(1 - sinSq N) : ℝ) ^ 3 - 3 * (√(1 - sinSq N) : ℝ)) *
      Complex.cos (q₄ + Real.pi / (2 * N)))

theorem eval_bubbleClosed {N : ℕ} (hN : 2 ≤ N) (θ q₂ q₃ q₄ : ℝ) :
    bubbleClosed.eval (momenta N (θ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄) =
      bubbleReal N θ q₂ q₃ q₄ := by
  set z := momenta N (θ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄ with hz
  set x : ℂ := freeEnergy N / 2 * Complex.I with hx
  set b : ℂ := Real.pi / (2 * N) with hb
  have hv (a : Freq) : a.val z = a.p₁ * (freeEnergy N * Complex.I) + a.p₄ * (Real.pi / N) +
      a.q₁ * (θ - x) + a.q₂ * q₂ + a.q₃ * q₃ + a.q₄ * q₄ := rfl
  have h0 : (loopMom 0).val z = θ - x := by simp [hv, loopMom]
  have h1 : (loopMom 1).val z = q₂ := by simp [hv, loopMom]
  have h2 : (loopMom 2).val z = q₃ := by simp [hv, loopMom]
  have h3 : (loopMom 3).val z = q₄ := by simp [hv, loopMom]
  have h4 : (extMom 0).val z = 2 * x := by simp [hv, extMom, hx]; ring
  have h5 : (extMom 3).val z = 2 * b := by simp [hv, extMom, hb]; ring
  have hcx : Complex.cos x = (√(1 + sinSq N) : ℝ) := by
    rw [hx, Complex.cos_mul_I, ← cosh_half_freeEnergy]; push_cast; rfl
  have hcb : Complex.cos b = (√(1 - sinSq N) : ℝ) := by
    rw [hb, ← cos_half_angle hN]; push_cast; rfl
  have e1 : Complex.cos (2 * x + 2 * x + (θ - x)) + Complex.cos (θ - x + -(2 * x)) =
      2 * Complex.cos θ * (4 * Complex.cos x ^ 3 - 3 * Complex.cos x) := by
    rw [← Complex.cos_three_mul, show 2 * x + 2 * x + (θ - x) = θ + 3 * x by ring,
      show θ - x + -(2 * x) = θ - 3 * x by ring, Complex.cos_add, Complex.cos_sub]
    ring
  have e2 : Complex.cos (2 * b + 2 * b + q₄) + Complex.cos (q₄ + -(2 * b)) =
      2 * Complex.cos (q₄ + b) * (4 * Complex.cos b ^ 3 - 3 * Complex.cos b) := by
    rw [← Complex.cos_three_mul, show 2 * b + 2 * b + q₄ = (q₄ + b) + 3 * b by ring,
      show q₄ + -(2 * b) = (q₄ + b) - 3 * b by ring, Complex.cos_add _ (3 * b), Complex.cos_sub]
    ring
  rw [bubbleClosed, LPoly.eval_append, LPoly.eval_mul, LPoly.eval_mul, LPoly.eval_append,
    LPoly.eval_append, eval_const, eval_const, eval_extCos, eval_cosDiff, cosTwoDiff,
    LPoly.eval_append, LPoly.eval_smul, LPoly.eval_smul, LPoly.eval_append, LPoly.eval_append,
    LPoly.eval_append]
  simp only [LPoly.eval_cos, Freq.val_add, Freq.val_neg, h0, h1, h2, h3, h4, h5]
  rw [← two_mul (q₂ : ℂ), ← two_mul (q₃ : ℂ), Complex.cos_two_mul, Complex.cos_two_mul,
    bubbleReal, ← hcx, ← hcb, ← hb]
  push_cast
  linear_combination (Complex.cos q₂ - Complex.cos q₃) / 2 * (e1 + e2)

/-! ### Reduction of the averages -/

theorem loopAverage_tadpole_sub {N : ℕ} {a b : ℝ} {P Q R : LPoly}
    (h : ∀ y < N, ∀ z < N, ∀ q₁ q₂ : ℝ,
      invProp q₁ q₂ (compactMom N a y) (compactMom N b z) ≠ 0)
    (hR : ∀ z, (P ++ LPoly.smul (-1) Q).eval z = R.eval z) :
    loopAverage N a b (tadpoleIntegrand N P) - loopAverage N a b (tadpoleIntegrand N Q) =
      loopAverage N a b (tadpoleIntegrand N R) := by
  rw [sub_eq_add_neg, ← neg_one_mul,
    loopAverage_linear (gridContinuous_tadpole P h) (gridContinuous_tadpole Q h)]
  congr 1
  funext q₁ q₂ q₃ q₄
  simp only [tadpoleIntegrand, ← hR, LPoly.eval_append, LPoly.eval_smul]
  push_cast
  ring

theorem loopAverage_bubble_sub {N : ℕ} (hN : 2 ≤ N) (b : ℝ) {P Q R : LPoly}
    (hR : ∀ z, (P ++ LPoly.smul (-1) Q).eval z = R.eval z) :
    loopAverage N (1 / 2) b (bubbleIntegrand N P) -
      loopAverage N (1 / 2) b (bubbleIntegrand N Q) =
      loopAverage N (1 / 2) b (bubbleIntegrand N R) := by
  rw [sub_eq_add_neg, ← neg_one_mul,
    loopAverage_linear (gridContinuous_bubble hN b P) (gridContinuous_bubble hN b Q)]
  congr 1
  funext q₁ q₂ q₃ q₄
  simp only [bubbleIntegrand, ← hR, LPoly.eval_append, LPoly.eval_smul]
  push_cast
  ring

/-- The terms with one propagator on the shifted contour `Im q₁ = η`. -/
noncomputable def shiftedTadpole (η d : ℝ) (q₁ q₂ q₃ q₄ : ℝ) : ℂ :=
  5 / 2 * (Complex.cos q₂ - Complex.cos q₃) / invProp (q₁ + η * Complex.I) q₂ q₃ (q₄ + d : ℝ)

/-- The contour in the terms with one propagator can be moved. -/
theorem loopAverage_shift {N : ℕ} (hN : 2 ≤ N) {η : ℝ} (d : ℝ)
    (hη : Real.cosh η = √(1 + sinSq N)) :
    loopAverage N (1 / 2) (1 / 2) (shiftedTadpole 0 d) =
      loopAverage N (1 / 2) (1 / 2) (shiftedTadpole η d) := by
  unfold loopAverage
  refine congrArg (fun x : ℂ ↦ 1 / (N : ℂ) ^ 2 * x) (sum_congr rfl fun y hy ↦
    sum_congr rfl fun z _ ↦ congrArg (fun x : ℂ ↦ 1 / (2 * (Real.pi : ℂ)) ^ 2 * x) ?_)
  refine intervalIntegral.integral_congr fun q₂ _ ↦ ?_
  have hs := sinSq_pos hN
  set q₃ := compactMom N (1 / 2) y
  set q₄ := compactMom N (1 / 2) z
  have h3 : Real.cos q₃ ≤ 1 - 2 * sinSq N := compactMom_cos_le (mem_range.mp hy)
  set C : ℝ := 8 - 2 * (Real.cos q₂ + Real.cos q₃ + Real.cos (q₄ + d)) with hC
  have hC2 : 2 + 4 * sinSq N ≤ C := by
    linarith [Real.cos_le_one q₂, Real.cos_le_one (q₄ + d)]
  have key (ζ : ℝ) (hζ : 2 * Real.cosh ζ < C) :
      ∫ q₁ in (-Real.pi)..Real.pi, shiftedTadpole ζ d q₁ q₂ q₃ q₄ =
        5 / 2 * (Complex.cos q₂ - Complex.cos q₃) *
          ∫ t in Set.Ioi (0 : ℝ),
            ((Real.exp (-(t * C)) * (2 * Real.pi * bessel 0 t) : ℝ) : ℂ) := by
    rw [← integral_inv_sub_cos hζ, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun q₁ _ ↦ ?_
    simp only [shiftedTadpole]
    rw [mul_one_div]
    congr 1
    rw [invProp, hC]
    push_cast
    ring
  rw [key 0 (by rw [Real.cosh_zero]; linarith),
    key η (by rw [hη]; linarith [sqrt_one_add_le hN])]

/-- The two propagators of the reduced integrand add up to the denominators of the Laplace
exponent. -/
theorem invProp_add {N : ℕ} (hN : 2 ≤ N) (θ q₂ q₃ q₄ : ℝ) :
    invProp (θ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄ +
      invProp (θ + freeEnergy N / 2 * Complex.I) q₂ q₃ (q₄ + Real.pi / N : ℝ) =
      16 - 4 * (Complex.cos q₂ + Complex.cos q₃) - 4 * (√(1 + sinSq N) : ℝ) * Complex.cos θ -
        4 * (√(1 - sinSq N) : ℝ) * Complex.cos (q₄ + Real.pi / (2 * N)) := by
  have hcx : Complex.cos (freeEnergy N / 2 * Complex.I) = (√(1 + sinSq N) : ℝ) := by
    rw [Complex.cos_mul_I, ← cosh_half_freeEnergy]; push_cast; rfl
  have hcb : Complex.cos (Real.pi / (2 * N)) = (√(1 - sinSq N) : ℝ) := by
    rw [← cos_half_angle hN]; push_cast; rfl
  rw [← hcx, ← hcb, invProp, invProp, Complex.cos_sub, Complex.cos_add θ]
  have e : Complex.cos q₄ + Complex.cos (q₄ + Real.pi / N : ℝ) =
      2 * Complex.cos (q₄ + Real.pi / (2 * N)) * Complex.cos (Real.pi / (2 * N)) := by
    push_cast
    set b : ℂ := Real.pi / (2 * N) with hb
    have h2 : (Real.pi / N : ℂ) = 2 * b := by rw [hb]; ring
    rw [h2, show (q₄ : ℂ) + 2 * b = (q₄ + b) + b by ring, Complex.cos_add _ b]
    nth_rewrite 1 [show (q₄ : ℂ) = (q₄ + b) - b by ring]
    rw [Complex.cos_sub]
    ring
  linear_combination (-2) * e

/-- The reduced integrand. -/
noncomputable def reducedIntegrand (N : ℕ) (θ q₂ q₃ q₄ : ℝ) : ℂ :=
  (((Real.cos q₂ - Real.cos q₃) * loopWeight N θ q₄ : ℝ) : ℂ) /
    (invProp (θ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄ *
      invProp (θ + freeEnergy N / 2 * Complex.I) q₂ q₃ (q₄ + Real.pi / N : ℝ))

theorem loopAverage_reducedIntegrand (N : ℕ) :
    loopAverage N (1 / 2) (1 / 2) (reducedIntegrand N) =
      1 / (N : ℂ) ^ 2 * (1 / (2 * (Real.pi : ℂ)) ^ 2 * loopIntegral N) := by
  simp only [loopAverage, loopIntegral, mul_sum, reducedIntegrand, compactMom_half]
  push_cast
  rfl

/-- The terms with two propagators in reduced form. -/
noncomputable def reducedBubble (N : ℕ) (θ q₂ q₃ q₄ : ℝ) : ℂ :=
  bubbleReal N θ q₂ q₃ q₄ /
    (invProp (θ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄ *
      invProp (θ + freeEnergy N / 2 * Complex.I) q₂ q₃ (q₄ + Real.pi / N : ℝ))

theorem bubbleIntegrand_closed {N : ℕ} (hN : 2 ≤ N) :
    bubbleIntegrand N bubbleClosed = reducedBubble N := by
  funext θ q₂ q₃ q₄
  rw [bubbleIntegrand, eval_bubbleClosed hN, invProp_reversed, reducedBubble]

theorem tadpoleIntegrand_closed (N : ℕ) :
    tadpoleIntegrand N tadpoleClosed = shiftedTadpole 0 0 := by
  funext θ q₂ q₃ q₄
  rw [tadpoleIntegrand, eval_tadpoleClosed, shiftedTadpole]
  simp

/-- The four contributions combine into the reduced integrand. -/
theorem combine {N : ℕ} (hN : 2 ≤ N) {y : ℕ} (hy : y < N) (θ q₂ q₄ : ℝ) :
    shiftedTadpole (-(freeEnergy N / 2)) 0 θ q₂ (compactMom N (1 / 2) y) q₄ +
        1 * shiftedTadpole (freeEnergy N / 2) (Real.pi / N) θ q₂ (compactMom N (1 / 2) y) q₄ +
        2 * reducedBubble N θ q₂ (compactMom N (1 / 2) y) q₄ =
      8 * reducedIntegrand N θ q₂ (compactMom N (1 / 2) y) q₄ := by
  have hD := invProp_left_ne_zero hN hy θ q₂ q₄
  have hD' := invProp_right_ne_zero hN hy θ q₂ (q₄ + Real.pi / N)
  have hs := sinSq_pos hN
  have hs1 := sinSq_lt_one hN
  have hA : ((√(1 + sinSq N) : ℝ) : ℂ) ^ 2 = 1 + sinSq N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; rfl
  have hB : ((√(1 - sinSq N) : ℝ) : ℂ) ^ 2 = 1 - sinSq N := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; rfl
  have hadd := invProp_add hN θ q₂ (compactMom N (1 / 2) y) q₄
  have e1 : (θ : ℂ) + ((-(freeEnergy N / 2) : ℝ) : ℂ) * Complex.I =
      θ - freeEnergy N / 2 * Complex.I := by push_cast; ring
  have e2 : (θ : ℂ) + ((freeEnergy N / 2 : ℝ) : ℂ) * Complex.I =
      θ + freeEnergy N / 2 * Complex.I := by push_cast; ring
  simp only [shiftedTadpole, reducedBubble, reducedIntegrand, e1, e2, add_zero]
  generalize invProp (θ - freeEnergy N / 2 * Complex.I) q₂ (compactMom N (1 / 2) y) q₄ = D at *
  generalize invProp (θ + freeEnergy N / 2 * Complex.I) q₂ (compactMom N (1 / 2) y)
    (q₄ + Real.pi / N : ℝ) = D' at *
  simp only [bubbleReal, loopWeight]
  push_cast
  generalize Complex.cos (q₄ + Real.pi / (2 * N)) = cφ at *
  generalize Complex.cos q₂ = c₂ at *
  generalize Complex.cos (compactMom N (1 / 2) y) = c₃ at *
  generalize Complex.cos θ = cθ at *
  generalize ((√(1 + sinSq N) : ℝ) : ℂ) = A at *
  generalize ((√(1 - sinSq N) : ℝ) : ℂ) = B at *
  field_simp
  linear_combination 5 * (c₂ - c₃) * hadd + 16 * (c₂ - c₃) * A * cθ * hA +
    16 * (c₂ - c₃) * B * cφ * hB

/-- A shifted term with one propagator is continuous if the propagator does not vanish. -/
theorem gridContinuous_shiftedTadpole {N : ℕ} {η d : ℝ}
    (h : ∀ y < N, ∀ (θ q₂ : ℝ) (z : ℕ), invProp (θ + η * Complex.I) q₂ (compactMom N (1 / 2) y)
      (compactMom N (1 / 2) z + d : ℝ) ≠ 0) :
    GridContinuous N (1 / 2) (1 / 2) (shiftedTadpole η d) := by
  intro y hy z _
  have h1 : Continuous fun q : ℝ × ℝ ↦
      5 / 2 * (Complex.cos q.1 - Complex.cos (compactMom N (1 / 2) y)) := by fun_prop
  have h2 : Continuous fun q : ℝ × ℝ ↦ (q.2 : ℂ) + η * Complex.I := by fun_prop
  have h3 : Continuous fun q : ℝ × ℝ ↦ (q.1 : ℂ) := by fun_prop
  exact h1.div (continuous_invProp h2 h3 continuous_const continuous_const) fun q ↦
    h y hy q.2 q.1 z

theorem gridContinuous_shiftedTadpole_left {N : ℕ} (hN : 2 ≤ N) :
    GridContinuous N (1 / 2) (1 / 2) (shiftedTadpole (-(freeEnergy N / 2)) 0) := by
  refine gridContinuous_shiftedTadpole fun y hy θ q₂ z ↦ ?_
  have := invProp_left_ne_zero hN hy θ q₂ (compactMom N (1 / 2) z + 0)
  convert this using 2
  push_cast; ring

theorem gridContinuous_shiftedTadpole_right {N : ℕ} (hN : 2 ≤ N) :
    GridContinuous N (1 / 2) (1 / 2) (shiftedTadpole (freeEnergy N / 2) (Real.pi / N)) := by
  refine gridContinuous_shiftedTadpole fun y hy θ q₂ z ↦ ?_
  have := invProp_right_ne_zero hN hy θ q₂ (compactMom N (1 / 2) z + Real.pi / N)
  convert this using 2
  push_cast; ring

/-- The reflection of the tadpole of the color `3`. -/
theorem loopAverage_tadpole_three {N : ℕ} (hN : 2 ≤ N) :
    loopAverage N (1 / 2) 0 (shiftedTadpole 0 0) =
      loopAverage N (1 / 2) (1 / 2) (shiftedTadpole 0 (Real.pi / N)) := by
  rw [loopAverage_reflect (by omega)]
  · refine congrArg (loopAverage N _ _) ?_
    funext q₁ q₂ q₃ q₄
    simp only [shiftedTadpole, invProp]
    rw [cos_eq_of_eq_neg (a := (-(Real.pi / N) - q₄ + 0 : ℝ)) (b := (q₄ + Real.pi / N : ℝ))
      (by push_cast; ring)]
    push_cast
    simp only [Complex.cos_neg, zero_mul, add_zero]
  · intro q₁ q₂ q₃ q₄
    simp only [shiftedTadpole, invProp, add_zero]
    push_cast
    rw [Complex.cos_add_two_pi]

/-- The reflection of the bubble with the loop colors `(3, 2)`. -/
theorem loopAverage_bubble_three {N : ℕ} (hN : 2 ≤ N) :
    loopAverage N (1 / 2) 0 (reducedBubble N) =
      loopAverage N (1 / 2) (1 / 2) (reducedBubble N) := by
  rw [loopAverage_reflect (by omega)]
  · refine congrArg (loopAverage N _ _) ?_
    funext q₁ q₂ q₃ q₄
    have e1 : bubbleReal N (-q₁) (-q₂) q₃ (-(Real.pi / N) - q₄) = bubbleReal N q₁ q₂ q₃ q₄ := by
      simp only [bubbleReal]
      have : (((-(Real.pi / N) - q₄ : ℝ) : ℂ) + Real.pi / (2 * N)) =
          -(q₄ + Real.pi / (2 * N)) := by push_cast; ring
      rw [this]
      push_cast
      simp only [Complex.cos_neg]
    have e2 : invProp ((-q₁ : ℝ) - freeEnergy N / 2 * Complex.I) (-q₂ : ℝ) q₃
        (-(Real.pi / N) - q₄ : ℝ) =
        invProp (q₁ + freeEnergy N / 2 * Complex.I) q₂ q₃ (q₄ + Real.pi / N : ℝ) := by
      rw [invProp, invProp,
        cos_eq_of_eq_neg (b := q₁ + freeEnergy N / 2 * Complex.I) (by push_cast; ring),
        cos_eq_of_eq_neg (a := (-q₂ : ℝ)) (b := q₂) (by push_cast; ring),
        cos_eq_of_eq_neg (a := (-(Real.pi / N) - q₄ : ℝ)) (b := (q₄ + Real.pi / N : ℝ))
          (by push_cast; ring)]
    have e3 : invProp ((-q₁ : ℝ) + freeEnergy N / 2 * Complex.I) (-q₂ : ℝ) q₃
        (-(Real.pi / N) - q₄ + Real.pi / N : ℝ) =
        invProp (q₁ - freeEnergy N / 2 * Complex.I) q₂ q₃ q₄ := by
      rw [invProp, invProp,
        cos_eq_of_eq_neg (b := q₁ - freeEnergy N / 2 * Complex.I) (by push_cast; ring),
        cos_eq_of_eq_neg (a := (-q₂ : ℝ)) (b := q₂) (by push_cast; ring),
        cos_eq_of_eq_neg (a := (-(Real.pi / N) - q₄ + Real.pi / N : ℝ)) (b := q₄)
          (by push_cast; ring)]
    simp only [reducedBubble]
    rw [e1, e2, e3, mul_comm (invProp (q₁ + freeEnergy N / 2 * Complex.I) _ _ _)]
  · intro q₁ q₂ q₃ q₄
    simp only [reducedBubble, bubbleReal, invProp]
    have e1 : ((q₄ + 2 * Real.pi : ℝ) : ℂ) + Real.pi / (2 * N) =
        q₄ + Real.pi / (2 * N) + 2 * Real.pi := by push_cast; ring
    have e2 : ((q₄ + 2 * Real.pi + Real.pi / N : ℝ) : ℂ) =
        (q₄ + Real.pi / N : ℝ) + 2 * Real.pi := by push_cast; ring
    have e3 : ((q₄ + 2 * Real.pi : ℝ) : ℂ) = q₄ + 2 * Real.pi := by push_cast; ring
    rw [e1, e2, e3, Complex.cos_add_two_pi, Complex.cos_add_two_pi, Complex.cos_add_two_pi]

/-! ### The theorem -/

/-- The terms with one propagator and the color `1` cancel on shell. -/
theorem loopAverage_tadpole_one {N : ℕ} (hN : 2 ≤ N) :
    loopAverage N 0 (1 / 2) (tadpoleIntegrand N (tadpoleNum 1 1)) -
      loopAverage N 0 (1 / 2) (tadpoleIntegrand N (tadpoleNum 2 1)) = 0 := by
  rw [loopAverage_tadpole_sub (fun y hy z hz q₁ q₂ ↦ invProp_real_ne_zero hN _ _ _ _
    (by linarith [compactMom_cos_le hz, Real.cos_le_one (compactMom N 0 y)]))
    eval_tadpoleNum_sub_one]
  have h : tadpoleIntegrand N (LPoly.mul cosDiff ([(0, 1)] ++ LPoly.smul (-1) extCos)) =
      fun _ _ _ _ ↦ 0 := by
    funext q₁ q₂ q₃ q₄
    rw [tadpoleIntegrand, LPoly.eval_mul, LPoly.eval_append, LPoly.eval_smul, eval_const,
      eval_extCos]
    simp
  rw [h]
  simp [loopAverage]

/-- The difference of the self-energies as one integral. -/
theorem selfEnergy_sub {N : ℕ} (hN : 2 ≤ N) : selfEnergy N 1 - selfEnergy N 2 =
    8 * (1 / (N : ℂ) ^ 2 * (1 / (2 * (Real.pi : ℂ)) ^ 2 * loopIntegral N)) := by
  have hc (b : ℝ) : ∀ y < N, ∀ z < N, ∀ q₁ q₂ : ℝ,
      invProp q₁ q₂ (compactMom N (1 / 2) y) (compactMom N b z) ≠ 0 := fun y hy z _ q₁ q₂ ↦
    invProp_real_ne_zero hN _ _ _ _
      (by linarith [compactMom_cos_le hy, Real.cos_le_one (compactMom N b z)])
  have h1 := loopAverage_tadpole_one hN
  have h2 := loopAverage_tadpole_sub (hc (1 / 2)) eval_tadpoleNum_sub_two
  have h3 := loopAverage_tadpole_sub (hc 0) eval_tadpoleNum_sub_three
  have h4 := loopAverage_bubble_sub hN (1 / 2) eval_bubbleNum_sub_two
  have h5 := loopAverage_bubble_sub hN 0 eval_bubbleNum_sub_three
  rw [tadpoleIntegrand_closed, loopAverage_shift hN (η := -(freeEnergy N / 2)) 0
    (by rw [Real.cosh_neg, cosh_half_freeEnergy])] at h2
  rw [tadpoleIntegrand_closed, loopAverage_tadpole_three hN,
    loopAverage_shift hN _ (cosh_half_freeEnergy N)] at h3
  rw [bubbleIntegrand_closed hN] at h4
  rw [bubbleIntegrand_closed hN, loopAverage_bubble_three hN] at h5
  have hL := gridContinuous_shiftedTadpole_left hN
  have hR := gridContinuous_shiftedTadpole_right hN
  have hB : GridContinuous N (1 / 2) (1 / 2) (reducedBubble N) := by
    rw [← bubbleIntegrand_closed hN]; exact gridContinuous_bubble hN _ _
  have hLR : GridContinuous N (1 / 2) (1 / 2) fun q₁ q₂ q₃ q₄ ↦
      shiftedTadpole (-(freeEnergy N / 2)) 0 q₁ q₂ q₃ q₄ +
        1 * shiftedTadpole (freeEnergy N / 2) (Real.pi / N) q₁ q₂ q₃ q₄ := fun y hy z hz ↦
    (hL y hy z hz).add ((hR y hy z hz).const_mul 1)
  have h6 := loopAverage_linear hL hR 1
  have h7 := (loopAverage_linear hLR hB 2).trans
    (loopAverage_congr (g := fun q₁ q₂ q₃ q₄ ↦ 8 * reducedIntegrand N q₁ q₂ q₃ q₄)
      fun y hy z _ q₁ q₂ ↦ combine hN hy q₁ q₂ (compactMom N (1 / 2) z))
  have h8 : loopAverage N (1 / 2) (1 / 2) (fun q₁ q₂ q₃ q₄ ↦ 8 * reducedIntegrand N q₁ q₂ q₃ q₄) =
      8 * loopAverage N (1 / 2) (1 / 2) (reducedIntegrand N) := by
    simp only [loopAverage, intervalIntegral.integral_const_mul, mul_sum]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  rw [← loopAverage_reducedIntegrand, ← h8, ← h7, ← h6, selfEnergy, selfEnergy]
  linear_combination h1 + h2 + h3 + h4 + h5

/-- **The splitting as a single integral.** -/
theorem splitting_eq {N : ℕ} (hN : 2 ≤ N) : splitting N =
    N / (2 * Real.sinh (freeEnergy N)) *
      (8 * (1 / (N : ℂ) ^ 2 * (1 / (2 * (Real.pi : ℂ)) ^ 2 * loopIntegral N))) := by
  rw [splitting, selfEnergy_sub hN]

/-- **Positivity of the one-loop splitting** (arXiv:2612.00849, equation `conj:polsign`): the number
`Δ_N^{(1)}` is real and positive for every `N ≥ 2`. -/
theorem splitting_pos {N : ℕ} (hN : 2 ≤ N) : ∃ r : ℝ, 0 < r ∧ splitting N = r := by
  obtain ⟨r, hr, h⟩ := exists_loopIntegral_eq hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hω : 0 < Real.sinh (freeEnergy N) := by
    rw [Real.sinh_pos_iff, freeEnergy]
    exact mul_pos two_pos (Real.arsinh_pos_iff.mpr (sin_half_pos hN))
  refine ⟨N / (2 * Real.sinh (freeEnergy N)) *
    (8 * (1 / (N : ℝ) ^ 2 * (1 / (2 * Real.pi) ^ 2 * r))), ?_, ?_⟩
  · have := Real.pi_pos
    positivity
  · rw [splitting_eq hN, h]
    push_cast
    rfl

end LGT.Torelon
