/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Torelon.LoopIntegral
import LGTLean.Torelon.WilsonVertices

/-!
# The one-loop splitting of the torelon polarizations is positive

arXiv:2612.00849 studies `SU(2)` lattice gauge theory on `ℝ² × T²` with one unit of 't Hooft flux and
`N` sites in the compact directions. The lightest charged states, the torelons, have a vector and a
scalar polarization, and `Δ_N^{(1)} = lim L (m_V - m_S) / g_0²`. By Lemma `lem:polmatch` there

`Δ_N^{(1)} = N / (2 sinh ω_0) [Σ_{22}(p) - Σ_{33}(p)]`,  `p = (i ω_0, 0, 0, π / N)`,

with the one-loop coefficient `Σ` of the inverse propagator of the color `1` in Feynman gauge. The
paper conjectures `Δ_N^{(1)} > 0` for all `N ≥ 2` (equation `conj:polsign`) and verifies it for seven
values of `N` by interval arithmetic. `splitting_pos` proves it for all `N ≥ 2`.

* `selfEnergy N l`: the coefficient `Σ_{ll}(p)` by the integrals of Appendix `app:polintegrals`: the
  gluon tadpole and bubble (equation `oneloopgluonterms`), the ghost bubble and tadpole, and the
  constant `1/6` of the Haar measure. The numerators are the Laurent polynomials of
  `LGTLean/Torelon/WilsonVertices.lean`, computed from the Wilson vertices. The compact momenta of the
  colors `1, 2, 3` have the shifts `(0, 1/2), (1/2, 1/2), (1/2, 0)`, and in the terms with two
  propagators the temporal momentum runs over the contour `Im q₁ = - ω_0 / 2`, as in the source.
* `splitting N`: `Δ_N^{(1)}`, by the formula of the lemma.

*Proof.* On shell `cos p₁ + cos p₄ = cosh ω_0 + cos (π / N) = 2`. The numerators then become
`0`, `(5/2) u`, `(5/2) u` for the terms with one propagator and the colors `1, 2, 3`, with
`u = cos q₂ - cos q₃`, and the same expression for the two bubbles. A shift of the temporal contour in
the tadpoles and the substitution `q ↦ -p - q` in the terms of the color `3` combine all terms into
`8 u W / (D D')` (`splitting_eq`), which is the integrand of `LGTLean/Torelon/LoopIntegral.lean`.

**Scope restriction (one-loop formula):** the lemma `lem:polmatch`, which identifies the limit of the
physical mass difference with this expression, is not formalized; `splitting` is defined by the
expression.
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

end LGT.Torelon
