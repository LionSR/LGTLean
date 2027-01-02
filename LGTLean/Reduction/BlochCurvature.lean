/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochQuadraticMinimum
import LGTLean.Net.AnalyticEigenvalue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Curvature of a glueball dispersion relation at rest

A Bloch matrix holomorphic in a strip can have crossings among its real energy levels.
If its lowest energy has a quadratic minimum in the sense of `HasQuadraticMinimum`,
then this energy has a holomorphic continuation near rest. Its restriction to every
real line through the origin is real analytic there. In each nonzero direction the
second derivative exists and is strictly positive.

For example, the hypotheses are supplied by the infinite-volume SU(3) result
`LGT.YangMills.exists_glueball_mass_at_rest_three`. Use the `differentiableOn` field of
its limiting Bloch matrix and the `HasQuadraticMinimum` conclusion for its lowest energy.
-/

open Filter Matrix Topology

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]
    {M : (Fin D → ℂ) → Matrix Q Q ℂ} {E : (Fin D → ℝ) → ℝ} {c₁ c₂ : ℝ}

/-- The root near the lowest energy at rest is holomorphic in all momentum components
together. On real momenta near the origin it is the lowest energy. -/
theorem HasQuadraticMinimum.exists_holomorphic (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16))) :
    ∃ f : (Fin D → ℂ) → ℂ,
      (∀ᶠ k in 𝓝 0, DifferentiableAt ℂ f k ∧ f k ∈ spectrum ℂ (M k)) ∧
      ∀ᶠ k in 𝓝 (0 : Fin D → ℝ), f (fun μ ↦ k μ) = E k := by
  let A := fun (k : Fin D → ℂ) i j ↦ M k i j
  have hm : (E 0 : ℂ) ∈ spectrum ℂ (M 0) := by simpa using! h.mem 0
  have hs : Polynomial.rootMultiplicity (E 0 : ℂ) (M 0).charpoly = 1 := by
    simpa using! (h.isolated 0 (by
      simp only [momentumWeight_zero, mul_zero]
      exact mul_nonneg (Nat.cast_nonneg _) h.lower_pos.le)).1
  obtain ⟨g, hg, -, hgm, hgu⟩ := exists_analytic_eigenvalue hm hs
  have hd : ∀ᶠ k in 𝓝 0, DifferentiableAt ℂ A k := by
    have ha : DifferentiableOn ℂ A (momentumStrip (1 / 16)) :=
      differentiableOn_pi.2 fun i ↦ differentiableOn_pi.2 fun j ↦ hM i j
    have h0 : (0 : Fin D → ℂ) ∈ momentumStrip (1 / 16) := by
      simpa using! ofReal_mem_momentumStrip (0 : Fin D → ℝ)
    filter_upwards [(isOpen_momentumStrip _).mem_nhds h0] with k hk
    exact ha.differentiableAt ((isOpen_momentumStrip _).mem_nhds hk)
  have hc : Tendsto A (𝓝 0) (𝓝 (A 0)) := hd.self_of_nhds.continuousAt
  refine ⟨g ∘ A, ?_, ?_⟩
  · filter_upwards [hd, hc.eventually hg.eventually_analyticAt, hc.eventually hgm]
      with k hk hk' hk''
    exact ⟨hk'.differentiableAt.comp k hk, hk''⟩
  · have h1 : Tendsto (fun k : Fin D → ℝ ↦ fun μ ↦ (k μ : ℂ)) (𝓝 0) (𝓝 (0 : Fin D → ℂ)) := by
      exact tendsto_pi_nhds.2 fun μ ↦ by
        simpa using! (Complex.continuous_ofReal.comp (continuous_apply μ)).tendsto (0 : Fin D → ℝ)
    have h2 := (Complex.continuous_ofReal.tendsto _).comp h.continuousAt_zero.tendsto
    filter_upwards [((hc.comp h1).prodMk_nhds h2).eventually hgu] with k hk
    exact hk.mp (h.mem k)

/-- Real analyticity on each line through zero momentum. -/
theorem HasQuadraticMinimum.analyticAt_line (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (v : Fin D → ℝ) : AnalyticAt ℝ (fun t : ℝ ↦ E (t • v)) 0 := by
  obtain ⟨f, hf, he⟩ := h.exists_holomorphic hM
  let L := fun (t : ℂ) μ ↦ t * (v μ : ℂ)
  have hL : Differentiable ℂ L := by unfold L; fun_prop
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by
    have hz : L 0 = 0 := by ext; simp [L]
    simpa only [hz] using hL.continuous.tendsto 0
  have ha : AnalyticAt ℂ (f ∘ L) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [ht.eventually hf] with t ht
    exact ht.1.comp t (hL t)
  have ha' : AnalyticAt ℝ (f ∘ L) 0 := ha.restrictScalars
  have h0 := ha'.comp (f := Complex.ofRealCLM) (x := (0 : ℝ)) (Complex.ofRealCLM.analyticAt 0)
  have h1 := (Complex.reCLM.analyticAt _).comp h0
  apply h1.congr
  have hv : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := v))).tendsto (0 : ℝ)
  filter_upwards [hv.eventually he] with t ht
  change (f (L (t : ℂ))).re = E (t • v)
  have heq : L (t : ℂ) = fun μ ↦ ((t • v) μ : ℂ) := by ext; simp [L]
  rw [heq, ht, Complex.ofReal_re]

private theorem tendsto_second {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hd : deriv f 0 = 0) :
    Tendsto (fun t ↦ (f t - f 0) / t ^ 2) (𝓝[≠] 0) (𝓝 (deriv (deriv f) 0 / 2)) := by
  let g := dslope f 0
  have hg : AnalyticAt ℝ g 0 := hf.dslope 0
  have hg0 : g 0 = 0 := by simp [g, hd]
  have he : ∀ t, t * g t = f t - f 0 := fun t ↦ by
    simpa [g] using sub_smul_dslope f 0 t
  have he' : f = fun t ↦ f 0 + t * g t := funext fun t ↦ by rw [he]; ring
  have h1 : deriv f =ᶠ[𝓝 0] fun t ↦ g t + t * deriv g t := by
    filter_upwards [hg.eventually_analyticAt] with t ht
    rw [he']
    simpa only [zero_add, one_mul] using! ((hasDerivAt_const t (f 0)).add
      ((hasDerivAt_id' t).mul ht.differentiableAt.hasDerivAt)).deriv
  have h2 : deriv (deriv f) 0 / 2 = deriv g 0 := by
    rw [h1.deriv_eq]
    have h3 := hg.differentiableAt.hasDerivAt.add
      ((hasDerivAt_id' (0 : ℝ)).mul hg.deriv.differentiableAt.hasDerivAt)
    change deriv (g + (fun x ↦ x) * deriv g) 0 / 2 = deriv g 0
    rw [h3.deriv]
    ring
  rw [h2]
  refine (hasDerivAt_iff_tendsto_slope.1 hg.differentiableAt.hasDerivAt).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  change t ≠ 0 at ht
  rw [slope_def_field, hg0, sub_zero, sub_zero, ← he]
  field_simp

theorem tendsto_momentumWeight_div_sq (v : Fin D → ℝ) :
    Tendsto (fun t : ℝ ↦ momentumWeight (t • v) / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((∑ μ, v μ ^ 2) / 2)) := by
  simp only [momentumWeight, Pi.smul_apply, smul_eq_mul, Finset.sum_div]
  refine tendsto_finsetSum _ fun μ _ ↦ ?_
  let f := fun t : ℝ ↦ 1 - Real.cos (t * v μ)
  have hf : AnalyticAt ℝ f 0 := by unfold f; fun_prop
  have hd : deriv f = fun t ↦ Real.sin (t * v μ) * v μ := by
    funext t
    simp [f]
  have h0 : deriv f 0 = 0 := by simp [hd]
  have h2 : deriv (deriv f) 0 = v μ ^ 2 := by
    rw [hd]
    simp [sq]
  have ht := tendsto_second hf h0
  rw [h2] at ht
  simpa [f] using ht

/-- **Bounds on every directional second derivative at rest.** The factor of two from
Taylor's formula cancels that of the quadratic term of `1 - cos`. -/
theorem HasQuadraticMinimum.curvature (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (v : Fin D → ℝ) :
    let F := fun t : ℝ ↦ E (t • v)
    deriv F 0 = 0 ∧ c₁ * ∑ μ, v μ ^ 2 ≤ deriv (deriv F) 0 ∧
      deriv (deriv F) 0 ≤ c₂ * ∑ μ, v μ ^ 2 := by
  let F := fun t : ℝ ↦ E (t • v)
  have hm : IsLocalMin F 0 := Eventually.of_forall fun t ↦ by
    change E ((0 : ℝ) • v) ≤ E (t • v)
    rw [zero_smul]
    exact h.min _
  have ht := tendsto_second (h.analyticAt_line hM v) hm.deriv_eq_zero
  have hw := tendsto_momentumWeight_div_sq v
  have hlo := le_of_tendsto_of_tendsto' (hw.const_mul c₁) ht fun t ↦ by
    rw [zero_smul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.lower _) (sq_nonneg _)
  have hup := le_of_tendsto_of_tendsto' ht (hw.const_mul c₂) fun t ↦ by
    rw [zero_smul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h.upper _) (sq_nonneg _)
  exact ⟨hm.deriv_eq_zero, by linarith only [hlo], by linarith only [hup]⟩

theorem HasQuadraticMinimum.curvature_pos (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    {v : Fin D → ℝ} (hv : v ≠ 0) : 0 < deriv (deriv (fun t : ℝ ↦ E (t • v))) 0 := by
  obtain ⟨μ, hμ⟩ := Function.ne_iff.1 hv
  exact lt_of_lt_of_le (mul_pos h.lower_pos (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨μ, Finset.mem_univ _, sq_pos_of_ne_zero hμ⟩)) (h.curvature hM v).2.1

/-- Along each ray the rescaled rise converges to half the
directional second derivative. -/
theorem HasQuadraticMinimum.tendsto_sub_div_sq (h : HasQuadraticMinimum M E c₁ c₂)
    (hM : ∀ i j, DifferentiableOn ℂ (fun k ↦ M k i j) (momentumStrip (1 / 16)))
    (v : Fin D → ℝ) :
    Tendsto (fun r : ℝ ↦ (E (r • v) - E 0) / r ^ 2) (𝓝[>] 0)
      (𝓝 (deriv (deriv (fun t : ℝ ↦ E (t • v))) 0 / 2)) := by
  have ht := tendsto_second (h.analyticAt_line hM v) (h.curvature hM v).1
  rw [zero_smul] at ht
  exact ht.mono_left (nhdsWithin_mono _ (fun _ hx ↦ ne_of_gt hx))

end LGT
