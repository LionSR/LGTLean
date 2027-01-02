/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Bounds for holomorphic functions from their values on a real diameter

Two consequences of Schwarz's lemma for holomorphic functions on the disc `|z| < R`.

* If `f` is real on the real axis and `|f(w) - f(0)| ≤ B` in the disc, then for real `|s| < R`
  `|Im f(i s) - s f'(0)| ≤ 4 B (|s| / R)³`. The term of second order does not occur because the
  second Taylor coefficient is real.
* If functions `F_i` with `|F_i| ≤ B` in the disc tend to zero at every point of the real diameter,
  they tend to zero at every point with `|z| < R / 2`.

Both proofs apply Schwarz's lemma repeatedly to the divided difference `(f(z) - f(0)) / z`, whose
values at `0` are the derivatives. Each step in the second proof gains a factor `2 |z| / R`.

## Main results

* `ManyBody.abs_im_sub_le_cube`: the bound of the imaginary part.
* `ManyBody.tendsto_zero_on_halfDisc`: the convergence in the half-disc.
-/

open Filter Metric Set Topology

noncomputable section

namespace ManyBody

variable {R B : ℝ} {f : ℂ → ℂ}

private theorem mapsTo_diameter (hR : 0 < R) (hb : ∀ w ∈ ball (0 : ℂ) R, ‖f w‖ ≤ B) :
    MapsTo f (ball 0 R) (closedBall (f 0) (2 * B)) := by
  intro w hw
  rw [mem_closedBall, dist_eq_norm_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hb w hw) (hb 0 (mem_ball_self hR)))

private theorem im_deriv_zero (hd : DifferentiableAt ℂ f 0)
    (hr : ∀ x : ℝ, (f x).im = 0) : (deriv f 0).im = 0 := by
  have h : HasDerivAt f (deriv f 0) ((0 : ℝ) : ℂ) := by simpa using hd.hasDerivAt
  have he (x : ℝ) : ((f x).re : ℂ) = f x := Complex.ext rfl (hr x).symm
  have h₁ := h.real_of_complex.ofReal_comp
  simp_rw [he] at h₁
  exact congrArg Complex.im (h.comp_ofReal.unique h₁)

/-- Let `f` be holomorphic for `|z| < R`, real at all real points, and `|f(w) - f(0)| ≤ B` for
`|w| < R`. Then `|Im f(i s) - s Re f'(0)| ≤ 4 B (|s| / R)³` for real `|s| < R`. -/
theorem abs_im_sub_le_cube (hR : 0 < R) (hd : DifferentiableOn ℂ f (ball 0 R))
    (hb : ∀ w ∈ ball (0 : ℂ) R, ‖f w - f 0‖ ≤ B) (hr : ∀ x : ℝ, (f x).im = 0)
    {s : ℝ} (hs : |s| < R) :
    |(f (s * Complex.I)).im - s * (deriv f 0).re| ≤ 4 * B * (|s| / R) ^ 3 := by
  let g := dslope f 0
  let q := dslope g 0
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).2 hd
  have hq : DifferentiableOn ℂ q (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).2 hg
  have hg₁ (w) (hw : w ∈ ball (0 : ℂ) R) : ‖g w‖ ≤ B / R :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hd
      (fun z hz ↦ by rw [mem_closedBall, dist_eq_norm_sub]; exact hb z hz) hw
  have hq₁ (w) (hw : w ∈ ball (0 : ℂ) R) : ‖q w‖ ≤ 2 * (B / R) / R :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hg (mapsTo_diameter hR hg₁) hw
  have hr₀ : (f 0).im = 0 := by simpa using hr 0
  have hg₀ : (g 0).im = 0 := by
    rw [show g 0 = deriv f 0 from dslope_same _ _]
    exact im_deriv_zero (hd.differentiableAt (ball_mem_nhds _ hR)) hr
  have hq₀ : (q 0).im = 0 := by
    rw [show q 0 = deriv g 0 from dslope_same _ _]
    apply im_deriv_zero (hg.differentiableAt (ball_mem_nhds _ hR))
    intro x
    by_cases hx : (x : ℂ) = 0
    · rwa [hx]
    simp [g, dslope_of_ne _ hx, slope_def_module, ← Complex.ofReal_inv, hr, hr₀]
  let z := (s : ℂ) * Complex.I
  have hz : ‖z‖ = |s| := by simp [z]
  have hz' : z ∈ ball (0 : ℂ) R := by rwa [mem_ball, dist_zero_right, hz]
  have ht := Complex.dist_le_div_mul_dist_of_mapsTo_ball hq (mapsTo_diameter hR hq₁) hz'
  rw [dist_eq_norm_sub, dist_zero_right, hz] at ht
  have hg₂ : z * g z = f z - f 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope f 0 z
  have hq₂ : z * q z = g z - g 0 := by
    simpa only [sub_zero, smul_eq_mul] using sub_smul_dslope g 0 z
  have he : z ^ 2 * (q z - q 0) = f z - f 0 - z * g 0 - z ^ 2 * q 0 := by
    linear_combination hg₂ + z * hq₂
  have hi := Complex.abs_im_le_norm (z ^ 2 * (q z - q 0))
  rw [norm_mul, norm_pow, hz, he] at hi
  have h₁ : (z * g 0).im = s * (deriv f 0).re := by simp [z, g]
  have h₂ : (z ^ 2 * q 0).im = 0 := by simp [z, sq, hq₀]
  rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, hr₀, h₁, h₂, sub_zero, sub_zero] at hi
  exact hi.trans ((mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq (by ring))

section Convergence

variable {I : Type*} {l : Filter I} {F : I → ℂ → ℂ}

private theorem tendsto_dslope_of_real (hR : 0 < R)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hb : ∀ i w, w ∈ ball (0 : ℂ) R → ‖F i w‖ ≤ B)
    (ht : ∀ x : ℝ, |x| < R → Tendsto (fun i ↦ F i x) l (𝓝 0))
    (x : ℝ) (hx : |x| < R) : Tendsto (fun i ↦ dslope (F i) 0 x) l (𝓝 0) := by
  have ht₀ : Tendsto (fun i ↦ F i 0) l (𝓝 0) := by simpa using ht 0 (by simpa)
  have hn (y : ℝ) (hy : |y| < R) (hy₀ : y ≠ 0) :
      Tendsto (fun i ↦ dslope (F i) 0 y) l (𝓝 0) := by
    have h : (y : ℂ) ≠ 0 := by exact_mod_cast hy₀
    simpa [dslope_of_ne _ h, slope_def_module] using
      (((ht y hy).sub ht₀).const_smul (y : ℂ)⁻¹)
  by_cases hx₀ : x = 0
  · subst x
    rw [Complex.ofReal_zero]
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    let C := 2 * (2 * B / R) / R
    have hC : Tendsto (fun y : ℝ ↦ C * y) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0))).const_mul C
    obtain ⟨y, hy₁, hy₂, hy₀⟩ := ((hC.eventually_lt_const (half_pos hε)).and
      ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hR)).and
        self_mem_nhdsWithin)).exists
    have hy : |y| < R := by rw [abs_of_pos hy₀]; exact hy₂
    filter_upwards [(Metric.tendsto_nhds.1 (hn y hy (ne_of_gt hy₀)) _ (half_pos hε))]
      with i hi
    have h₁ := (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).2 (hd i)
    have h₂ := Complex.dist_le_div_mul_dist_of_mapsTo_ball h₁
      (mapsTo_diameter hR (fun w hw ↦
        Complex.norm_dslope_le_div_of_mapsTo_ball (hd i) (mapsTo_diameter hR (hb i)) hw))
      (show (y : ℂ) ∈ ball (0 : ℂ) R by simpa using hy)
    rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy₀, dist_comm] at h₂
    exact (dist_triangle _ _ _).trans_lt (by
      simpa only [add_halves] using add_lt_add (h₂.trans_lt hy₁) hi)
  · exact hn x hx hx₀

private theorem eventually_norm_le_pow (hR : 0 < R)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hb : ∀ i w, w ∈ ball (0 : ℂ) R → ‖F i w‖ ≤ B)
    (ht : ∀ x : ℝ, |x| < R → Tendsto (fun i ↦ F i x) l (𝓝 0))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) R) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ‖F i z‖ ≤ B * (2 * ‖z‖ / R) ^ n + ε := by
  induction n generalizing F B ε with
  | zero =>
    simpa using Eventually.of_forall (f := l) fun i ↦
      (hb i z hz).trans (le_add_of_nonneg_right hε.le)
  | succ n ih =>
    have h₁ := ih (F := fun i ↦ dslope (F i) 0) (B := 2 * B / R) (ε := ε / (2 * R))
      (fun i ↦ (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).2 (hd i))
      (fun i _ hw ↦ Complex.norm_dslope_le_div_of_mapsTo_ball (hd i)
        (mapsTo_diameter hR (hb i)) hw)
      (tendsto_dslope_of_real hR hd hb ht) (by positivity)
    have ht₀ : Tendsto (fun i ↦ F i 0) l (𝓝 0) := by simpa using ht 0 (by simpa)
    filter_upwards [h₁, Metric.tendsto_nhds.1 ht₀ _ (half_pos hε)] with i hi hi₀
    rw [dist_zero_right] at hi₀
    have h₂ : ‖z‖ * (ε / (2 * R)) ≤ ε / 2 := by
      have hzr : ‖z‖ < R := by simpa using hz
      refine (mul_le_mul_of_nonneg_right hzr.le (by positivity)).trans_eq ?_
      field_simp
    have he := sub_smul_dslope (F i) 0 z
    rw [sub_zero, smul_eq_mul] at he
    calc
      _ ≤ ‖F i z - F i 0‖ + ‖F i 0‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖z‖ * (2 * B / R * (2 * ‖z‖ / R) ^ n + ε / (2 * R)) + ε / 2 := by
        rw [← he, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hi (norm_nonneg _)) hi₀.le
      _ ≤ _ := by
        rw [mul_add]
        exact (add_le_add (add_le_add (le_refl _) h₂) (le_refl _)).trans_eq (by ring)

/-- Let `F_i` be holomorphic with `|F_i| ≤ B` for `|z| < R`, and let `F_i(x) → 0` for all real
`|x| < R`. Then `F_i(z) → 0` for every complex `z` with `|z| < R / 2`. -/
theorem tendsto_zero_on_halfDisc (hR : 0 < R)
    (hd : ∀ i, DifferentiableOn ℂ (F i) (ball 0 R))
    (hb : ∀ i w, w ∈ ball (0 : ℂ) R → ‖F i w‖ ≤ B)
    (ht : ∀ x : ℝ, |x| < R → Tendsto (fun i ↦ F i x) l (𝓝 0))
    {z : ℂ} (hz : ‖z‖ < R / 2) : Tendsto (fun i ↦ F i z) l (𝓝 0) := by
  have h₁ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2 * ‖z‖ / R by positivity) ((div_lt_one hR).2 (by linarith))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := ((h₁.const_mul B).eventually_lt_const
    (show B * 0 < ε / 2 by simpa using half_pos hε)).exists
  have h₂ : z ∈ ball (0 : ℂ) R := by rw [mem_ball, dist_zero_right]; linarith
  filter_upwards [eventually_norm_le_pow hR hd hb ht h₂ n (half_pos hε)] with i hi
  rw [dist_zero_right]
  exact hi.trans_lt (by linarith)

end Convergence

end ManyBody

end
