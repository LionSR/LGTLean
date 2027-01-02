/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# A Lipschitz bound on the deviation of a dispersion relation from two cosines

Let `F` be a function of two complex momenta, and for `h ∈ ℝ` let `hoppingRemainder F h k = Re F(k)
+ 2h (cos k₀ + cos k₁)` at real `k`. Suppose that `F` is the limit at real momenta of entire
functions `ε i` such that `|ε i(k) - (m i - 2h (cos k₀ + cos k₁))| ≤ C` for
`|Im k₀| + |Im k₁| ≤ 1/8`, with arbitrary constants `m i`. Then

    |hoppingRemainder F h x - hoppingRemainder F h y| ≤ 32 C ‖x - y‖

at real `x`, `y`. The constants `m i` cancel in the increments. The limit is needed only along some
sequence of momenta for each `k`, as on a sequence of growing tori. The factor comes from Schwarz's
lemma on a polydisc of radius `1/16`.

## Main definitions

* `LGT.hoppingRemainder`.

## Main results

* `LGT.hoppingRemainder_le_of_limit`.
-/

open Filter Metric Set Topology

noncomputable section

namespace LGT

/-- An entire function of two variables bounded by `C` for `|Im k₀| + |Im k₁| ≤ 1/8` satisfies
`|f x - f y| ≤ 32 C ‖x - y‖` at real points, in the maximum norm. -/
theorem norm_increment_le_of_strip {f : (Fin 2 → ℂ) → ℂ} (hf : Differentiable ℂ f)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ k : Fin 2 → ℂ, ∑ i, |(k i).im| ≤ 1 / 8 → ‖f k‖ ≤ C)
    (x y : Fin 2 → ℝ) :
    ‖f (fun j ↦ x j) - f (fun j ↦ y j)‖ ≤ 32 * C * ‖x - y‖ := by
  let S := {k : Fin 2 → ℂ | ∀ j, (k j).im = 0}
  have hc : Convex ℝ S := by
    intro u hu v hv a b _ _ _ j
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_im, Complex.smul_im, hu j, hv j,
      smul_zero, add_zero]
  have hd (z) (hz : z ∈ S) : ‖fderiv ℂ f z‖ ≤ 32 * C := by
    have hr (w : Fin 2 → ℂ) (hw : w ∈ ball z (1 / 16)) : ‖f w‖ ≤ C := by
      rw [mem_ball, dist_eq_norm_sub] at hw
      have h (j) : |(w j).im| ≤ 1 / 16 := by
        have h₁ := (Complex.abs_im_le_norm ((w - z) j)).trans
          ((norm_le_pi_norm _ j).trans hw.le)
        simpa only [Pi.sub_apply, Complex.sub_im, hz j, sub_zero] using h₁
      apply hb
      rw [Fin.sum_univ_two]
      linarith [h 0, h 1]
    have h₁ : MapsTo f (ball z (1 / 16)) (closedBall (f z) (2 * C)) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm_sub, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hr w hw) (hr _ (mem_ball_self (by norm_num))))
    refine (Complex.norm_fderiv_le_div_of_mapsTo_ball hf.differentiableOn h₁
      (by norm_num)).trans_eq ?_
    ring
  refine (hc.norm_image_sub_le_of_norm_fderiv_le (fun z _ ↦ hf z) hd
    (x := fun j ↦ (y j : ℂ)) (y := fun j ↦ (x j : ℂ)) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
  refine mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ ?_)
    (by positivity)
  rw [Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real]
  exact norm_le_pi_norm (x - y) j

/-- The function `Re F(k) + 2h (cos k₀ + cos k₁)` of two real momenta, the deviation of `F` from the
nearest-neighbour dispersion `-2h (cos k₀ + cos k₁)`. -/
def hoppingRemainder (F : (Fin 2 → ℂ) → ℂ) (h : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  (F fun j ↦ k j).re + 2 * h * (Real.cos (k 0) + Real.cos (k 1))

/-- If `F` is the limit of entire functions `ε i` with `|ε i - (m i - 2h (cos k₀ + cos k₁))| ≤ C`
for `|Im k₀| + |Im k₁| ≤ 1/8`, then `hoppingRemainder F h` is Lipschitz at real momenta with the
constant `32 C`, for any constants `m i`. -/
theorem hoppingRemainder_le_of_limit {I : Type*} {l : Filter I} [l.NeBot]
    {ε : I → (Fin 2 → ℂ) → ℂ} {F : (Fin 2 → ℂ) → ℂ}
    (hε : ∀ i, Differentiable ℂ (ε i)) {m : I → ℂ} {h C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ i, ∀ k : Fin 2 → ℂ, ∑ j, |(k j).im| ≤ 1 / 8 →
      ‖ε i k - (m i - 2 * h * (Complex.cos (k 0) + Complex.cos (k 1)))‖ ≤ C)
    (ht : ∀ k : Fin 2 → ℝ, ∃ p : I → Fin 2 → ℝ, Tendsto p l (𝓝 k) ∧
      Tendsto (fun i ↦ ε i fun j ↦ p i j) l (𝓝 (F fun j ↦ k j))) (x y : Fin 2 → ℝ) :
    |hoppingRemainder F h x - hoppingRemainder F h y| ≤ 32 * C * ‖x - y‖ := by
  have hl (k) : ∃ p : I → Fin 2 → ℝ, Tendsto p l (𝓝 k) ∧
      Tendsto (fun i ↦ hoppingRemainder (ε i) h (p i)) l (𝓝 (hoppingRemainder F h k)) := by
    obtain ⟨p, hp, he⟩ := ht k
    have h₁ (j) := (Real.continuous_cos.tendsto _).comp (tendsto_pi_nhds.1 hp j)
    exact ⟨p, hp, ((Complex.continuous_re.tendsto _).comp he).add
      (((h₁ 0).add (h₁ 1)).const_mul (2 * h))⟩
  obtain ⟨p, hp, h₁⟩ := hl x
  obtain ⟨q, hq, h₂⟩ := hl y
  refine le_of_tendsto_of_tendsto' (h₁.sub h₂).abs ((hp.sub hq).norm.const_mul _) fun i ↦ ?_
  let g := fun k : Fin 2 → ℂ ↦ ε i k - (m i - 2 * h * (Complex.cos (k 0) + Complex.cos (k 1)))
  have hg : Differentiable ℂ g := (hε i).sub (by fun_prop)
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans
    (norm_increment_le_of_strip hg hC (hb i) (p i) (q i)))
  have hr (k : Fin 2 → ℝ) : (g fun j ↦ k j).re = hoppingRemainder (ε i) h k - (m i).re := by
    dsimp only [g, hoppingRemainder]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_add,
      ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.sub_re, Complex.sub_re, Complex.ofReal_re]
    ring
  rw [Complex.sub_re, hr, hr, sub_sub_sub_cancel_right]

end LGT

end
