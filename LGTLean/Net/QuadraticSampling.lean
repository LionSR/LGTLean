/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Recovering a quadratic coefficient from samples

Consider uniformly bounded even holomorphic functions on a
common disc. Sample each on a real lattice whose spacing tends
to zero. Convergence of the samples at fixed positive distances
from the origin determines the limiting quadratic coefficient,
even when the sampling error divided by the spacing squared
does not tend to zero.

The proof applies Schwarz's lemma to two successive difference
quotients. This estimate will be used for characteristic
determinants of finite Bloch matrices.
-/

open Filter Metric Set Topology

noncomputable section

namespace LGT

private theorem dist_div_sq_le {f : ℂ → ℂ} {B R : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball 0 R)) (hB : ∀ z ∈ ball (0 : ℂ) R, ‖f z‖ ≤ B)
    (he : ∀ z, f (-z) = f z) (h₀ : f 0 = 0)
    {x y : ℝ} (hx : x ∈ Ioo 0 R) (hy : y ∈ Ioo 0 R) :
    dist (f x / (x : ℂ) ^ 2) (f y / (y : ℂ) ^ 2) ≤ (2 * (B / R / R) / R) * (x + y) := by
  let g := dslope f 0
  let q := dslope g 0
  have hg : DifferentiableOn ℂ g (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).2 hd
  have hq : DifferentiableOn ℂ q (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).2 hg
  have hg₀ : g 0 = 0 := by
    have h := deriv_comp_neg f 0
    rw [funext he, neg_zero] at h
    exact (dslope_same f 0).trans (neg_eq_self.1 h.symm)
  have hgB : MapsTo g (ball 0 R) (closedBall (g 0) (B / R)) := by
    rw [hg₀]
    intro z hz
    rw [mem_closedBall, dist_zero_right]
    exact Complex.norm_dslope_le_div_of_mapsTo_ball hd
      (by simpa [MapsTo, h₀, mem_closedBall] using hB) hz
  have hqB (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : ‖q z‖ ≤ B / R / R :=
    Complex.norm_dslope_le_div_of_mapsTo_ball hg hgB hz
  have hb : MapsTo q (ball 0 R) (closedBall (q 0) (2 * (B / R / R))) := by
    intro z hz
    rw [mem_closedBall, two_mul]
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hqB z hz) (hqB 0 (mem_ball_self hR)))
  have ht (t : ℝ) (ht : t ∈ Ioo 0 R) :
      dist (f t / (t : ℂ) ^ 2) (q 0) ≤ 2 * (B / R / R) / R * t := by
    have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
    have hq' : q t = f t / (t : ℂ) ^ 2 := by
      change dslope g 0 t = _
      rw [dslope_of_ne _ hn, slope_def_field, hg₀, sub_zero, sub_zero]
      dsimp only [g]
      rw [dslope_of_ne _ hn, slope_def_field, h₀, sub_zero, sub_zero, div_div, sq]
    rw [← hq']
    have hz : (t : ℂ) ∈ ball 0 R := by
      simpa [mem_ball, Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
    simpa [Real.norm_eq_abs, abs_of_pos ht.1] using
      Complex.dist_le_div_mul_dist_of_mapsTo_ball hq hb hz
  rw [mul_add]
  exact (dist_triangle_right _ _ (q 0)).trans (add_le_add (ht x hx) (ht y hy))

/-- **Quadratic asymptotics down to a single lattice spacing.**
Let `r i` tend to zero through positive values. Suppose the
samples of `f i` on the multiples of `r i` converge to `F t`
whenever the sampling points converge to a fixed `t > 0`.
If `F t / t²` tends to `a`, the same limit holds at the first
positive sampling point of each function. -/
theorem tendsto_div_sq_of_samples {I : Type*} {l : Filter I} {f : I → ℂ → ℂ}
    {r : I → ℝ} {F : ℝ → ℂ} {a : ℂ} {B R : ℝ} (hR : 0 < R)
    (hr : Tendsto r l (𝓝[>] 0))
    (hd : ∀ i, DifferentiableOn ℂ (f i) (ball 0 R))
    (hB : ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) R, ‖f i z‖ ≤ B)
    (he : ∀ i z, f i (-z) = f i z) (h₀ : ∀ i, f i 0 = 0)
    (hs : ∀ t > 0, ∀ n : I → ℕ, Tendsto (fun i ↦ (n i : ℝ) * r i) l (𝓝 t) →
      Tendsto (fun i ↦ f i ((n i : ℝ) * r i : ℝ)) l (𝓝 (F t)))
    (ha : Tendsto (fun t : ℝ ↦ F t / (t : ℂ) ^ 2) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun i ↦ f i (r i) / (r i : ℂ) ^ 2) l (𝓝 a) := by
  let C := 2 * (B / R / R) / R
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc : Tendsto (fun t : ℝ ↦ C * t + dist (F t / (t : ℂ) ^ 2) a) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (hid.const_mul C).add (ha.dist (tendsto_const_nhds (x := a)))
  have ht' : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < R := by
    exact Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds hR).filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ⟨ht, h₁⟩, htε⟩ := (ht'.and (hc.eventually (gt_mem_nhds hε))).exists
  let n (i : I) := ⌊t * (r i)⁻¹⌋₊
  let p (i : I) := (n i : ℝ) * r i
  have hp : Tendsto p l (𝓝 t) := by
    simpa only [Function.comp_def, div_eq_mul_inv, inv_inv] using
      (tendsto_nat_floor_mul_div_atTop (le_of_lt ht)).comp (tendsto_inv_nhdsGT_zero.comp hr)
  have hpt : Tendsto (fun i ↦ f i (p i) / (p i : ℂ) ^ 2) l (𝓝 (F t / (t : ℂ) ^ 2)) :=
    (hs t ht n hp).div (hp.ofReal.pow 2) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'))
  have hr' := tendsto_nhdsWithin_iff.mp hr
  have hlim := ((hr'.1.add hp).const_mul C).add (hpt.dist (tendsto_const_nhds (x := a)))
  rw [zero_add] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds htε), hB, hr'.2, hr'.1.eventually
    (gt_mem_nhds hR), hp.eventually (Ioo_mem_nhds ht h₁)] with i hi hb h₀' h₁' h₂
  exact lt_of_le_of_lt ((dist_triangle _ _ _).trans (add_le_add_left
    (dist_div_sq_le hR (hd i) hb (he i) (h₀ i) ⟨h₀', h₁'⟩ h₂) _)) hi

/-- **The rise of a simple level from the origin.** At real
momenta let `f i` be the characteristic polynomial evaluated
at one of the energies at rest. The other energies need only
converge as lists, with repetitions allowed. Simplicity is
required solely for the chosen limiting level at the origin. -/
theorem tendsto_level_div_sq_of_samples {I J : Type*} [Fintype J] {l : Filter I}
    {f : I → ℂ → ℂ} {r : I → ℝ} {a B R : ℝ} {G : I → ℝ → J → ℝ} {F : ℝ → J → ℝ}
    (j : J) (hR : 0 < R) (hr : Tendsto r l (𝓝[>] 0))
    (hd : ∀ i, DifferentiableOn ℂ (f i) (ball 0 R))
    (hB : ∀ᶠ i in l, ∀ z ∈ ball (0 : ℂ) R, ‖f i z‖ ≤ B)
    (he : ∀ i z, f i (-z) = f i z)
    (hf : ∀ i t, f i (t : ℝ) = ∏ k, ((G i 0 j : ℂ) - G i t k))
    (hs : ∀ t ≥ 0, ∀ n : I → ℕ, Tendsto (fun i ↦ (n i : ℝ) * r i) l (𝓝 t) →
      ∀ k, Tendsto (fun i ↦ G i (n i * r i) k) l (𝓝 (F t k)))
    (hc : ContinuousAt F 0) (hj : ∀ k, F 0 k = F 0 j → k = j)
    (ha : Tendsto (fun t ↦ (F t j - F 0 j) / t ^ 2) (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun i ↦ (G i (r i) j - G i 0 j) / r i ^ 2) l (𝓝 a) := by
  classical
  let S := Finset.univ.erase j
  let p (x y : J → ℝ) := ∏ k ∈ S, ((x j : ℂ) - y k)
  have hp : p (F 0) (F 0) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k hk ↦
    sub_ne_zero.mpr (Complex.ofReal_injective.ne
      (fun h ↦ (Finset.mem_erase.mp hk).1 (hj k h.symm)))
  have ht₀ (k) : Tendsto (fun i ↦ G i 0 k) l (𝓝 (F 0 k)) := by
    simpa using hs 0 le_rfl (fun _ ↦ 0)
      (by simpa using (tendsto_const_nhds (f := l) (x := (0 : ℝ)))) k
  have ht₁ (k) : Tendsto (fun i ↦ G i (r i) k) l (𝓝 (F 0 k)) := by
    simpa using hs 0 le_rfl (fun _ ↦ 1)
      (by simpa using (tendsto_nhdsWithin_iff.mp hr).1) k
  have hpt : Tendsto (fun i ↦ p (G i 0) (G i (r i))) l (𝓝 (p (F 0) (F 0))) :=
    tendsto_finsetProd S fun k _ ↦ (ht₀ j).ofReal.sub (ht₁ k).ofReal
  have hs' (t : ℝ) (ht : 0 < t) (n : I → ℕ) (hn : Tendsto (fun i ↦ (n i : ℝ) * r i) l (𝓝 t)) :
      Tendsto (fun i ↦ f i ((n i : ℝ) * r i : ℝ)) l (𝓝 (∏ k, ((F 0 j : ℂ) - F t k))) := by
    simp_rw [hf]
    exact tendsto_finsetProd _ fun k _ ↦ (ht₀ j).ofReal.sub (hs t ht.le n hn k).ofReal
  have hp' : Tendsto (fun t ↦ p (F 0) (F t)) (𝓝[>] 0) (𝓝 (p (F 0) (F 0))) :=
    tendsto_finsetProd S fun k _ ↦ tendsto_const_nhds.sub
      (((tendsto_pi_nhds.mp hc.tendsto) k).mono_left nhdsWithin_le_nhds).ofReal
  have hF : Tendsto (fun t : ℝ ↦ (∏ k, ((F 0 j : ℂ) - F t k)) / (t : ℂ) ^ 2)
      (𝓝[>] 0) (𝓝 (-(a : ℂ) * p (F 0) (F 0))) := by
    refine (ha.ofReal.neg.mul hp').congr fun t ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    push_cast
    dsimp only [p, S]
    ring
  have hz (i) : f i 0 = 0 := by
    rw [← Complex.ofReal_zero, hf]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _)
  have h := ((tendsto_div_sq_of_samples hR hr hd hB he hz hs' hF).div hpt hp).neg
  rw [mul_div_cancel_right₀ _ hp, neg_neg] at h
  have h' : Tendsto (fun i ↦ (((G i (r i) j - G i 0 j) / r i ^ 2 : ℝ) : ℂ)) l
      (𝓝 (a : ℂ)) := by
    refine h.congr' ?_
    filter_upwards [hpt.eventually_ne hp] with i hi
    simp only [Pi.div_apply]
    rw [hf, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    change -(_ * p (G i 0) (G i (r i)) / _ / _) = _
    rw [mul_div_right_comm, mul_div_cancel_right₀ _ hi]
    push_cast
    ring
  exact (Complex.continuous_re.tendsto _).comp h'

end LGT
