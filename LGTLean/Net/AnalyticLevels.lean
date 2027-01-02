/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Projection of a real analytic zero set over a null set of energies

Write `x` for a real parameter and `z` for energy. Consider an analytic
equation `f(x,z) = 0` and a null set of energies at which `f(·,z)` does
not vanish identically. The set of parameters attaining any of these
energies has measure zero. Neither a choice of branches nor a bound
on their multiplicities is necessary.

At a zero of order `n+1` in `x` the derivative of order `n` vanishes
and has nonzero first derivative in `x`. On this part of the zero set,
`x` is locally Lipschitz as a function of `z`. Countable covers suffice.
-/

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

noncomputable section

namespace LGT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem volume_fst_image_eq_zero_of_lipschitz {S : Set (ℝ × ℝ)}
    (hs : volume (Prod.snd '' S) = 0) {C : ℝ≥0}
    (h : ∀ p ∈ S, ∀ q ∈ S, dist p.1 q.1 ≤ C * dist p.2 q.2) :
    volume (Prod.fst '' S) = 0 := by
  let g : ℝ → ℝ × ℝ := Function.invFunOn Prod.snd S
  have hg (z : ℝ) (hz : z ∈ Prod.snd '' S) : g z ∈ S ∧ (g z).2 = z :=
    Function.invFunOn_pos hz
  have hl : LipschitzOnWith C (Prod.fst ∘ g) (Prod.snd '' S) := by
    refine lipschitzOnWith_iff_dist_le_mul.2 fun z hz w hw ↦ ?_
    simpa only [Function.comp_apply, (hg z hz).2, (hg w hw).2] using
      h _ (hg z hz).1 _ (hg w hw).1
  have hi : Prod.fst '' S ⊆ (Prod.fst ∘ g) '' (Prod.snd '' S) := by
    rintro _ ⟨p, hp, rfl⟩
    have hu := hg _ (mem_image_of_mem Prod.snd hp)
    refine ⟨p.2, mem_image_of_mem _ hp, dist_le_zero.1 ?_⟩
    simpa only [Function.comp_apply, hu.2, dist_self, mul_zero] using h _ hu.1 _ hp
  have hu := hl.hausdorffMeasure_image_le (d := 1) zero_le_one
  rw [hausdorffMeasure_real, hs, mul_zero] at hu
  exact measure_mono_null hi (nonpos_iff_eq_zero.1 hu)

private theorem local_zero_graph {f : ℝ × ℝ → E} {p : ℝ × ℝ}
    {L : (ℝ × ℝ) →L[ℝ] E} (h : HasStrictFDerivAt f L p) (hL : L (1, 0) ≠ 0) :
    ∃ U ∈ 𝓝 p, ∃ C : ℝ≥0, ∀ x ∈ U, ∀ y ∈ U, f x = 0 → f y = 0 →
      dist x.1 y.1 ≤ C * dist x.2 y.2 := by
  let c : ℝ≥0 := ‖L (1, 0)‖₊ / 2
  have hc : 0 < c := div_pos (nnNorm_pos.2 hL) (by norm_num)
  obtain ⟨U, hU, hlin⟩ := h.approximates_deriv_on_nhds (.inr hc)
  refine ⟨U, hU, (c + ‖L‖₊) / c, fun x hx y hy fx fy ↦ ?_⟩
  have hu := hlin x hx y hy
  rw [fx, fy, sub_zero, zero_sub, norm_neg, Prod.norm_def, Prod.fst_sub, Prod.snd_sub] at hu
  have hv := L.le_opNorm (0, x.2 - y.2)
  rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)] at hv
  have hw := norm_sub_le (L (x - y)) (L (0, x.2 - y.2))
  rw [← map_sub, show x - y - (0, x.2 - y.2) = (x.1 - y.1) • (1, (0 : ℝ)) by
    ext <;> simp, map_smul, norm_smul] at hw
  have he : ‖L (1, 0)‖ = 2 * (c : ℝ) := by simp [c]; ring
  have hn := mul_le_mul_of_nonneg_left (max_le_add_of_nonneg
    (norm_nonneg (x.1 - y.1)) (norm_nonneg (x.2 - y.2))) (NNReal.coe_nonneg c)
  rw [he] at hw
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_add, coe_nnNorm, div_mul_eq_mul_div,
    le_div_iff₀ (show (0 : ℝ) < c from hc)]
  linarith only [hu, hv, hw, hn]

private theorem volume_fst_regular_zero {f : ℝ × ℝ → E}
    (hf : ∀ p, AnalyticAt ℝ f p) {s : Set ℝ} (hs : volume s = 0) :
    volume (Prod.fst '' {p | p.2 ∈ s ∧ f p = 0 ∧ fderiv ℝ f p (1, 0) ≠ 0}) = 0 := by
  let R := {p : ℝ × ℝ | p.2 ∈ s ∧ f p = 0 ∧ fderiv ℝ f p (1, 0) ≠ 0}
  have hl (p : ℝ × ℝ) (hp : p ∈ R) :
      ∃ V ∈ 𝓝[R] p, volume (Prod.fst '' V) = 0 := by
    obtain ⟨U, hU, C, hC⟩ := local_zero_graph (hf p).hasStrictFDerivAt hp.2.2
    refine ⟨U ∩ R, inter_mem (mem_nhdsWithin_of_mem_nhds hU) self_mem_nhdsWithin,
      volume_fst_image_eq_zero_of_lipschitz (C := C) (measure_mono_null ?_ hs)
        (fun x hx y hy ↦ hC x hx.1 y hy.1 hx.2.2.1 hy.2.2.1)⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2.1
  choose! V hV hv using hl
  obtain ⟨T, ht, hc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hV
  refine measure_mono_null (image_mono hcov) ?_
  simp only [image_iUnion]
  exact (measure_biUnion_null_iff hc).2 fun p hp ↦ hv p (ht hp)

private def lineDeriv (n : ℕ) (f : ℝ × ℝ → E) (p : ℝ × ℝ) : E :=
  iteratedDeriv n (fun x ↦ f (x, p.2)) p.1

private theorem lineDeriv_succ {f : ℝ × ℝ → E} {p : ℝ × ℝ} {n : ℕ}
    (h : AnalyticAt ℝ (lineDeriv n f) p) :
    lineDeriv (n + 1) f p = fderiv ℝ (lineDeriv n f) p (1, 0) := by
  have hu := h.differentiableAt.hasFDerivAt.comp_hasDerivAt p.1
    ((hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ p.2))
  simpa only [lineDeriv, iteratedDeriv_succ, Function.comp_def] using hu.deriv

variable [CompleteSpace E]

private theorem analytic_lineDeriv {f : ℝ × ℝ → E} (hf : ∀ p, AnalyticAt ℝ f p)
    (n : ℕ) (p : ℝ × ℝ) : AnalyticAt ℝ (lineDeriv n f) p := by
  induction n generalizing p with
  | zero =>
    rw [show lineDeriv 0 f = f by ext; simp [lineDeriv]]
    exact hf p
  | succ n ih =>
    let L := ContinuousLinearMap.apply ℝ E ((1, 0) : ℝ × ℝ)
    have he : lineDeriv (n + 1) f = L ∘ fderiv ℝ (lineDeriv n f) :=
      funext fun q ↦ lineDeriv_succ (ih q)
    rw [he]
    exact (L.analyticAt _).comp (ih p).fderiv

/-- For an analytic equation, projecting the solutions above a
null set of energies gives a null set of parameters, provided no
energy in the set solves the equation identically in the parameter. -/
theorem volume_fst_image_analytic_zero {f : ℝ × ℝ → E}
    (hf : ∀ p, AnalyticAt ℝ f p) {s : Set ℝ} (hs : volume s = 0)
    (hn : ∀ z ∈ s, ∃ t, f (t, z) ≠ 0) :
    volume (Prod.fst '' {p | p.2 ∈ s ∧ f p = 0}) = 0 := by
  let R (n : ℕ) := {p : ℝ × ℝ | p.2 ∈ s ∧ lineDeriv n f p = 0 ∧
    fderiv ℝ (lineDeriv n f) p (1, 0) ≠ 0}
  have hr (n : ℕ) : volume (Prod.fst '' R n) = 0 :=
    volume_fst_regular_zero (analytic_lineDeriv hf n) hs
  refine measure_mono_null ?_ (measure_iUnion_null hr)
  rintro _ ⟨⟨x, z⟩, ⟨hz, hx⟩, rfl⟩
  let g : ℝ → E := fun y ↦ f (y, z)
  have hg : AnalyticOnNhd ℝ g univ := fun y _ ↦
    (hf (y, z)).comp (f := fun t : ℝ ↦ (t, z)) (analyticAt_id.prod analyticAt_const)
  have hu : analyticOrderAt g x ≠ ⊤ := by
    intro he
    have hi : g = fun _ ↦ 0 := hg.eq_of_eventuallyEq
      (fun _ _ ↦ analyticAt_const) (analyticOrderAt_eq_top.1 he)
    obtain ⟨t, ht⟩ := hn z hz
    exact ht (congrFun hi t)
  obtain ⟨n, he⟩ := ENat.ne_top_iff_exists.1 hu
  obtain ⟨hl, hh⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero
    (hg x (mem_univ _))).1 he.symm
  cases n with
  | zero => exact (hh (by rw [iteratedDeriv_zero]; exact hx)).elim
  | succ n =>
    refine mem_iUnion.2 ⟨n, (x, z), ⟨hz, hl n (Nat.lt_succ_self _), ?_⟩, rfl⟩
    rw [← lineDeriv_succ (analytic_lineDeriv hf n _)]
    exact hh

end LGT
