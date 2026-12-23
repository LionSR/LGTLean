/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Blocks
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Spectral projections of a separated part of the spectrum, and their perturbation

Let `a` be a self-adjoint element of a unital C*-algebra, for instance a bounded self-adjoint
operator on a Hilbert space of any dimension, and let `s ⊆ ℝ` be a set such that the spectrum of
`a` in `s` has distance at least `Δ > 0` from the rest of the spectrum. The indicator function of
`s` is then continuous on the spectrum of `a`, and the continuous functional calculus defines the
spectral projection `χ_s(a)`. Nothing is assumed about the position of the two parts: the part in
`s` need not be the lowest one, nor consist of one interval.

For a self-adjoint `b` with `‖b - a‖ < Δ / 2` the spectrum of `b` splits into the part within
`Δ / 2` of `σ(a) ∩ s` and the rest, which is at least `Δ - ‖b - a‖` away from `σ(a) ∩ s`. The
file proves these facts and the following.

* **Davis–Kahan bound.** If `σ(a) ∩ s` lies in a closed ball of radius `r` and `σ(a) \ s` outside
  the open ball of radius `r + Δ` with the same center, or the other way round, then the two
  spectral projections satisfy `‖p' - p‖ ≤ ‖b - a‖ / (Δ - ‖b - a‖) < 1`. This covers any
  interval, bounded or not. The bound improves `2 ‖b - a‖ / Δ` of the source.
* **Identification.** If `b` commutes with `p = χ_s(a)` and `‖b - a‖ < Δ / 2`, then `p` is the
  spectral projection of `b` as well, with no hypothesis on the position of the two parts.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 768–845 (`epsilon_c`, `lemma:per1`), in finite dimension.

**Local fix (the set of perturbed eigenvalues):** the source takes the eigenvalues of `H` in the
interval `I` obtained from `I₀` by margins of thickness `Δ / 2` (line 789). An interval `I₀` that
extends beyond the eigenvalues in it can have other eigenvalues of `H₀` within `Δ / 2`, and the
statement then fails already for `V = 0`. The margins are taken here around the spectrum in
`I₀`; see `docs/paper-gaps/bdl11_interval_margins.tex`.

## Main definitions

* `ManyBody.spectralProj` — `χ_s(a)`.
* `ManyBody.HasSpectralGap` — the distance of the two parts of the spectrum.
* `ManyBody.nearSpectrum` — the points within `δ` of `σ(a) ∩ s`.

## Main results

* `ManyBody.exists_mem_spectrum_abs_sub_le` — the spectrum moves by at most `‖b - a‖`.
* `ManyBody.HasSpectralGap.of_norm_sub_le` — the gap of `b`.
* `ManyBody.spectralProj_eq_of_commute` — the identification.
* `ManyBody.norm_spectralProj_sub_le` — the Davis–Kahan bound.
-/

open Metric Set

namespace ManyBody

variable {A : Type*} [CStarAlgebra A] {a b x : A} {s : Set ℝ} {Δ : ℝ}

/-! ### Intertwining and the functional calculus -/

/-- **The continuous functional calculus respects intertwiners**: `x a = b x` implies
`x f(a) = f(b) x`. -/
theorem semiconjBy_cfc (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (h : x * a = b * x)
    (f : ℝ → ℝ) (hfa : ContinuousOn f (spectrum ℝ a)) (hfb : ContinuousOn f (spectrum ℝ b)) :
    x * cfc f a = cfc f b * x := by
  set K := spectrum ℝ a ∪ spectrum ℝ b
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    ((spectrum.isCompact (𝕜 := ℝ) a).union (spectrum.isCompact (𝕜 := ℝ) b))
  have key : ∀ g : C(K, ℝ), x * cfcHomSuperset ha subset_union_left g =
      cfcHomSuperset hb subset_union_right g * x := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      have h1 : ∀ {c : A} (hc : IsSelfAdjoint c) (hs : spectrum ℝ c ⊆ K),
          cfcHomSuperset hc hs (.const K r) = algebraMap ℝ A r := fun hc hs ↦
        AlgHomClass.commutes (cfcHomSuperset hc hs) r
      rw [h1, h1]
      exact (Algebra.commutes r x).symm
    | id => rw [cfcHomSuperset_id, cfcHomSuperset_id, h]
    | star_id =>
      rw [map_star, map_star, cfcHomSuperset_id, cfcHomSuperset_id, ha.star_eq, hb.star_eq, h]
    | add f g hf hg => rw [map_add, map_add, mul_add, add_mul, hf, hg]
    | mul f g hf hg => rw [map_mul, map_mul, ← mul_assoc, hf, mul_assoc, hg, mul_assoc]
    | frequently f hf =>
      have h1 := cfcHomSuperset_continuous ha (subset_union_left : _ ⊆ K)
      have h2 := cfcHomSuperset_continuous hb (subset_union_right : _ ⊆ K)
      exact hf.mem_of_closed (s := {g | x * cfcHomSuperset ha subset_union_left g =
        cfcHomSuperset hb subset_union_right g * x}) (isClosed_eq (by fun_prop) (by fun_prop))
  have hf : ContinuousOn f K := hfa.union_of_isClosed hfb 
    (spectrum.isClosed (𝕜 := ℝ) a) (spectrum.isClosed (𝕜 := ℝ) b)
  have h1 := key ⟨_, hf.domRestrict⟩
  rwa [cfc_apply f a ha hfa, cfc_apply f b hb hfb]

/-! ### The spectral projection -/

/-- **The spectral projection** `χ_s(a)` of a self-adjoint `a`, by the continuous functional
calculus: meaningful when `s` separates the spectrum of `a` into two closed parts. -/
noncomputable def spectralProj (s : Set ℝ) (a : A) : A :=
  cfc (s.indicator fun _ ↦ (1 : ℝ)) a

/-- **A spectral gap** `Δ` between the part of the spectrum of `a` in `s` and the rest. Source:
arXiv:1105.0675, line 777. -/
def HasSpectralGap (a : A) (s : Set ℝ) (Δ : ℝ) : Prop :=
  ∀ x ∈ spectrum ℝ a ∩ s, ∀ y ∈ spectrum ℝ a \ s, Δ ≤ |x - y|

/-- The points within `δ` of the part of the spectrum of `a` in `s`. -/
noncomputable def nearSpectrum (a : A) (s : Set ℝ) (δ : ℝ) : Set ℝ :=
  thickening δ (spectrum ℝ a ∩ s)

theorem mem_nearSpectrum {δ y : ℝ} :
    y ∈ nearSpectrum a s δ ↔ ∃ x ∈ spectrum ℝ a ∩ s, |y - x| < δ := by
  rw [nearSpectrum, mem_thickening_iff]
  rfl

/-- The indicator function of `s` is continuous on a set in which `s` is separated. -/
theorem continuousOn_indicator_of_gap {T : Set ℝ} (hΔ : 0 < Δ)
    (h : ∀ x ∈ T ∩ s, ∀ y ∈ T \ s, Δ ≤ |x - y|) (u v : ℝ → ℝ) (hu : ContinuousOn u T)
    (hv : ContinuousOn v T) [DecidablePred (· ∈ s)] :
    ContinuousOn (fun x ↦ if x ∈ s then u x else v x) T := by
  intro x hx
  have hball : T ∩ ball x Δ ∈ nhdsWithin x T := inter_mem_nhdsWithin T (ball_mem_nhds x hΔ)
  by_cases hs : x ∈ s
  · refine (hu x hx).congr_of_eventuallyEq ?_ (ite_eq_left hs)
    filter_upwards [hball] with y hy
    refine ite_eq_left ?_
    by_contra hys
    have h1 := h x ⟨hx, hs⟩ y ⟨hy.1, hys⟩
    rw [mem_inter_iff, mem_ball, Real.dist_eq, abs_sub_comm] at hy
    linarith [hy.2]
  · refine (hv x hx).congr_of_eventuallyEq ?_ (ite_eq_right hs)
    filter_upwards [hball] with y hy
    refine ite_eq_right fun hys ↦ ?_
    have h1 := h y ⟨hy.1, hys⟩ x ⟨hx, hs⟩
    rw [mem_inter_iff, mem_ball, Real.dist_eq] at hy
    linarith [hy.2]

theorem HasSpectralGap.continuousOn (h : HasSpectralGap a s Δ) (hΔ : 0 < Δ) :
    ContinuousOn (s.indicator fun _ ↦ (1 : ℝ)) (spectrum ℝ a) := by
  classical
  exact continuousOn_indicator_of_gap hΔ h (fun _ ↦ 1) (fun _ ↦ 0) continuousOn_const
    continuousOn_const |>.congr fun x _ ↦ by simp [indicator_apply]

theorem HasSpectralGap.compl (h : HasSpectralGap a s Δ) : HasSpectralGap a sᶜ Δ :=
  fun x hx y hy ↦ by
    rw [abs_sub_comm]
    exact h y ⟨hy.1, not_not.mp hy.2⟩ x hx

theorem HasSpectralGap.mono {Δ' : ℝ} (h : HasSpectralGap a s Δ) (hΔ : Δ' ≤ Δ) :
    HasSpectralGap a s Δ' :=
  fun x hx y hy ↦ hΔ.trans (h x hx y hy)

/-- The spectral projection of a separated part of the spectrum is a projection. -/
theorem isStarProjection_spectralProj (h : HasSpectralGap a s Δ) (hΔ : 0 < Δ) :
    IsStarProjection (spectralProj s a) where
  isIdempotentElem := by
    have hc := h.continuousOn hΔ
    rw [IsIdempotentElem, spectralProj, ← cfc_mul _ _ a hc hc]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  isSelfAdjoint := cfc_predicate _ a

/-- The spectral projection commutes with `a`. -/
theorem commute_spectralProj (s : Set ℝ) (a : A) : Commute (spectralProj s a) a :=
  Commute.cfc_real (Commute.refl a) _

theorem spectralProj_compl (ha : IsSelfAdjoint a) (h : HasSpectralGap a s Δ) (hΔ : 0 < Δ) :
    spectralProj sᶜ a = 1 - spectralProj s a := by
  have hc := h.continuousOn hΔ
  have h1 : (1 : A) = cfc (fun _ : ℝ ↦ (1 : ℝ)) a := by rw [cfc_const 1 a ha, map_one]
  rw [h1, spectralProj, spectralProj, ← cfc_sub _ _ a continuousOn_const hc]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x ∈ s <;> simp [hx]

/-! ### Perturbation of the spectrum -/

/-- **The spectrum of a self-adjoint element moves by at most the norm of the perturbation.**
Source: arXiv:1105.0675, line 805. -/
theorem exists_mem_spectrum_abs_sub_le (ha : IsSelfAdjoint a) {y : ℝ}
    (hy : y ∈ spectrum ℝ b) : ∃ x ∈ spectrum ℝ a, |y - x| ≤ ‖b - a‖ := by
  have : Nontrivial A := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    rw [spectrum.of_subsingleton] at hy
    exact hy
  by_contra! hcon
  obtain ⟨x₀, hx₀, hmin⟩ := (spectrum.isCompact (𝕜 := ℝ) a).exists_isMinOn
    (ContinuousFunctionalCalculus.spectrum_nonempty a ha) (f := fun x ↦ |y - x|) (by fun_prop)
  set d := |y - x₀|
  have hd : ‖b - a‖ < d := hcon x₀ hx₀
  have hd0 : 0 < d := (norm_nonneg _).trans_lt hd
  have hne : ∀ x ∈ spectrum ℝ a, y - x ≠ 0 := fun x hx h0 ↦ by
    have h1 : d ≤ |y - x| := hmin hx
    rw [h0, abs_zero] at h1
    linarith
  have hsub : ContinuousOn (fun x : ℝ ↦ y - x) (spectrum ℝ a) :=
    continuousOn_const.sub (continuousOn_id' _)
  have hc : ContinuousOn (fun x : ℝ ↦ (y - x)⁻¹) (spectrum ℝ a) :=
    ContinuousOn.inv₀ hsub hne
  set g := cfc (fun x : ℝ ↦ (y - x)⁻¹) a
  have hcfc : cfc (fun x : ℝ ↦ y - x) a = algebraMap ℝ A y - a := by
    rw [cfc_sub _ _ a continuousOn_const (continuousOn_id' _), cfc_const y a, cfc_id' ℝ a]
  have hg : (algebraMap ℝ A y - a) * g = 1 := by
    rw [← hcfc, ← cfc_mul _ _ a hsub hc, ← cfc_one ℝ a]
    exact cfc_congr fun x hx ↦ mul_inv_cancel₀ (hne x hx)
  have hg' : g * (algebraMap ℝ A y - a) = 1 := by
    rw [← hcfc, ← cfc_mul _ _ a hc hsub, ← cfc_one ℝ a]
    exact cfc_congr fun x hx ↦ inv_mul_cancel₀ (hne x hx)
  have hgn : ‖g‖ ≤ d⁻¹ := norm_cfc_le (by positivity) fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_inv]
    exact inv_anti₀ hd0 (hmin hx)
  have hlt : ‖g * (b - a)‖ < 1 := by
    refine (norm_mul_le _ _).trans_lt ?_
    calc ‖g‖ * ‖b - a‖ ≤ d⁻¹ * ‖b - a‖ := by gcongr
      _ < d⁻¹ * d := by gcongr
      _ = 1 := inv_mul_cancel₀ hd0.ne'
  have h1 : IsUnit (algebraMap ℝ A y - b) := by
    have h2 : algebraMap ℝ A y - b = (algebraMap ℝ A y - a) * (1 - g * (b - a)) := by
      rw [mul_sub, ← mul_assoc, hg]
      noncomm_ring
    rw [h2]
    exact IsUnit.mul ⟨⟨_, g, hg, hg'⟩, rfl⟩ (isUnit_one_sub_of_norm_lt_one hlt)
  exact (spectrum.notMem_iff.mpr h1) hy

section Perturbed

variable (ha : IsSelfAdjoint a) (h : HasSpectralGap a s Δ)
include ha h

/-- The dichotomy for the spectrum of `b`: a point of it is within `‖b - a‖` of `σ(a) ∩ s`, or
within `‖b - a‖` of `σ(a) \ s` and at least `Δ - ‖b - a‖` away from `σ(a) ∩ s`. -/
theorem HasSpectralGap.dichotomy {y : ℝ} (hy : y ∈ spectrum ℝ b) :
    (∃ x ∈ spectrum ℝ a ∩ s, |y - x| ≤ ‖b - a‖) ∨
      (∃ x ∈ spectrum ℝ a \ s, |y - x| ≤ ‖b - a‖) ∧
        ∀ x ∈ spectrum ℝ a ∩ s, Δ - ‖b - a‖ ≤ |y - x| := by
  obtain ⟨x, hx, hxy⟩ := exists_mem_spectrum_abs_sub_le ha hy
  by_cases hs : x ∈ s
  · exact .inl ⟨x, ⟨hx, hs⟩, hxy⟩
  · refine .inr ⟨⟨x, ⟨hx, hs⟩, hxy⟩, fun z hz ↦ ?_⟩
    have h1 := h z hz x ⟨hx, hs⟩
    have h2 := abs_sub_le z y x
    rw [abs_sub_comm z y] at h2
    linarith

theorem HasSpectralGap.exists_of_mem_near {δ y : ℝ} (hδ : δ + ‖b - a‖ ≤ Δ)
    (hy : y ∈ spectrum ℝ b ∩ nearSpectrum a s δ) :
    ∃ x ∈ spectrum ℝ a ∩ s, |y - x| ≤ ‖b - a‖ := by
  refine (h.dichotomy ha hy.1).resolve_right fun h1 ↦ ?_
  obtain ⟨x, hx, hxy⟩ := mem_nearSpectrum.mp hy.2
  linarith [h1.2 x hx]

theorem HasSpectralGap.exists_of_notMem_near {δ y : ℝ} (hδ : ‖b - a‖ < δ)
    (hy : y ∈ spectrum ℝ b \ nearSpectrum a s δ) :
    (∃ x ∈ spectrum ℝ a \ s, |y - x| ≤ ‖b - a‖) ∧
      ∀ x ∈ spectrum ℝ a ∩ s, Δ - ‖b - a‖ ≤ |y - x| := by
  refine (h.dichotomy ha hy.1).resolve_left fun ⟨x, hx, hxy⟩ ↦ hy.2 ?_
  exact mem_nearSpectrum.mpr ⟨x, hx, hxy.trans_lt hδ⟩

/-- **The gap does not close**: if the spectrum of `a` in `s` is separated by `Δ` from the rest,
then the spectrum of `b` near it is separated from the rest by `Δ - 2 ‖b - a‖`. Source:
arXiv:1105.0675, lines 795–808. -/
theorem HasSpectralGap.of_norm_sub_le {δ : ℝ} (hδ : ‖b - a‖ < δ) (hδ' : δ + ‖b - a‖ ≤ Δ) :
    HasSpectralGap b (nearSpectrum a s δ) (Δ - 2 * ‖b - a‖) := by
  intro x hx y hy
  obtain ⟨x', hx', hxx'⟩ := h.exists_of_mem_near ha hδ' hx
  have h1 := (h.exists_of_notMem_near ha hδ hy).2 x' hx'
  have h2 := abs_sub_le y x x'
  rw [abs_sub_comm y x] at h2
  linarith

end Perturbed

/-! ### Identification of the perturbed spectral projection -/

private theorem spectralProj_mul_of_commute (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : HasSpectralGap a s Δ) (hΔ : 0 < Δ) (hc : Commute (spectralProj s a) b) {t : Set ℝ}
    {c : ℝ} (hcb : ContinuousOn (t.indicator fun _ ↦ (1 : ℝ)) (spectrum ℝ b))
    (ht : ∀ y : ℝ, (∃ x ∈ spectrum ℝ a ∩ s, |y - x| ≤ ‖b - a‖) →
      t.indicator (fun _ ↦ (1 : ℝ)) y = c) :
    spectralProj t b * spectralProj s a = c • spectralProj s a := by
  classical
  set p := spectralProj s a with hp
  have hps := isStarProjection_spectralProj h hΔ
  have hpp : p * p = p := hps.isIdempotentElem
  have hpa : p * a = a * p := (commute_spectralProj s a).eq
  rcases (spectrum ℝ a ∩ s).eq_empty_or_nonempty with hem | ⟨μ, hμ⟩
  · have h0 : p = 0 := by
      rw [hp, spectralProj, ← cfc_zero ℝ a]
      refine cfc_congr fun x hx ↦ indicator_of_notMem (fun hxs ↦ ?_) _
      exact (Set.ext_iff.mp hem x).mp ⟨hx, hxs⟩
    rw [h0, mul_zero, smul_zero]
  -- the operators that agree with `a` and `b` on `p` and equal `μ` on `1 - p`
  set a' := cfc (fun x ↦ if x ∈ s then x else μ) a with ha'
  have hcont : ContinuousOn (fun x ↦ if x ∈ s then x else μ) (spectrum ℝ a) :=
    continuousOn_indicator_of_gap hΔ h _ _ continuousOn_id continuousOn_const
  have hsa' : IsSelfAdjoint a' := cfc_predicate _ a
  have hind := h.continuousOn hΔ
  have hm1 : ContinuousOn (fun x ↦ x * s.indicator (fun _ ↦ (1 : ℝ)) x) (spectrum ℝ a) :=
    (continuousOn_id' _).mul hind
  have hm2 : ContinuousOn (fun x ↦ μ * sᶜ.indicator (fun _ ↦ (1 : ℝ)) x) (spectrum ℝ a) :=
    continuousOn_const.mul (h.compl.continuousOn hΔ)
  have ha'eq : a' = a * p + μ • (1 - p) := by
    rw [hp, ← spectralProj_compl ha h hΔ, ha', spectralProj, spectralProj]
    nth_rw 2 [← cfc_id' ℝ a]
    rw [← cfc_mul _ _ a (continuousOn_id' _) hind, ← cfc_const_mul μ _ a (h.compl.continuousOn hΔ),
      ← cfc_add a _ _ hm1 hm2]
    refine cfc_congr fun x _ ↦ ?_
    by_cases hx : x ∈ s <;> simp [hx]
  set b' := b * p + μ • (1 - p) with hb'
  have hsb' : IsSelfAdjoint b' := by
    rw [IsSelfAdjoint, hb', star_add, star_mul, star_smul, star_sub, star_one,
      hps.isSelfAdjoint.star_eq, hb.star_eq, hc.eq, star_trivial]
  have hnorm : ‖b' - a'‖ ≤ ‖b - a‖ := by
    have h1 : b' - a' = (b - a) * p := by
      rw [ha'eq, hb']
      noncomm_ring
    rw [h1]
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) hps.norm_le
  have hspec : ∀ y ∈ spectrum ℝ b', ∃ x ∈ spectrum ℝ a ∩ s, |y - x| ≤ ‖b - a‖ := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := exists_mem_spectrum_abs_sub_le hsa' hy
    rw [ha', cfc_map_spectrum _ a ha hcont] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨_, ?_, hxy.trans hnorm⟩
    by_cases hzs : z ∈ s
    · simp only [hzs, ite_true]
      exact ⟨hz, hzs⟩
    · simp only [hzs, ite_false]
      exact hμ
  have hcb' : ContinuousOn (t.indicator fun _ ↦ (1 : ℝ)) (spectrum ℝ b') :=
    (continuousOn_const (c := c)).congr fun y hy ↦ ht y (hspec y hy)
  have hint : p * b = b' * p := by
    rw [hb', add_mul, smul_mul_assoc, sub_mul, one_mul, mul_assoc, hpp, sub_self, smul_zero,
      add_zero, hc.eq]
  have h1 := semiconjBy_cfc hb hsb' hint _ hcb hcb'
  have h2 : cfc (t.indicator fun _ ↦ (1 : ℝ)) b' = algebraMap ℝ A c := by
    rw [← cfc_const c b' hsb']
    exact cfc_congr fun y hy ↦ ht y (hspec y hy)
  have h3 : Commute (spectralProj t b) p := Commute.cfc_real hc.symm _
  rw [h3.eq, spectralProj, h1, h2, ← Algebra.smul_def]

/-- **Identification of the perturbed spectral projection.** If `b` is within less than `Δ / 2`
of `a` and commutes with the spectral projection `p` of `a`, then `p` is the spectral projection
of `b` for the part of its spectrum within `δ` of `σ(a) ∩ s`. The two parts of the spectrum of
`a` may be in any position. -/
theorem spectralProj_eq_of_commute (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : HasSpectralGap a s Δ) (hc : Commute (spectralProj s a) b) {δ : ℝ}
    (hδ : ‖b - a‖ < δ) (hδ' : δ + ‖b - a‖ ≤ Δ) :
    spectralProj (nearSpectrum a s δ) b = spectralProj s a := by
  have hn := norm_nonneg (b - a)
  have hΔ : 0 < Δ := by linarith
  have hcb := (h.of_norm_sub_le ha hδ hδ').continuousOn (by linarith)
  have h1 := spectralProj_mul_of_commute ha hb h hΔ hc (c := 1) hcb fun y ⟨x, hx, hxy⟩ ↦
    indicator_of_mem (mem_nearSpectrum.mpr ⟨x, hx, hxy.trans_lt hδ⟩) _
  have hc' : Commute (spectralProj sᶜ a) b := by
    rw [spectralProj_compl ha h hΔ]
    exact (Commute.one_left b).sub_left hc
  have h2 := spectralProj_mul_of_commute ha hb h.compl hΔ hc' (c := 0) hcb
    fun y ⟨x, hx, hxy⟩ ↦ indicator_of_notMem (fun hy ↦ ?_) _
  · rw [spectralProj_compl ha h hΔ, zero_smul, mul_sub, mul_one, sub_eq_zero] at h2
    rw [h2, h1, one_smul]
  · obtain ⟨z, hz, hyz⟩ := mem_nearSpectrum.mp hy
    have h3 := h z hz x ⟨hx.1, hx.2⟩
    have h4 := abs_sub_le z y x
    rw [abs_sub_comm z y] at h4
    linarith

/-- The spectral projection of a unitary conjugate. -/
theorem spectralProj_conj (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) {u v : A}
    (huv : u * v = 1) (h : u * a = b * u) (hs : HasSpectralGap a s Δ)
    (ht : HasSpectralGap b s Δ) (hΔ : 0 < Δ) :
    u * spectralProj s a * v = spectralProj s b := by
  rw [spectralProj, semiconjBy_cfc ha hb h _ (hs.continuousOn hΔ)
    (ht.continuousOn hΔ), mul_assoc, huv, mul_one, spectralProj]

/-! ### The Davis–Kahan bound -/

/-- **Sylvester's equation with one spectrum in a ball and the other outside.** Let
`‖(a - c) e‖ ≤ r`, let `g` invert `b - c` on `f` with `‖g‖ ≤ 1 / R`, `r < R`, and let
`x = x f` with `a x = a e x`. Then `(R - r) ‖x‖ ≤ ‖a x - x b‖`. Source: arXiv:1105.0675, lines
826–837 (Theorem VII.2.11 of Bhatia's book, there for an annulus). -/
theorem mul_norm_le_norm_sylvester {c e f g : A} {r R : ℝ} (hR : 0 < R)
    (he : ‖(a - c) * e‖ ≤ r) (hex : e * x = x) (hfx : x * f = x) (hg : (b - c) * g = f)
    (hgn : ‖g‖ ≤ R⁻¹) (hcc : Commute c x) : (R - r) * ‖x‖ ≤ ‖a * x - x * b‖ := by
  have h1 : x = ((a - c) * e * x - (a * x - x * b)) * g := by
    calc x = x * ((b - c) * g) := by rw [hg, hfx]
      _ = (x * b - x * c) * g := by rw [← mul_assoc, mul_sub]
      _ = ((a - c) * (e * x) - (a * x - x * b)) * g := by
        rw [hex, sub_mul a c x, hcc.eq]
        congr 1
        abel
      _ = _ := by rw [mul_assoc (a - c) e x]
  have h2 : ‖x‖ ≤ (r * ‖x‖ + ‖a * x - x * b‖) * R⁻¹ := by
    calc ‖x‖ = ‖((a - c) * e * x - (a * x - x * b)) * g‖ := by rw [← h1]
      _ ≤ ‖(a - c) * e * x - (a * x - x * b)‖ * ‖g‖ := norm_mul_le _ _
      _ ≤ (r * ‖x‖ + ‖a * x - x * b‖) * R⁻¹ := by
        have h3 : ‖(a - c) * e * x‖ ≤ r * ‖x‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg x))
        have h4 := (norm_sub_le ((a - c) * e * x) (a * x - x * b)).trans
          (add_le_add h3 le_rfl)
        exact mul_le_mul h4 hgn (norm_nonneg _) ((norm_nonneg _).trans h4)
  rw [← div_eq_mul_inv, le_div_iff₀ hR] at h2
  linarith

/-- The configuration of the spectrum of `a` in which the Sylvester equation has the constant one:
one of the two parts, in `s` or outside, lies in a closed ball of some radius `r`, and the other
outside the open ball of radius `r + Δ` with the same center. For the part of the spectrum in an
interval, or below a gap, this is the case whenever `ManyBody.HasSpectralGap` is
(`ManyBody.HasSpectralGap.isBallSeparated_of_ordConnected`). -/
def IsBallSeparated (a : A) (s : Set ℝ) (Δ : ℝ) : Prop :=
  ∃ c r : ℝ, 0 ≤ r ∧
    (((∀ x ∈ spectrum ℝ a ∩ s, |x - c| ≤ r) ∧ ∀ x ∈ spectrum ℝ a \ s, r + Δ ≤ |x - c|) ∨
      ((∀ x ∈ spectrum ℝ a \ s, |x - c| ≤ r) ∧ ∀ x ∈ spectrum ℝ a ∩ s, r + Δ ≤ |x - c|))

theorem IsBallSeparated.compl (h : IsBallSeparated a s Δ) : IsBallSeparated a sᶜ Δ := by
  obtain ⟨c, r, hr, h1 | h1⟩ := h
  · exact ⟨c, r, hr, .inr ⟨by rw [sdiff_compl]; exact h1.1, h1.2⟩⟩
  · exact ⟨c, r, hr, .inl ⟨h1.1, by rw [sdiff_compl]; exact h1.2⟩⟩

theorem IsBallSeparated.hasSpectralGap (h : IsBallSeparated a s Δ) : HasSpectralGap a s Δ := by
  obtain ⟨c, r, -, h1 | h1⟩ := h <;> intro x hx y hy
  · have h2 := h1.1 x hx
    have h3 := h1.2 y hy
    have h4 := abs_sub_le y x c
    rw [abs_sub_comm y x] at h4
    linarith
  · have h2 := h1.1 y hy
    have h3 := h1.2 x hx
    have h4 := abs_sub_le x y c
    linarith

/-- The part of the spectrum in an interval, bounded or not, is separated from the rest by a
ball. This is the situation of the source, arXiv:1105.0675, line 773. -/
theorem HasSpectralGap.isBallSeparated_of_ordConnected (h : HasSpectralGap a s Δ)
    (hs : s.OrdConnected) : IsBallSeparated a s Δ := by
  have hcpt : IsCompact (spectrum ℝ a) := spectrum.isCompact (𝕜 := ℝ) a
  rcases (spectrum ℝ a ∩ s).eq_empty_or_nonempty with hem | hne
  · obtain ⟨M, hM⟩ := hcpt.bddAbove
    refine ⟨M + Δ, 0, le_rfl, .inl ⟨by simp [hem], fun x hx ↦ ?_⟩⟩
    have h1 : x ≤ M := hM hx.1
    rw [abs_sub_comm, zero_add]
    exact (by linarith : Δ ≤ M + Δ - x).trans (le_abs_self _)
  have hbb : BddBelow (spectrum ℝ a ∩ s) := hcpt.bddBelow.mono inter_subset_left
  have hba : BddAbove (spectrum ℝ a ∩ s) := hcpt.bddAbove.mono inter_subset_left
  set lo := sInf (spectrum ℝ a ∩ s)
  set hi := sSup (spectrum ℝ a ∩ s)
  have hle : lo ≤ hi := csInf_le_csSup hne hbb hba
  refine ⟨(lo + hi) / 2, (hi - lo) / 2, by linarith, .inl ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩⟩
  · have h1 : lo ≤ x := csInf_le hbb hx
    have h2 : x ≤ hi := le_csSup hba hx
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hside : (∀ x ∈ spectrum ℝ a ∩ s, y + Δ ≤ x) ∨ ∀ x ∈ spectrum ℝ a ∩ s, x + Δ ≤ y := by
      by_contra! hcon
      obtain ⟨⟨x₁, hx₁, h1⟩, x₂, hx₂, h2⟩ := hcon
      have h3 := h x₁ hx₁ y hy
      have h4 := h x₂ hx₂ y hy
      refine hy.2 (hs.out hx₁.2 hx₂.2 ⟨?_, ?_⟩)
      · by_contra! h5
        rw [abs_of_pos (by linarith)] at h3
        linarith
      · by_contra! h5
        rw [abs_of_neg (by linarith)] at h4
        linarith
    rcases hside with h1 | h1
    · have h2 : y + Δ ≤ lo := le_csInf hne h1
      rw [abs_sub_comm]
      exact (by linarith : (hi - lo) / 2 + Δ ≤ (lo + hi) / 2 - y).trans (le_abs_self _)
    · have h2 : hi ≤ y - Δ := csSup_le hne fun x hx ↦ by linarith [h1 x hx]
      exact (by linarith : (hi - lo) / 2 + Δ ≤ y - (lo + hi) / 2).trans (le_abs_self _)

/-- `a - c` on a spectral part inside a ball. -/
private theorem norm_sub_mul_spectralProj_le (ha : IsSelfAdjoint a) {c r : ℝ} (hr : 0 ≤ r)
    (hc : ContinuousOn (s.indicator fun _ ↦ (1 : ℝ)) (spectrum ℝ a))
    (h : ∀ x ∈ spectrum ℝ a ∩ s, |x - c| ≤ r) :
    ‖(a - algebraMap ℝ A c) * spectralProj s a‖ ≤ r := by
  have hsub : ContinuousOn (fun x : ℝ ↦ x - c) (spectrum ℝ a) :=
    (continuousOn_id' _).sub continuousOn_const
  have h1 : a - algebraMap ℝ A c = cfc (fun x : ℝ ↦ x - c) a := by
    rw [cfc_sub _ _ a (continuousOn_id' _) continuousOn_const, cfc_const c a, cfc_id' ℝ a]
  rw [h1, spectralProj, ← cfc_mul _ _ a hsub hc]
  refine norm_cfc_le hr fun x hx ↦ ?_
  by_cases hxs : x ∈ s
  · simpa [hxs] using h x ⟨hx, hxs⟩
  · simpa [hxs] using hr

/-- The inverse of `a - c` on a spectral part outside a ball. -/
theorem exists_inverse_on_spectralProj (ha : IsSelfAdjoint a) {c R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn (s.indicator fun _ ↦ (1 : ℝ)) (spectrum ℝ a))
    (h : ∀ x ∈ spectrum ℝ a ∩ s, R ≤ |x - c|) :
    ∃ g : A, IsSelfAdjoint g ∧ (a - algebraMap ℝ A c) * g = spectralProj s a ∧
      g * (a - algebraMap ℝ A c) = spectralProj s a ∧ ‖g‖ ≤ R⁻¹ := by
  have hsub : ContinuousOn (fun x : ℝ ↦ x - c) (spectrum ℝ a) :=
    (continuousOn_id' _).sub continuousOn_const
  have h1 : a - algebraMap ℝ A c = cfc (fun x : ℝ ↦ x - c) a := by
    rw [cfc_sub _ _ a (continuousOn_id' _) continuousOn_const, cfc_const c a, cfc_id' ℝ a]
  set k : ℝ → ℝ := fun x ↦ (x - c) / max ((x - c) ^ 2) (R ^ 2)
  have hk : ContinuousOn k (spectrum ℝ a) :=
    hsub.div (ContinuousOn.sup (hsub.pow 2) continuousOn_const) fun x _ ↦
      ((by positivity : 0 < R ^ 2).trans_le (le_max_right _ _)).ne'
  have hkm : ContinuousOn (fun x ↦ k x * s.indicator (fun _ ↦ (1 : ℝ)) x) (spectrum ℝ a) :=
    hk.mul hc
  have hks : ∀ x ∈ spectrum ℝ a ∩ s, k x = (x - c)⁻¹ ∧ x - c ≠ 0 := fun x hx ↦ by
    have h2 := h x hx
    have h3 : x - c ≠ 0 := abs_pos.mp (hR.trans_le h2)
    have h4 : R ^ 2 ≤ (x - c) ^ 2 := by
      rw [← sq_abs (x - c)]
      gcongr
    refine ⟨?_, h3⟩
    simp only [k]
    rw [max_eq_left h4]
    field_simp
  have hmul : ∀ x ∈ spectrum ℝ a, (x - c) * (k x * s.indicator (fun _ ↦ (1 : ℝ)) x) =
      s.indicator (fun _ ↦ (1 : ℝ)) x := fun x hx ↦ by
    by_cases hxs : x ∈ s
    · obtain ⟨h5, h6⟩ := hks x ⟨hx, hxs⟩
      rw [h5, ← mul_assoc, mul_inv_cancel₀ h6, one_mul]
    · simp [hxs]
  refine ⟨cfc (fun x ↦ k x * s.indicator (fun _ ↦ (1 : ℝ)) x) a, cfc_predicate _ a, ?_, ?_, ?_⟩
  · rw [h1, ← cfc_mul _ _ a hsub hkm]
    exact cfc_congr hmul
  · rw [h1, ← cfc_mul _ _ a hkm hsub]
    exact cfc_congr fun x hx ↦ (mul_comm _ _).trans (hmul x hx)
  · refine norm_cfc_le (by positivity) fun x hx ↦ ?_
    by_cases hxs : x ∈ s
    · rw [indicator_of_mem hxs, mul_one, (hks x ⟨hx, hxs⟩).1, Real.norm_eq_abs, abs_inv]
      exact inv_anti₀ hR (h x ⟨hx, hxs⟩)
    · rw [indicator_of_notMem hxs, mul_zero, norm_zero]
      positivity

/-- One corner of the difference of two spectral projections. -/
private theorem norm_corner_le (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) {t : Set ℝ}
    {Δ' c r R : ℝ} (hs : HasSpectralGap a s Δ) (ht : HasSpectralGap b t Δ') (hΔ : 0 < Δ)
    (hΔ' : 0 < Δ') (hr : 0 ≤ r) (hrR : r < R) (h1 : ∀ x ∈ spectrum ℝ a ∩ s, |x - c| ≤ r)
    (h2 : ∀ x ∈ spectrum ℝ b \ t, R ≤ |x - c|) :
    ‖spectralProj s a * (1 - spectralProj t b)‖ ≤ ‖b - a‖ / (R - r) := by
  have hp := isStarProjection_spectralProj hs hΔ
  have hq := isStarProjection_spectralProj ht hΔ'
  have hR : 0 < R := hr.trans_lt hrR
  obtain ⟨g, -, hg, -, hgn⟩ := exists_inverse_on_spectralProj hb hR
    (ht.compl.continuousOn hΔ') h2
  rw [spectralProj_compl hb ht hΔ'] at hg
  set p := spectralProj s a with hpdef
  set q := spectralProj t b with hqdef
  have hpa : p * a = a * p := (commute_spectralProj s a).eq
  have hqb : q * b = b * q := (commute_spectralProj t b).eq
  have h3 := mul_norm_le_norm_sylvester (x := p * (1 - q)) hR
    (norm_sub_mul_spectralProj_le ha hr (hs.continuousOn hΔ) h1)
    (by rw [← hpdef, ← mul_assoc, hp.isIdempotentElem.eq])
    (by rw [mul_assoc, hq.one_sub.isIdempotentElem.eq]) hg hgn (Algebra.commutes c _)
  have h4 : a * (p * (1 - q)) - p * (1 - q) * b = p * (a - b) * (1 - q) := by
    have h5 : (1 - q) * b = b * (1 - q) := by rw [sub_mul, mul_sub, hqb, one_mul, mul_one]
    rw [mul_assoc p (1 - q) b, h5, ← mul_assoc, ← hpa]
    noncomm_ring
  have h5 : ‖p * (a - b) * (1 - q)‖ ≤ ‖b - a‖ := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) hq.one_sub.norm_le).trans ?_
    refine (norm_mul_le _ _).trans ?_
    rw [norm_sub_rev a b]
    exact mul_le_of_le_one_left (norm_nonneg _) hp.norm_le
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact (h3.trans_eq (by rw [h4])).trans h5

/-- **The difference of two projections** has the norm of the larger of its two corners. -/
theorem norm_sub_eq_max {p q : A} (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ‖p - q‖ = max ‖p * (1 - q)‖ ‖q * (1 - p)‖ := by
  have h1 : p - q = p * (1 - q) - (1 - p) * q := by noncomm_ring
  have h2 : IsStarOrtho (p * (1 - q)) ((1 - p) * q) := by
    constructor
    · rw [star_mul, hq.isSelfAdjoint.star_eq, hp.one_sub.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (1 - q), hq.one_sub_mul_self, zero_mul, mul_zero]
    · rw [star_mul, hq.isSelfAdjoint.star_eq, hp.one_sub.isSelfAdjoint.star_eq, mul_assoc,
        ← mul_assoc (1 - p), hp.one_sub_mul_self, zero_mul, mul_zero]
  rw [h1, h2.norm_sub, ← norm_star ((1 - p) * q), star_mul, hq.isSelfAdjoint.star_eq,
    hp.one_sub.isSelfAdjoint.star_eq]

/-- **The Davis–Kahan bound for a separated part of the spectrum.** Let the part of the spectrum
of `a` in `s` and the rest be separated by `Δ`, one of them inside a ball and the other outside
the concentric ball of radius larger by `Δ`. If `‖b - a‖ < Δ / 2`, then the spectral projection of
`b` for the part of its spectrum within `δ` of `σ(a) ∩ s` satisfies
`‖χ(b) - χ_s(a)‖ ≤ ‖b - a‖ / (Δ - ‖b - a‖)`. Source: arXiv:1105.0675, `lemma:per1`, line 801,
with the weaker bound `2 ‖b - a‖ / Δ` and in finite dimension. -/
theorem norm_spectralProj_sub_le (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : IsBallSeparated a s Δ) {δ : ℝ} (hδ : ‖b - a‖ < δ) (hδ' : δ + ‖b - a‖ ≤ Δ) :
    ‖spectralProj (nearSpectrum a s δ) b - spectralProj s a‖ ≤ ‖b - a‖ / (Δ - ‖b - a‖) := by
  have hn := norm_nonneg (b - a)
  have hΔ : 0 < Δ := by linarith
  have hs := h.hasSpectralGap
  have ht := hs.of_norm_sub_le ha hδ hδ'
  have hΔ' : 0 < Δ - 2 * ‖b - a‖ := by linarith
  have hin : ∀ y ∈ spectrum ℝ b ∩ nearSpectrum a s δ, ∃ x ∈ spectrum ℝ a ∩ s,
      |y - x| ≤ ‖b - a‖ := fun y hy ↦ hs.exists_of_mem_near ha hδ' hy
  have hout : ∀ y ∈ spectrum ℝ b \ nearSpectrum a s δ, ∃ x ∈ spectrum ℝ a \ s,
      |y - x| ≤ ‖b - a‖ := fun y hy ↦ (hs.exists_of_notMem_near ha hδ hy).1
  have hp := isStarProjection_spectralProj hs hΔ
  have hq := isStarProjection_spectralProj ht hΔ'
  have hpc := spectralProj_compl ha hs hΔ
  have hqc := spectralProj_compl hb ht hΔ'
  rw [norm_sub_eq_max hq hp]
  have hclose : ∀ {x y c r : ℝ}, |y - x| ≤ ‖b - a‖ → |x - c| ≤ r → |y - c| ≤ r + ‖b - a‖ :=
    fun {x y c r} h1 h2 ↦ by linarith [abs_sub_le y x c]
  have hfar : ∀ {x y c r : ℝ}, |y - x| ≤ ‖b - a‖ → r ≤ |x - c| → r - ‖b - a‖ ≤ |y - c| :=
    fun {x y c r} h1 h2 ↦ by
      have := abs_sub_le x y c
      rw [abs_sub_comm x y] at this
      linarith
  obtain ⟨c, r, hr, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · refine max_le ?_ ?_
    · refine (norm_corner_le (c := c) (r := r + ‖b - a‖) (R := r + Δ) hb ha ht hs hΔ' hΔ
        (by linarith) (by linarith) (fun y hy ↦ ?_) h2).trans_eq ?_
      · obtain ⟨x, hx, hxy⟩ := hin y hy
        exact hclose hxy (h1 x hx)
      · rw [norm_sub_rev]
        congr 1
        ring
    · refine (norm_corner_le (c := c) (r := r) (R := r + Δ - ‖b - a‖) ha hb hs ht hΔ hΔ' hr
        (by linarith) h1 fun y hy ↦ ?_).trans_eq ?_
      · obtain ⟨x, hx, hxy⟩ := hout y hy
        exact hfar hxy (h2 x hx)
      · congr 1
        ring
  · refine max_le ?_ ?_
    · have h3 := norm_corner_le (c := c) (r := r) (R := r + Δ - ‖b - a‖) ha hb hs.compl ht.compl
        hΔ hΔ' hr (by linarith) h1 fun y hy ↦ ?_
      · rw [hpc, hqc, sub_sub_cancel] at h3
        rw [← norm_star, star_mul, hq.isSelfAdjoint.star_eq, hp.one_sub.isSelfAdjoint.star_eq]
        refine h3.trans_eq ?_
        congr 1
        ring
      · obtain ⟨x, hx, hxy⟩ := hin y ⟨hy.1, not_not.mp hy.2⟩
        exact hfar hxy (h2 x hx)
    · have h3 := norm_corner_le (c := c) (r := r + ‖b - a‖) (R := r + Δ) hb ha ht.compl hs.compl
        hΔ' hΔ (by linarith) (by linarith) (fun y hy ↦ ?_)
        fun x hx ↦ h2 x ⟨hx.1, not_not.mp hx.2⟩
      · rw [hpc, hqc, sub_sub_cancel] at h3
        rw [← norm_star, star_mul, hp.isSelfAdjoint.star_eq, hq.one_sub.isSelfAdjoint.star_eq]
        refine h3.trans_eq ?_
        rw [norm_sub_rev]
        congr 1
        ring
      · obtain ⟨x, hx, hxy⟩ := hout y hy
        exact hclose hxy (h1 x hx)

/-- The two spectral projections are at distance less than one. -/
theorem norm_spectralProj_sub_lt_one (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : IsBallSeparated a s Δ) {δ : ℝ} (hδ : ‖b - a‖ < δ) (hδ' : δ + ‖b - a‖ ≤ Δ) :
    ‖spectralProj (nearSpectrum a s δ) b - spectralProj s a‖ < 1 := by
  have hn := norm_nonneg (b - a)
  refine (norm_spectralProj_sub_le ha hb h hδ hδ').trans_lt ?_
  rw [div_lt_one (by linarith)]
  linarith

/-- The bound in the form of the source, `‖χ(b) - χ_s(a)‖ ≤ 2 ‖b - a‖ / Δ`. Source:
arXiv:1105.0675, `lemma:per1`, line 801. -/
theorem norm_spectralProj_sub_le_two_mul (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (h : IsBallSeparated a s Δ) (hlt : ‖b - a‖ < Δ / 2) :
    ‖spectralProj (nearSpectrum a s (Δ / 2)) b - spectralProj s a‖ ≤ 2 * ‖b - a‖ / Δ := by
  have hn := norm_nonneg (b - a)
  have hΔ : 0 < Δ := by linarith
  refine (norm_spectralProj_sub_le ha hb h hlt (by linarith)).trans ?_
  rw [div_le_div_iff₀ (by linarith) hΔ]
  nlinarith

end ManyBody
