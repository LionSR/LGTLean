/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Normalizing two competing contributions without dividing by the phase masses

Normalize both sums against a finite reference volume. The free rate is below
the reference rate and the wired rate above it, up to additive errors measured
against the full sum. Compare from opposite ends of the interval. At a maximizer
of the full sum the two errors can be absorbed at once. The reverse estimates
are needed only in the interiors of the respective stable regions.
-/

open Filter Topology Set

namespace LGT.PhaseComparison

variable {l c r ε q : ℝ} {D A : ℝ → ℝ}

/-- The two inequalities needed on the entire interval, possibly well into
the metastable regime of either phase. -/
structure Bounds (D A : ℝ → ℝ) (l r ε : ℝ) : Prop where
  diffD : ∀ t ∈ Icc l r, DifferentiableAt ℝ D t
  diffA : ∀ t ∈ Icc l r, DifferentiableAt ℝ A t
  upper : ∀ t ∈ Icc l r, deriv D t ≤ ε * (D t + A t)
  lower : ∀ t ∈ Icc l r, -(ε * (D t + A t)) ≤ deriv A t

private theorem incr {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Icc l r, DifferentiableAt ℝ f t)
    (h' : ∀ t ∈ Icc l r, deriv f t ≤ C)
    (hlr : l ≤ r) : f r - f l ≤ C * (r - l) := by
  refine (convex_Icc l r).image_sub_le_mul_sub_of_deriv_le
    (fun t ht ↦ (h _ ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (h _ (interior_subset ht)).differentiableWithinAt)
    (fun t ht ↦ h' _ (interior_subset ht)) l ⟨le_rfl, hlr⟩ r ⟨hlr, le_rfl⟩ hlr

private theorem decr {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ t ∈ Icc l r, DifferentiableAt ℝ f t)
    (h' : ∀ t ∈ Icc l r, -C ≤ deriv f t)
    (hlr : l ≤ r) : f l - f r ≤ C * (r - l) := by
  have H := incr (f := -f) (C := C) (fun t ht ↦ (h t ht).neg) (fun t ht ↦ by
    rw [deriv.neg]
    exact neg_le.mp (h' t ht)) hlr
  simpa only [Pi.neg_apply, neg_sub_neg] using H

/-- Two boundary conditions suffice to control the sum on the whole interval. -/
theorem Bounds.total_le (H : Bounds D A l r ε) (hlr : l ≤ r)
    (he : 0 ≤ ε) (hshort : ε * (r - l) ≤ 1 / 2)
    (hD : D l ≤ 2) (hA : A r ≤ q + 1) (hq : 1 ≤ q) :
    ∀ x ∈ Icc l r, D x + A x ≤ 4 * (q + 1) := by
  have hc : ContinuousOn (fun t ↦ D t + A t) (Icc l r) := fun t ht ↦
    ((H.diffD t ht).add (H.diffA t ht)).continuousAt.continuousWithinAt
  obtain ⟨y, hy, hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) hc
  intro x hx
  refine le_trans (hm hx) ?_
  change D y + A y ≤ _
  by_cases h : D y + A y ≤ 0
  · linarith
  have h1 := incr (l := l) (r := y) (C := ε * (D y + A y))
    (fun t ht ↦ H.diffD t ⟨ht.1, ht.2.trans hy.2⟩) (fun t ht ↦ by
      have ht' : t ∈ Icc l r := ⟨ht.1, ht.2.trans hy.2⟩
      exact (H.upper _ ht').trans (mul_le_mul_of_nonneg_left (hm ht') he)) hy.1
  have h2 := decr (l := y) (r := r) (C := ε * (D y + A y))
    (fun t ht ↦ H.diffA t ⟨hy.1.trans ht.1, ht.2⟩) (fun t ht ↦ by
      have ht' : t ∈ Icc l r := ⟨hy.1.trans ht.1, ht.2⟩
      exact (neg_le_neg (mul_le_mul_of_nonneg_left (hm ht') he)).trans (H.lower _ ht')) hy.2
  linarith only [h1, h2, hD, hA, hq,
    mul_le_mul_of_nonneg_right hshort (le_of_not_ge h)]


/-- The unstable-side bound is enough up to each interior point for which
the stable-side reverse estimate has also been obtained. -/
theorem Bounds.left (H : Bounds D A l r ε) (he : 0 ≤ ε) {x : ℝ} (hx : x ∈ Icc l r)
    (htot : ∀ t ∈ Icc l r, D t + A t ≤ 4 * (q + 1))
    (hrev : ∀ t ∈ Icc l x, -(ε * (D t + A t)) ≤ deriv D t) :
    |D x - D l| ≤ ε * (4 * (q + 1)) * (x - l) := by
  have hs : Icc l x ⊆ Icc l r := Icc_subset_Icc le_rfl hx.2
  have hd := fun t ht ↦ H.diffD t (hs ht)
  rw [abs_sub_le_iff]
  exact ⟨incr hd (fun t ht ↦ (H.upper _ (hs ht)).trans
    (mul_le_mul_of_nonneg_left (htot _ (hs ht)) he)) hx.1,
    decr hd (fun t ht ↦ (neg_le_neg (mul_le_mul_of_nonneg_left
      (htot _ (hs ht)) he)).trans (hrev t ht)) hx.1⟩

theorem Bounds.right (H : Bounds D A l r ε) (he : 0 ≤ ε) {x : ℝ} (hx : x ∈ Icc l r)
    (htot : ∀ t ∈ Icc l r, D t + A t ≤ 4 * (q + 1))
    (hrev : ∀ t ∈ Icc x r, deriv A t ≤ ε * (D t + A t)) :
    |A x - A r| ≤ ε * (4 * (q + 1)) * (r - x) := by
  have hs : Icc x r ⊆ Icc l r := Icc_subset_Icc hx.1 le_rfl
  have hd := fun t ht ↦ H.diffA t (hs ht)
  rw [abs_sub_le_iff]
  exact ⟨decr hd (fun t ht ↦ (neg_le_neg (mul_le_mul_of_nonneg_left
    (htot _ (hs ht)) he)).trans (H.lower _ (hs ht))) hx.2,
    incr hd (fun t ht ↦ (hrev _ ht).trans (mul_le_mul_of_nonneg_left
      (htot _ (hs ht)) he)) hx.2⟩

/-- **Two phase weights at the same coupling.** Each finite reference volume
has a smooth normalization. Only pointwise convergence to a function continuous
at the corner is required. The index after which the reverse estimate holds may
depend on the distance to the corner. -/
theorem at_corner {d a : ℕ → ℝ → ℝ} (hl : l < c) (hr : c < r)
    (hq : 1 ≤ q) (he : 0 ≤ ε) (hshort : ε * (r - l) ≤ 1 / 2)
    (hB : ∀ᶠ n in atTop, Bounds (d n) (a n) l r ε ∧ d n l ≤ 2 ∧ a n r ≤ q + 1)
    (hL : ∀ x ∈ Ico l c, ∀ᶠ n in atTop, ∀ t ∈ Icc l x,
      -(ε * (d n t + a n t)) ≤ deriv (d n) t)
    (hR : ∀ x ∈ Ioc c r, ∀ᶠ n in atTop, ∀ t ∈ Icc x r,
      deriv (a n) t ≤ ε * (d n t + a n t))
    (hD : ∀ t ∈ Icc l r, Tendsto (fun n ↦ d n t) atTop (𝓝 (D t)))
    (hA : ∀ t ∈ Icc l r, Tendsto (fun n ↦ a n t) atTop (𝓝 (A t)))
    (hcD : ContinuousAt D c) (hcA : ContinuousAt A c) :
    |D c - D l| ≤ ε * (4 * (q + 1)) * (c - l) ∧
    |A c - A r| ≤ ε * (4 * (q + 1)) * (r - c) := by
  have hlr := hl.le.trans hr.le
  let C := ε * (4 * (q + 1))
  constructor
  · have hlim : Tendsto (fun x ↦ |D x - D l|) (𝓝[<] c) (𝓝 |D c - D l|) :=
      (hcD.sub continuousAt_const).abs.continuousWithinAt
    have hu : Tendsto (fun x ↦ C * (x - l)) (𝓝[<] c) (𝓝 (C * (c - l))) :=
      (continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).continuousWithinAt
    refine le_of_tendsto_of_tendsto hlim hu ?_
    filter_upwards [Ico_mem_nhdsLT hl] with x hx
    have hx' : x ∈ Icc l r := ⟨hx.1, hx.2.le.trans hr.le⟩
    refine le_of_tendsto ((hD x hx').sub (hD l ⟨le_rfl, hlr⟩)).abs ?_
    filter_upwards [hB, hL x hx] with n hn h
    exact hn.1.left he hx' (hn.1.total_le hlr he hshort hn.2.1 hn.2.2 hq) h
  · have hlim : Tendsto (fun x ↦ |A x - A r|) (𝓝[>] c) (𝓝 |A c - A r|) :=
      (hcA.sub continuousAt_const).abs.continuousWithinAt
    have hu : Tendsto (fun x ↦ C * (r - x)) (𝓝[>] c) (𝓝 (C * (r - c))) :=
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)).continuousWithinAt
    refine le_of_tendsto_of_tendsto hlim hu ?_
    filter_upwards [Ioc_mem_nhdsGT hr] with x hx
    have hx' : x ∈ Icc l r := ⟨hl.le.trans hx.1.le, hx.2⟩
    refine le_of_tendsto ((hA x hx').sub (hA r ⟨hlr, le_rfl⟩)).abs ?_
    filter_upwards [hB, hR x hx] with n hn h
    exact hn.1.right he hx' (hn.1.total_le hlr he hshort hn.2.1 hn.2.2 hq) h

end LGT.PhaseComparison
