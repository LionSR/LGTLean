/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandEdge
import LGTLean.Gauge.Lattices.PairWaveTrial

/-!
# A simple quadratic band edge on the infinite momentum torus

Together the lower and upper estimates determine the quadratic
coefficient to relative accuracy η. The upper correction is fourth
order in momentum and zero for equal directional cosines.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
  {M : (Fin D → ℂ) → Matrix I I ℂ} {E : (Fin D → ℝ) → ℝ} {w η : ℝ}

/-- A dispersion relation with a certified global minimum, finite-momentum
bounds and a simple isolated branch on a neighbourhood of zero. -/
structure IsQuadraticBand (M : (Fin D → ℂ) → Matrix I I ℂ)
    (E : (Fin D → ℝ) → ℝ) (w η : ℝ) : Prop where
  dim : 2 ≤ D
  pos : 0 < w
  nonneg : 0 ≤ η
  small : η < 1
  mem : ∀ k, (E k : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ)
  least : ∀ k, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), E k ≤ z.re
  lower : ∀ k, (1 - η) * (w * (waveSlope D * laplaceWave k)) ≤ E k - E 0
  upper : ∀ k, E k - E 0 ≤ (1 + η) * (w * (waveSlope D * laplaceWave k + wavePenalty k))
  simple : ∀ k, E k - E 0 < (1 - η) * (2 * D * w) →
    IsSimpleBottom (M fun μ ↦ k μ) (E k) (E 0 + (1 - η) * (2 * D * w))

namespace IsQuadraticBand

variable (h : IsQuadraticBand M E w η)
include h

theorem minimum (k : Fin D → ℝ) : E 0 ≤ E k := by
  have h1 := sub_pos.mpr h.small
  have h2 := h.pos
  have h3 := zero_lt_one.trans_le (waveSlope_ge h.dim)
  have h4 := laplaceWave_nonneg k
  exact sub_nonneg.mp (le_trans (by positivity) (h.lower k))

theorem strict (k : Fin D → ℝ) (hk : 0 < laplaceWave k) : E 0 < E k := by
  have h1 := sub_pos.mpr h.small
  have h2 := h.pos
  have h3 := zero_lt_one.trans_le (waveSlope_ge h.dim)
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (h.lower k))

/-- A global upper bound independent of D in units of the hopping and Laplacian. -/
theorem upper_linear (k : Fin D → ℝ) : E k - E 0 ≤ (1 + η) * (w * (2 * laplaceWave k)) :=
  (h.upper k).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (waveSlope_add_penalty_le h.dim k) h.pos.le)
      (add_nonneg zero_le_one h.nonneg))

/-- The correction to the leading slope is at most `r²/(2D)` in these units. -/
theorem upper_quadratic (k : Fin D → ℝ) :
    E k - E 0 ≤ (1 + η) * (w * (waveSlope D * laplaceWave k + (laplaceWave k) ^ 2 / (2 * D))) :=
  (h.upper k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (wavePenalty_quadratic (by have := h.dim; omega) k) _) h.pos.le)
      (add_nonneg zero_le_one h.nonneg))

theorem simple_of_small (k : Fin D → ℝ)
    (hk : (1 + η) * laplaceWave k < (1 - η) * D) :
    IsSimpleBottom (M fun μ ↦ k μ) (E k) (E 0 + (1 - η) * (2 * D * w)) := by
  refine h.simple k ((h.upper_linear k).trans_lt ?_)
  linarith [mul_lt_mul_of_pos_right hk h.pos]

/-- The lowest root of the matrix at zero is algebraically simple. -/
theorem rest : IsSimpleBottom (M 0) (E 0) (E 0 + (1 - η) * (2 * D * w)) := by
  have hd : 0 < D := by have := h.dim; omega
  have h1 := h.simple_of_small 0 (by
    rw [laplaceWave_zero, mul_zero]
    exact mul_pos (sub_pos.mpr h.small) (by positivity))
  simp only [Pi.zero_apply, Complex.ofReal_zero] at h1
  exact h1

end IsQuadraticBand

private theorem exists_lowest_of_match {A S : Matrix I I ℂ} {R : ℝ → ℝ → Prop}
    (h : SpectralMatching A S R) {x : ℝ} (hx : (x : ℂ) ∈ spectrum ℂ A) :
    ∃ e : ℝ, (e : ℂ) ∈ spectrum ℂ A ∧ ∀ z ∈ spectrum ℂ A, e ≤ z.re := by
  obtain ⟨E, hE, -⟩ := h.match_roots h.hermitian.charpoly_eq
  obtain ⟨j, -⟩ := (mem_spectrum_of_product_iff hE).mp hx
  obtain ⟨i, -, hi⟩ := univ.exists_min_image E ⟨j, mem_univ _⟩
  refine ⟨_, (mem_spectrum_of_product_iff hE).mpr ⟨i, rfl⟩, fun z hz ↦ ?_⟩
  obtain ⟨l, rfl⟩ := (mem_spectrum_of_product_iff hE).mp hz
  exact hi l (mem_univ _)

/-- **Construct an exact dispersion from a model comparison**. The
hypotheses on the model are just lower and upper Rayleigh estimates
and a separate estimate on the mean-zero subspace. -/
theorem exists_quadratic_band (hD : 2 ≤ D) (hw : 0 < w) (hη : 0 ≤ η) (hη' : η < 1)
    {S : (Fin D → ℝ) → Matrix I I ℂ} {m r δ : ℝ}
    (h : ∀ k : Fin D → ℝ, MatchesRelative (M fun μ ↦ k μ) (S k) m r δ η)
    (hl : ∀ k, ∀ v : I → ℂ, w * (waveSlope D * laplaceWave k) * normSqSum v ≤
      formRe (S k) v - r * normSqSum v)
    (hu : ∀ k, ∃ y : ℝ, (y : ℂ) ∈ spectrum ℂ (S k) ∧ y - r ≤
      w * (waveSlope D * laplaceWave k + wavePenalty k))
    (hg : ∀ k, ∀ v : I → ℂ, ∑ i, v i = 0 →
      2 * D * w * normSqSum v ≤ formRe (S k) v - r * normSqSum v) :
    ∃ E : (Fin D → ℝ) → ℝ, E 0 = m ∧ IsQuadraticBand M E w η := by
  choose y hy hy' using fun k ↦ MatchesRelative.upper (h k) hη (hu k)
  choose E hE hE' using fun k ↦ exists_lowest_of_match (h k) (hy k)
  have h1 (k) : (1 - η) * (w * (waveSlope D * laplaceWave k)) ≤ E k - m := by
    refine MatchesRelative.lower (h k) hη'.le (fun z hz ↦ ?_) (hE k)
    rw [le_sub_iff_add_le]
    exact le_re_spectrum_form (fun v ↦ by rw [add_mul]; linarith [hl k v]) hz
  have h2 (k) : E k - m ≤ (1 + η) * (w * (waveSlope D * laplaceWave k + wavePenalty k)) :=
    (sub_le_sub (hE' k _ (hy k)) (le_refl m)).trans (hy' k)
  have he : E 0 = m := by
    have h3 := h1 0
    have h4 := h2 0
    rw [wavePenalty_eq_zero (by omega) (c := 1) (by simp)] at h4
    rw [laplaceWave_zero] at h3 h4
    linarith
  refine ⟨E, he, hD, hw, hη, hη', hE, hE', he.symm ▸ h1, he.symm ▸ h2, fun k hk ↦ ?_⟩
  rw [he] at hk ⊢
  exact MatchesRelative.simple (h k) hη'.le (fun v hv ↦ by
    rw [add_mul]; linarith [hg k v hv]) (hE k) (by linarith)

end LGT

end
