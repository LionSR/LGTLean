/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandEdge
import LGTLean.Gauge.Lattices.PairWaveTrial

/-!
# A level with a quadratic minimum, from a comparison with a model

Let `M k`, `k ∈ ℝ^D`, be a family of matrices, `D ≥ 2`, and `E k` its lowest eigenvalue. With
`Δ(k) = laplaceWave k = ∑_μ (2 - 2 cos k_μ)`, `waveSlope D = 2 - 2/D`, and `p(k) = wavePenalty k`, a
nonnegative function of fourth order at zero that vanishes if all `cos k_μ` are equal,
`IsQuadraticBand M E w η` says that `0 < w`, `0 ≤ η < 1`,

    (1 - η) w (2 - 2/D) Δ(k) ≤ E k - E 0 ≤ (1 + η) w ((2 - 2/D) Δ(k) + p(k)),

that `E k` is the least eigenvalue, and that it is simple and the other eigenvalues are at least
`E 0 + (1 - η) 2Dw`, wherever `E k` is below this number.

This is proved for a family `M` whose eigenvalues match those of Hermitian matrices `S k` with the
relative error `η` (`MatchesRelative`, `LGTLean/Reduction/BandEdge.lean`), from bounds on `S k`: a
lower bound of its form, one low eigenvalue, and a lower bound `2Dw` of the form on the vectors with
the sum zero.

## Main definitions

* `LGT.IsQuadraticBand`.

## Main results

* `LGT.exists_quadratic_band`: the criterion.
* `LGT.IsQuadraticBand.rest`, `LGT.IsQuadraticBand.simple_of_small`: simplicity near zero.
* `LGT.IsQuadraticBand.upper_quadratic`: the upper bound with `Δ² / (2D)` in place of `p`.
-/

open Matrix Finset ManyBody

noncomputable section

namespace LGT

variable {D : ℕ} {I : Type*} [Fintype I] [DecidableEq I]
  {M : (Fin D → ℂ) → Matrix I I ℂ} {E : (Fin D → ℝ) → ℝ} {w η : ℝ}

/-- **A quadratic band edge at zero momentum.** `E k` is the least eigenvalue of `M k`, it lies
between quadratic bounds with the coefficient `w (2 - 2/D)` and the relative error `η`, and where it
is below `E 0 + (1 - η) 2Dw` it is simple and the other eigenvalues are at least this number. -/
structure IsQuadraticBand (M : (Fin D → ℂ) → Matrix I I ℂ)
    (E : (Fin D → ℝ) → ℝ) (w η : ℝ) : Prop where
  /-- The dimension is at least two. -/
  dim : 2 ≤ D
  /-- The energy unit is positive. -/
  pos : 0 < w
  /-- The relative error is nonnegative. -/
  nonneg : 0 ≤ η
  /-- The relative error is below one. -/
  small : η < 1
  /-- `E k` is an eigenvalue. -/
  mem : ∀ k, (E k : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ)
  /-- `E k` is the least real part of an eigenvalue. -/
  least : ∀ k, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), E k ≤ z.re
  /-- The quadratic lower bound. -/
  lower : ∀ k, (1 - η) * (w * (waveSlope D * laplaceWave k)) ≤ E k - E 0
  /-- The quadratic upper bound, with a term of fourth order. -/
  upper : ∀ k, E k - E 0 ≤ (1 + η) * (w * (waveSlope D * laplaceWave k + wavePenalty k))
  /-- Below `E 0 + (1 - η) 2Dw` the level is simple and separated from the others. -/
  simple : ∀ k, E k - E 0 < (1 - η) * (2 * D * w) →
    IsSimpleBottom (M fun μ ↦ k μ) (E k) (E 0 + (1 - η) * (2 * D * w))

namespace IsQuadraticBand

variable (h : IsQuadraticBand M E w η)
include h

/-- The level has its minimum at zero. -/
theorem minimum (k : Fin D → ℝ) : E 0 ≤ E k := by
  have h1 := sub_pos.mpr h.small
  have h2 := h.pos
  have h3 := zero_lt_one.trans_le (waveSlope_ge h.dim)
  have h4 := laplaceWave_nonneg k
  exact sub_nonneg.mp (le_trans (by positivity) (h.lower k))

/-- The level is above its minimum wherever `Δ(k) > 0`. -/
theorem strict (k : Fin D → ℝ) (hk : 0 < laplaceWave k) : E 0 < E k := by
  have h1 := sub_pos.mpr h.small
  have h2 := h.pos
  have h3 := zero_lt_one.trans_le (waveSlope_ge h.dim)
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (h.lower k))

/-- `E k - E 0 ≤ (1 + η) 2w Δ(k)`, with a constant that does not depend on the dimension. -/
theorem upper_linear (k : Fin D → ℝ) : E k - E 0 ≤ (1 + η) * (w * (2 * laplaceWave k)) :=
  (h.upper k).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (waveSlope_add_penalty_le h.dim k) h.pos.le)
      (add_nonneg zero_le_one h.nonneg))

/-- `E k - E 0 ≤ (1 + η) w ((2 - 2/D) Δ(k) + Δ(k)² / (2D))`. -/
theorem upper_quadratic (k : Fin D → ℝ) :
    E k - E 0 ≤ (1 + η) * (w * (waveSlope D * laplaceWave k + (laplaceWave k) ^ 2 / (2 * D))) :=
  (h.upper k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add_right (wavePenalty_quadratic (by have := h.dim; omega) k) _) h.pos.le)
      (add_nonneg zero_le_one h.nonneg))

/-- Where `(1 + η) Δ(k) < (1 - η) D`, the level is simple and the other eigenvalues are at least
`E 0 + (1 - η) 2Dw`. -/
theorem simple_of_small (k : Fin D → ℝ)
    (hk : (1 + η) * laplaceWave k < (1 - η) * D) :
    IsSimpleBottom (M fun μ ↦ k μ) (E k) (E 0 + (1 - η) * (2 * D * w)) := by
  refine h.simple k ((h.upper_linear k).trans_lt ?_)
  linarith [mul_lt_mul_of_pos_right hk h.pos]

/-- At zero momentum the level is simple and the other eigenvalues are at least `E 0 + (1 - η) 2Dw`.
-/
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

/-- **A quadratic band edge from a model.** Let `D ≥ 2` and `w > 0`, and let the eigenvalues of
`M k` match those of `S k` with the reference energies `m`, `r` and the relative error `η`,
`0 ≤ η < 1`. Suppose that the form of `S k - r` is at least `w (2 - 2/D) Δ(k) ‖v‖²`, and at least
`2Dw ‖v‖²` if `∑_i v_i = 0`, and that `S k` has an eigenvalue of at most
`r + w ((2 - 2/D) Δ(k) + p(k))`. Then `M` has a lowest level `E` with `E 0 = m` and a quadratic band
edge with the constants `w` and `η`. -/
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
