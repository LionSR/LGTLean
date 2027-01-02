/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochMatrixLimit
import LGTLean.Net.RayleighSeparation

/-!
# A quadratic minimum of the lowest level of a family of matrices

Let `M k` be a family of `Q × Q` matrices, `Q` nonempty, let `c₁, c₂ > 0`, and suppose that for
every real `k` there is a Hermitian matrix `N` with the characteristic polynomial of `M k`, whose
form is at least `(r + c₁ w(k)) ‖v‖² + c₁ ∑_{i,j} |v_i - v_j|²`, and whose mean value in the
constant vector is at most `r + c₂ w(k)`. Here `w(k) = momentumWeight k = ∑_μ (1 - cos k_μ)`. Then
the least eigenvalue `E k` of `M k` satisfies `E 0 = r` and

    c₁ w(k) ≤ E k - E 0 ≤ c₂ w(k),

and for `2 c₂ w(k) ≤ |Q| c₁` it is simple and at a distance of at least `|Q| c₁` from the other
eigenvalues. The separation comes from the sum of the squared differences, which is `2 |Q| ‖v‖²` on
the vectors with the sum zero.

## Main definitions

* `LGT.momentumWeight`, `LGT.HasQuadraticMinimum`.

## Main results

* `LGT.exists_quadraticMinimum`.
-/

open Filter Matrix Topology

noncomputable section

namespace LGT

variable {D : ℕ} {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The function `∑_μ (1 - cos k_μ)`, half the symbol of the nearest-neighbour Laplacian on `ℤ^D`.
-/
def momentumWeight (k : Fin D → ℝ) : ℝ := ∑ μ, (1 - Real.cos (k μ))

@[simp]
theorem momentumWeight_zero : momentumWeight (0 : Fin D → ℝ) = 0 := by
  simp [momentumWeight]

theorem momentumWeight_nonneg (k : Fin D → ℝ) : 0 ≤ momentumWeight k :=
  Finset.sum_nonneg fun _ _ ↦ sub_nonneg.2 (Real.cos_le_one _)

theorem continuous_momentumWeight : Continuous (momentumWeight (D := D)) := by
  unfold momentumWeight
  fun_prop

/-- The function `∑_μ (1 - cos k_μ)` vanishes exactly if every component of `k` is a multiple of
`2π`. -/
theorem momentumWeight_eq_zero_iff (k : Fin D → ℝ) :
    momentumWeight k = 0 ↔ ∀ μ, ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = k μ := by
  rw [momentumWeight, Finset.sum_eq_zero_iff_of_nonneg
    (fun μ _ ↦ sub_nonneg.2 (Real.cos_le_one _))]
  simp only [Finset.mem_univ, forall_const, sub_eq_zero]
  exact forall_congr' fun μ ↦ eq_comm.trans (Real.cos_eq_one_iff (k μ))

/-- The number `E k` is the least eigenvalue of `M k`, all eigenvalues of `M k` are real for real
`k`, and `c₁ w(k) ≤ E k - E 0 ≤ c₂ w(k)` with `w(k) = ∑_μ (1 - cos k_μ)`. Where
`2 c₂ w(k) ≤ |Q| c₁`, the level `E k` is simple and the other eigenvalues are at least
`E k + |Q| c₁`. -/
structure HasQuadraticMinimum (M : (Fin D → ℂ) → Matrix Q Q ℂ)
    (E : (Fin D → ℝ) → ℝ) (c₁ c₂ : ℝ) : Prop where
  /-- The lower constant is positive. -/
  lower_pos : 0 < c₁
  /-- The upper constant is positive. -/
  upper_pos : 0 < c₂
  /-- `E k` is an eigenvalue. -/
  mem (k : Fin D → ℝ) : (E k : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ)
  /-- All eigenvalues are real and at least `E k`. -/
  least (k : Fin D → ℝ) : ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧ E k ≤ z.re
  /-- The quadratic lower bound. -/
  lower (k : Fin D → ℝ) : c₁ * momentumWeight k ≤ E k - E 0
  /-- The quadratic upper bound. -/
  upper (k : Fin D → ℝ) : E k - E 0 ≤ c₂ * momentumWeight k
  /-- Near zero momentum the least eigenvalue is simple and separated from the others by `|Q| c₁`.
  -/
  isolated (k : Fin D → ℝ) : 2 * c₂ * momentumWeight k ≤ Fintype.card Q * c₁ →
    Polynomial.rootMultiplicity (E k : ℂ) (M fun μ ↦ k μ).charpoly = 1 ∧
      ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z ≠ E k → E k + Fintype.card Q * c₁ ≤ z.re

variable {M : (Fin D → ℂ) → Matrix Q Q ℂ} {E : (Fin D → ℝ) → ℝ} {c₁ c₂ r : ℝ}

theorem HasQuadraticMinimum.min (h : HasQuadraticMinimum M E c₁ c₂) (k : Fin D → ℝ) :
    E 0 ≤ E k :=
  sub_nonneg.1 ((mul_nonneg h.lower_pos.le (momentumWeight_nonneg k)).trans (h.lower k))

/-- The level takes its minimum only at the momenta in `2π ℤ^D`. -/
theorem HasQuadraticMinimum.eq_iff (h : HasQuadraticMinimum M E c₁ c₂) (k : Fin D → ℝ) :
    E k = E 0 ↔ ∀ μ, ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = k μ := by
  rw [← momentumWeight_eq_zero_iff]
  constructor
  · intro he
    have hl := h.lower k
    rw [he, sub_self] at hl
    exact le_antisymm (nonpos_of_mul_nonpos_right hl h.lower_pos) (momentumWeight_nonneg k)
  · intro hk
    have hu := h.upper k
    rw [hk, mul_zero] at hu
    exact le_antisymm (sub_nonpos.1 hu) (h.min k)

/-- In dimension at least one the level is higher at the momentum `(π, …, π)` than at zero. -/
theorem HasQuadraticMinimum.nonconstant [Nonempty (Fin D)] (h : HasQuadraticMinimum M E c₁ c₂) :
    E 0 < E (fun _ ↦ Real.pi) := by
  have he : 0 < momentumWeight (fun _ : Fin D ↦ Real.pi) := by
    exact Finset.sum_pos (fun _ _ ↦ by norm_num) Finset.univ_nonempty
  exact sub_pos.1 ((mul_pos h.lower_pos he).trans_le (h.lower _))

/-- The bounds imply that the level is continuous at zero momentum. -/
theorem HasQuadraticMinimum.continuousAt_zero (h : HasQuadraticMinimum M E c₁ c₂) :
    ContinuousAt E 0 := by
  have hu : Continuous fun k : Fin D → ℝ ↦ E 0 + c₂ * momentumWeight k :=
    continuous_const.add (continuous_const.mul continuous_momentumWeight)
  have ht := hu.tendsto 0
  rw [momentumWeight_zero, mul_zero, add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht h.min
    fun k ↦ by linarith only [h.upper k]

/-- **A quadratic minimum from bounds of the forms.** Suppose that for every real `k` some Hermitian
matrix `N` has the characteristic polynomial of `M k` and satisfies `HasRayleighBounds N (r + c₁
w(k)) (r + c₂ w(k)) c₁`. Then the least eigenvalue of `M k` has a quadratic minimum with the value
`r` at zero. The matrices `N` may depend on `k` in any way. -/
theorem exists_quadraticMinimum [Nonempty Q] (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (h : ∀ k : Fin D → ℝ, ∃ N : Matrix Q Q ℂ, N.IsHermitian ∧
      N.charpoly = (M fun μ ↦ k μ).charpoly ∧ HasRayleighBounds N
        (r + c₁ * momentumWeight k) (r + c₂ * momentumWeight k) c₁) :
    ∃ E, E 0 = r ∧ HasQuadraticMinimum M E c₁ c₂ := by
  classical
  have H : ∀ k : Fin D → ℝ, ∃ e : ℝ, (e : ℂ) ∈ spectrum ℂ (M fun μ ↦ k μ) ∧
      (∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧ e ≤ z.re) ∧
      r + c₁ * momentumWeight k ≤ e ∧ e ≤ r + c₂ * momentumWeight k := by
    intro k
    obtain ⟨N, hN, hp, hB⟩ := h k
    rw [← spectrum_eq_of_charpoly_eq hp]
    obtain ⟨z, hz, hz'⟩ := hB.exists_le hN
    obtain ⟨z₀, hz₀, hmin⟩ := Set.exists_min_image _ Complex.re (Matrix.finite_spectrum N)
      ⟨(z : ℂ), hz⟩
    refine ⟨z₀.re, ?_, fun w hw ↦ ⟨im_eq_zero_of_mem_spectrum hN hw, hmin w hw⟩,
      hB.le_re hc₁.le hz₀, (hmin _ hz).trans (by simpa using hz')⟩
    rwa [Complex.conj_eq_iff_re.1 (Complex.conj_eq_iff_im.2 (im_eq_zero_of_mem_spectrum hN hz₀))]
  choose E hmem hleast hlo hup using H
  have h0 : E 0 = r := le_antisymm (by simpa using hup 0) (by simpa using hlo 0)
  refine ⟨E, h0, hc₁, hc₂, hmem, hleast, fun k ↦ ?_, fun k ↦ ?_, fun k hk ↦ ?_⟩
  · rw [h0]
    linarith only [hlo k]
  · rw [h0]
    linarith only [hup k]
  obtain ⟨N, hN, hp, hB⟩ := h k
  have hc : 0 < Fintype.card Q * c₁ := by positivity
  have hw := mul_nonneg hc₁.le (momentumWeight_nonneg k)
  have he : (E k : ℂ).re < r + c₁ * momentumWeight k + Fintype.card Q * c₁ := by
    rw [Complex.ofReal_re]
    linarith only [hup k, hw, hk, hc]
  obtain ⟨hs, hj⟩ := hB.simple hN hc₁.le (spectrum_eq_of_charpoly_eq hp ▸ hmem k) he
  rw [← hp, ← spectrum_eq_of_charpoly_eq hp]
  refine ⟨hs, fun z hz hne ↦ ?_⟩
  have h1 := hj z hz hne
  rw [Complex.ofReal_re] at h1
  linarith only [h1, hw, hk, hup k]

end LGT
