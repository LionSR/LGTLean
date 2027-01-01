/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandGraph
import LGTLean.Reduction.WeightedFamily

/-!
# An orthonormal frame of an isolated band

Let `H = d + K` on `ℓ²(X)`, where `d ≥ 0` is a function, unbounded in general, and `K` is a bounded
self-adjoint operator that is small relative to `d`: `‖(d + J)^{-1/2} K (d + J)^{-1/2}‖ ≤ s`. Let
`ε₀` be a value of `d` with the distance `δ` from all other values, and let `Q` be the projection
on the functions supported where `d = ε₀`. Then there are bounded operators `Z` and `h` with

`Z* Z = Q`, `Z Q = Z`, `H Z = Z h`, `‖h - ε₀ Q‖ ≤ 4 (ε₀ + J) s`

(`LGT.exists_band_frame`). So `Z` carries an orthonormal basis of the range of `Q` to an orthonormal
basis of an invariant subspace of `H`, and `h` is the matrix of `H` in it. If a conjugation
`A ↦ e^F A e^{-F}` with a function `F` leaves the smallness of `K` unchanged, then the conjugates of
`Z` and of `h - ε₀ Q` have the same bounds. With a family of functions `F` this gives the decay of
the elements of `h`, with a rate that does not depend on the size of the system.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum LGT.PatternGap
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

variable {X : Type*}

/-- **The adjoint of a conjugate** with `e^F` is the conjugate of the adjoint with `e^{-F}`. -/
theorem star_expConj {F : X → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    star (expConj F M hF A) = expConj (fun x ↦ -F x) M (abs_neg_le hF) (star A) := by
  refine ext_ketL2_apply fun x y ↦ ?_
  rw [star_ketL2_apply, expConj_ketL2_apply, expConj_ketL2_apply, star_ketL2_apply, star_mul,
    mul_comm]
  congr 1
  rw [Complex.star_def, Complex.conj_ofReal]
  congr 2
  ring

theorem norm_star_expConj {F : X → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    ‖expConj F M hF (star A)‖ = ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) A‖ := by
  rw [← norm_star (expConj (fun x ↦ -F x) M (abs_neg_le hF) A), star_expConj]
  simp only [neg_neg]

/-- **A matrix element with weights.** If `F` has the value `r` on the support of `φ` and `r'` on
that of `ψ`, then `|⟨φ, A ψ⟩| ≤ e^{r - r'} ‖e^{-F} A e^F‖ ‖φ‖ ‖ψ‖`. -/
theorem norm_inner_le_of_expConj {X : Type*} {F : X → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {φ ψ : ℓ²(X, ℂ)} {r r' : ℝ} (hφ : ∀ x, φ x ≠ 0 → F x = r)
    (hψ : ∀ x, ψ x ≠ 0 → F x = r') : ‖⟪φ, A ψ⟫_ℂ‖ ≤
      Real.exp (r - r') * ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) A‖ * ‖φ‖ * ‖ψ‖ := by
  have h1 : weightOp (fun x ↦ -F x) M (abs_neg_le hF) φ = (Real.exp (-r) : ℂ) • φ :=
    lp.ext (funext fun x ↦ by
      change (Real.exp (-F x) : ℂ) * φ x = (Real.exp (-r) : ℂ) * φ x
      by_cases h : φ x = 0
      · rw [h, mul_zero, mul_zero]
      · rw [hφ x h])
  have h2 : weightOp (fun x ↦ - -F x) M (abs_neg_le (abs_neg_le hF)) ψ = (Real.exp r' : ℂ) • ψ :=
    lp.ext (funext fun x ↦ by
      change (Real.exp (- -F x) : ℂ) * ψ x = (Real.exp r' : ℂ) * ψ x
      by_cases h : ψ x = 0
      · rw [h, mul_zero, mul_zero]
      · rw [neg_neg, hψ x h])
  have h3 : ⟪φ, expConj (fun x ↦ -F x) M (abs_neg_le hF) A ψ⟫_ℂ =
      (Real.exp (r' - r) : ℂ) * ⟪φ, A ψ⟫_ℂ := by
    calc _ = ⟪weightOp (fun x ↦ -F x) M (abs_neg_le hF) φ,
          A (weightOp (fun x ↦ - -F x) M (abs_neg_le (abs_neg_le hF)) ψ)⟫_ℂ :=
          ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
            (isSelfAdjoint_mulOp _ _ _ : IsSelfAdjoint (weightOp (fun x ↦ -F x) M
              (abs_neg_le hF)))) φ _).symm
      _ = _ := by
          rw [h1, h2, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
            ← Complex.ofReal_mul, ← Real.exp_add]
          congr 3
          ring
  have h4 : ⟪φ, A ψ⟫_ℂ = (Real.exp (r - r') : ℂ) *
      ⟪φ, expConj (fun x ↦ -F x) M (abs_neg_le hF) A ψ⟫_ℂ := by
    rw [h3, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, sub_add_sub_cancel, sub_self,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [h4, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (r - r') * (‖φ‖ * (‖expConj (fun x ↦ -F x) M (abs_neg_le hF) A‖ * ‖ψ‖)) :=
        mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))) (Real.exp_pos _).le
    _ = _ := by ring

section Frame

variable {d : X → ℝ} {J ε₀ δ : ℝ}

/-- The projection on the functions supported where `d = ε₀`. -/
def bandCut (d : X → ℝ) (ε₀ : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ if d x = ε₀ then 1 else 0) 1 fun x ↦ by split_ifs <;> simp

theorem bandCut_apply (ψ : ℓ²(X, ℂ)) (x : X) :
    bandCut d ε₀ ψ x = if d x = ε₀ then ψ x else 0 := by
  change ((if d x = ε₀ then 1 else 0 : ℝ) : ℂ) * ψ x = _
  split_ifs <;> simp

theorem isSelfAdjoint_bandCut : IsSelfAdjoint (bandCut d ε₀) := isSelfAdjoint_mulOp _ _ _

theorem norm_bandCut_le : ‖bandCut d ε₀‖ ≤ 1 := norm_mulOp_le _ _ _ zero_le_one

theorem bandCut_mul_self : bandCut d ε₀ * bandCut d ε₀ = bandCut d ε₀ :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change bandCut d ε₀ (bandCut d ε₀ ψ) x = _
    rw [bandCut_apply, bandCut_apply]
    split_ifs <;> rfl)

/-- The multiplier `(d + J) / (d - ε₀)` outside the band. -/
def bandS (d : X → ℝ) (J ε₀ : ℝ) (x : X) : ℝ := if d x = ε₀ then 0 else (d x + J) / (d x - ε₀)

/-- The multiplier `(ε₀ + J) / (d - ε₀)` outside the band. -/
def bandT (d : X → ℝ) (J ε₀ : ℝ) (x : X) : ℝ := if d x = ε₀ then 0 else (ε₀ + J) / (d x - ε₀)

theorem abs_bandT_le (hJ : 0 < J) (hε : 0 ≤ ε₀) (hδ : 0 < δ)
    (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) (x : X) : |bandT d J ε₀ x| ≤ 1 + (ε₀ + J) / δ := by
  have h0 : 0 ≤ (ε₀ + J) / δ := by positivity
  rw [bandT]
  split_ifs with h
  · rw [abs_zero]; linarith
  · rw [abs_div, abs_of_pos (by linarith : 0 < ε₀ + J)]
    have h1 := div_le_div_of_nonneg_left (by linarith : 0 ≤ ε₀ + J) hδ ((hd x).resolve_left h)
    linarith

theorem abs_bandS_le (hJ : 0 < J) (hε : 0 ≤ ε₀) (hδ : 0 < δ)
    (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) (x : X) : |bandS d J ε₀ x| ≤ 1 + (ε₀ + J) / δ := by
  have h0 : 0 ≤ (ε₀ + J) / δ := by positivity
  rw [bandS]
  split_ifs with h
  · rw [abs_zero]; linarith
  · have h2 : (d x + J) / (d x - ε₀) = 1 + (ε₀ + J) / (d x - ε₀) := by
      have := sub_ne_zero.2 h
      field_simp
      ring
    rw [h2]
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_div, abs_of_pos (by linarith : 0 < ε₀ + J)]
    have h1 := div_le_div_of_nonneg_left (by linarith : 0 ≤ ε₀ + J) hδ ((hd x).resolve_left h)
    linarith

variable {K : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {s : ℝ}

/-- **The inverse of the distance from the band**: the function `(d - ε₀)⁻¹`, zero for `d = ε₀`. -/
def bandInverse (d : X → ℝ) (ε₀ δ : ℝ) (hδ : 0 < δ) (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) :
    ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  mulOp (fun x ↦ (d x - ε₀)⁻¹) δ⁻¹ fun x ↦ by
    rcases hd x with h | h
    · rw [h, sub_self, inv_zero, abs_zero]
      exact (inv_pos.2 hδ).le
    · rw [abs_inv]
      exact inv_anti₀ hδ h

theorem bandInverse_apply (hδ : 0 < δ) (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) (ψ : ℓ²(X, ℂ))
    (x : X) : bandInverse d ε₀ δ hδ hd ψ x = ((d x - ε₀)⁻¹ : ℝ) * ψ x := rfl

theorem rootOp_mul_bandCut (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) :
    rootOp d J hJ hd0 * bandCut d ε₀ = (((√(ε₀ + J))⁻¹ : ℝ) : ℂ) • bandCut d ε₀ :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change (((√(d x + J))⁻¹ : ℝ) : ℂ) * bandCut d ε₀ ψ x = _ * bandCut d ε₀ ψ x
    rw [bandCut_apply]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero])

theorem bandCut_mul_rootOp (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) :
    bandCut d ε₀ * rootOp d J hJ hd0 = (((√(ε₀ + J))⁻¹ : ℝ) : ℂ) • bandCut d ε₀ :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change bandCut d ε₀ (rootOp d J hJ hd0 ψ) x = _ * bandCut d ε₀ ψ x
    rw [bandCut_apply, bandCut_apply]
    split_ifs with h
    · change (((√(d x + J))⁻¹ : ℝ) : ℂ) * ψ x = _
      rw [h]
    · rw [mul_zero])

/-- **An operator between states of the band**, relative to the energy. -/
theorem bandCut_mul_mul (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) (hε : 0 ≤ ε₀)
    (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : bandCut d ε₀ * A * bandCut d ε₀ = ((ε₀ + J : ℝ) : ℂ) •
      (bandCut d ε₀ * (rootOp d J hJ hd0 * A * rootOp d J hJ hd0) * bandCut d ε₀) := by
  have hc0 : 0 < ε₀ + J := by linarith
  have hrr : ((√(ε₀ + J))⁻¹ : ℝ) * (ε₀ + J) * (√(ε₀ + J))⁻¹ = 1 := by
    rw [mul_right_comm, ← mul_inv, Real.mul_self_sqrt hc0.le, inv_mul_cancel₀ hc0.ne']
  have h1 := rootOp_mul_bandCut (ε₀ := ε₀) hJ hd0
  have h2 := bandCut_mul_rootOp (ε₀ := ε₀) hJ hd0
  have h3 : bandCut d ε₀ * (rootOp d J hJ hd0 * A * rootOp d J hJ hd0) * bandCut d ε₀ =
      (bandCut d ε₀ * rootOp d J hJ hd0) * A * (rootOp d J hJ hd0 * bandCut d ε₀) := by
    simp only [mul_assoc]
  rw [h3, h1, h2, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_comm (ε₀ + J), hrr, Complex.ofReal_one,
    one_smul]

/-- The product of two operators with the inverse of the distance between them, relative to the
energy. -/
theorem bandCut_mul_inverse_mul (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) (hε : 0 ≤ ε₀) (hδ : 0 < δ)
    (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) (A B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :
    bandCut d ε₀ * A * bandInverse d ε₀ δ hδ hd * B * bandCut d ε₀ = ((ε₀ + J : ℝ) : ℂ) •
      (bandCut d ε₀ * (rootOp d J hJ hd0 * A * rootOp d J hJ hd0) *
        mulOp (bandS d J ε₀) (1 + (ε₀ + J) / δ) (abs_bandS_le hJ hε hδ hd) *
          (rootOp d J hJ hd0 * B * rootOp d J hJ hd0) * bandCut d ε₀) := by
  have hG : bandInverse d ε₀ δ hδ hd = rootOp d J hJ hd0 *
      mulOp (bandS d J ε₀) (1 + (ε₀ + J) / δ) (abs_bandS_le hJ hε hδ hd) * rootOp d J hJ hd0 :=
    ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
      change ((d x - ε₀)⁻¹ : ℝ) * ψ x = ((√(d x + J))⁻¹ : ℝ) * ((bandS d J ε₀ x : ℂ) *
        (((√(d x + J))⁻¹ : ℝ) * ψ x))
      have h0 : 0 < d x + J := by linarith [hd0 x]
      have h1 : (√(d x + J))⁻¹ * (bandS d J ε₀ x * (√(d x + J))⁻¹) = (d x - ε₀)⁻¹ := by
        have h2 : (√(d x + J))⁻¹ * (√(d x + J))⁻¹ = (d x + J)⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt h0.le]
        rw [mul_left_comm, h2, bandS]
        split_ifs with h
        · rw [h, sub_self, inv_zero, zero_mul]
        · have := sub_ne_zero.2 h
          field_simp
      rw [← h1]
      push_cast
      ring)
  have h1 := bandCut_mul_mul (ε₀ := ε₀) hJ hd0 hε (A * bandInverse d ε₀ δ hδ hd * B)
  simp only [mul_assoc, hG] at h1 ⊢
  exact h1

/-- The solution of the fixed point equation, to the second order. -/
private theorem bandMap_second {𝓐 : Type*} [NormedRing 𝓐] {Q w S T y : 𝓐}
    (hy : bandMap Q w S T y = y) :
    Q * w * (Q + y) - (Q * w * Q - Q * w * S * w * Q) =
      Q * w * (T * y * Q * w * (Q + y) - S * w * y) := by
  have h1 : y = T * y * Q * w * (Q + y) - S * w * (Q + y) := hy.symm
  have h2 : Q * w * (Q + y) = Q * w * Q +
      Q * w * (T * y * Q * w * (Q + y) - S * w * (Q + y)) := by
    rw [← h1, mul_add]
  rw [h2]
  noncomm_ring

private theorem norm_bandMap_second_le {𝓐 : Type*} [NormedRing 𝓐] {Q w S T y : 𝓐} {q s : ℝ}
    (hQ : ‖Q‖ ≤ 1) (hw : ‖w‖ ≤ s) (hS : ‖S‖ ≤ q) (hT : ‖T‖ ≤ q) (hsq : 8 * (q * s) ≤ 1)
    (hy : ‖y‖ ≤ 4 * (q * s)) :
    ‖Q * w * (T * y * Q * w * (Q + y) - S * w * y)‖ ≤ 12 * (q ^ 2 * s ^ 3) := by
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hS
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hw
  have h1 : ‖Q + y‖ ≤ 2 := (norm_add_le _ _).trans
    ((add_le_add hQ (hy.trans (by linarith : _ ≤ (1 : ℝ)))).trans (by norm_num))
  have h2 : ‖T * y * Q * w * (Q + y)‖ ≤ q * (4 * (q * s)) * 1 * s * 2 :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hT hy
        (norm_nonneg _) hq0)) hQ (norm_nonneg _) (by positivity))) hw
          (norm_nonneg _) (by positivity))) h1 (norm_nonneg _) (by positivity))
  have h3 : ‖S * w * y‖ ≤ q * s * (4 * (q * s)) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul hS hw
      (norm_nonneg _) hq0)) hy (norm_nonneg _) (by positivity))
  have h4 : ‖Q * w‖ ≤ 1 * s := (norm_mul_le _ _).trans
    (mul_le_mul hQ hw (norm_nonneg _) zero_le_one)
  exact ((norm_mul_le _ _).trans (mul_le_mul h4 ((norm_sub_le _ _).trans (add_le_add h2 h3))
    (norm_nonneg _) (by positivity))).trans (le_of_eq (by ring))

private theorem bandCut_mul_mulOp_eq_zero {f : X → ℝ} {C : ℝ} (hf : ∀ x, |f x| ≤ C)
    (h : ∀ x, d x = ε₀ → f x = 0) : bandCut d ε₀ * mulOp f C hf = 0 :=
  ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change bandCut d ε₀ (mulOp f C hf ψ) x = 0
    rw [bandCut_apply]
    split_ifs with hx
    · change ((f x : ℝ) : ℂ) * ψ x = 0
      rw [h x hx, Complex.ofReal_zero, zero_mul]
    · rfl)

private theorem smul_rootOp_mul_bandCut (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) (hε : 0 ≤ ε₀) :
    ((√(ε₀ + J) : ℝ) : ℂ) • (rootOp d J hJ hd0 * bandCut d ε₀) = bandCut d ε₀ := by
  have hcpos : 0 < √(ε₀ + J) := Real.sqrt_pos.2 (by linarith)
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change ((√(ε₀ + J) : ℝ) : ℂ) * (((√(d x + J))⁻¹ : ℝ) * bandCut d ε₀ ψ x) = bandCut d ε₀ ψ x
  rw [bandCut_apply]
  split_ifs with h
  · rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one,
      one_mul]
  · rw [mul_zero, mul_zero]

/-- **The invariant graph over an isolated band.** Let `R = (d + J)^{-1/2}`, `‖R K R‖ ≤ s`, and
`8 (1 + (ε₀ + J) / δ) s ≤ 1`. There is an operator `Y` with `Q Y = 0`, `Y Q = Y` and
`(d + K) (Q + Y) ψ = (Q + Y) (ε₀ Q + Q K (Q + Y)) ψ`. If `α` is a conjugation with `e^F` and
`‖α (R K R)‖ ≤ s`, then `‖α Y‖ ≤ 4 √((ε₀ + J) / J) (1 + (ε₀ + J) / δ) s` and
`‖α (Q K (Q + Y))‖ ≤ 2 (ε₀ + J) s`, and `Q K (Q + Y)` is `Q K Q - Q K (d - ε₀)⁻¹ K Q` up to
`12 (ε₀ + J) (1 + (ε₀ + J) / δ)² s³`. The operator `Y` lies in every closed subalgebra that contains
`K` and the bounded functions of `d`. -/
theorem exists_invariant_graph (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) (hε : 0 ≤ ε₀) (hδ : 0 < δ)
    (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) (hs : ‖rootOp d J hJ hd0 * K * rootOp d J hJ hd0‖ ≤ s)
    (hsq : 8 * ((1 + (ε₀ + J) / δ) * s) ≤ 1) :
    ∃ Y : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), bandCut d ε₀ * Y = 0 ∧ Y * bandCut d ε₀ = Y ∧
      (∀ ψ x, (d x : ℂ) * ((bandCut d ε₀ + Y) ψ) x + K ((bandCut d ε₀ + Y) ψ) x =
        (bandCut d ε₀ + Y) (((ε₀ : ℂ) • bandCut d ε₀ +
          bandCut d ε₀ * K * (bandCut d ε₀ + Y)) ψ) x) ∧
      (∀ (F : X → ℝ) (M : ℝ) (hF : ∀ x, |F x| ≤ M),
        ‖expConj F M hF (rootOp d J hJ hd0 * K * rootOp d J hJ hd0)‖ ≤ s →
        ‖expConj F M hF Y‖ ≤ √((ε₀ + J) / J) * (4 * ((1 + (ε₀ + J) / δ) * s)) ∧
        ‖expConj F M hF (bandCut d ε₀ * K * (bandCut d ε₀ + Y))‖ ≤ 2 * ((ε₀ + J) * s) ∧
        ‖expConj F M hF (bandCut d ε₀ * K * (bandCut d ε₀ + Y) -
          (bandCut d ε₀ * K * bandCut d ε₀ -
            bandCut d ε₀ * K * bandInverse d ε₀ δ hδ hd * K * bandCut d ε₀))‖ ≤
          12 * ((ε₀ + J) * ((1 + (ε₀ + J) / δ) ^ 2 * s ^ 3))) ∧
      ∀ 𝓜 : Subalgebra ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)),
        IsClosed (𝓜 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) → K ∈ 𝓜 →
        (∀ (G : ℝ → ℝ) (C : ℝ) (hG : ∀ x, |G (d x)| ≤ C),
          mulOp (fun x ↦ G (d x)) C hG ∈ 𝓜) → Y ∈ 𝓜 := by
  set q := 1 + (ε₀ + J) / δ with hq
  set R := rootOp d J hJ hd0 with hR
  set Q := bandCut d ε₀ with hQ
  set w := R * K * R with hw
  have hc0 : 0 < ε₀ + J := by linarith
  have hq0 : 0 ≤ q := by positivity
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  set c := √(ε₀ + J) with hc
  have hcpos : 0 < c := Real.sqrt_pos.2 hc0
  have hcc : c * c = ε₀ + J := Real.mul_self_sqrt hc0.le
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hcpos.ne'
  let S := mulOp (bandS d J ε₀) q (abs_bandS_le hJ hε hδ hd)
  let T := mulOp (bandT d J ε₀) q (abs_bandT_le hJ hε hδ hd)
  have hSn : ‖S‖ ≤ q := norm_mulOp_le _ _ _ hq0
  have hTn : ‖T‖ ≤ q := norm_mulOp_le _ _ _ hq0
  obtain ⟨y, hy, hyn, hyM⟩ := exists_bandGraph (𝓐 := ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) norm_bandCut_le hs
    hSn hTn hsq
  have hr0 : 0 ≤ 4 * (q * s) := by positivity
  have hQQ : Q * Q = Q := bandCut_mul_self
  -- the products of functions
  have hQS : Q * S = 0 := bandCut_mul_mulOp_eq_zero _ fun x h ↦ by rw [bandS, ite_eq_left h]
  have hQT : Q * T = 0 := bandCut_mul_mulOp_eq_zero _ fun x h ↦ by rw [bandT, ite_eq_left h]
  have hRQ : (c : ℂ) • (R * Q) = Q := smul_rootOp_mul_bandCut hJ hd0 hε
  have hcomm : R * Q = Q * R := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change (((√(d x + J))⁻¹ : ℝ) : ℂ) * Q ψ x = Q (R ψ) x
    rw [bandCut_apply, bandCut_apply]
    split_ifs
    exacts [rfl, mul_zero _])
  have hQR : (c : ℂ) • (Q * R) = Q := by rw [← hcomm, hRQ]
  -- the solution lives between the band and the rest
  have hyQ : y * Q = y ∧ Q * y = 0 := by
    refine hyM {y | y * Q = y ∧ Q * y = 0} ?_ ⟨zero_mul _, mul_zero _⟩ fun y hy _ ↦ ⟨?_, ?_⟩
    · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
        (isClosed_eq (by fun_prop) (by fun_prop))
    · have h1 : (Q + y) * Q = Q + y := by rw [add_mul, hQQ, hy.1]
      simp only [bandMap]
      rw [sub_mul, mul_assoc _ (Q + y) Q, mul_assoc _ (Q + y) Q, h1]
    · simp only [bandMap]
      rw [mul_sub]
      simp only [← mul_assoc]
      rw [hQS, hQT]
      simp only [zero_mul, sub_zero]
  set Y := (c : ℂ) • (R * y) with hY
  have hYQ : Y * Q = Y := by rw [hY, smul_mul_assoc, mul_assoc, hyQ.1]
  have hQY : Q * Y = 0 := by
    rw [hY, mul_smul_comm, ← mul_assoc, ← hcomm, mul_assoc, hyQ.2, mul_zero, smul_zero]
  have hRy : (c : ℂ) • (R * (Q + y)) = Q + Y := by rw [mul_add, smul_add, hRQ]
  have hwy : (c : ℂ) • (w * (Q + y)) = R * K * (Q + Y) := by
    rw [← hRy, hw, mul_smul_comm, mul_assoc (R * K) R]
  have hband : Q * K * (Q + Y) = ((ε₀ + J : ℝ) : ℂ) • (Q * w * (Q + y)) := by
    have h1 : Q * w * (Q + y) = (c : ℂ)⁻¹ • (Q * (R * K * (Q + Y))) := by
      rw [← hwy, mul_smul_comm, smul_smul, inv_mul_cancel₀ hcC, one_smul, mul_assoc]
    have h2 : Q * (R * K * (Q + Y)) = (c : ℂ)⁻¹ • (Q * K * (Q + Y)) := by
      nth_rewrite 3 [← hQR]
      rw [smul_mul_assoc, smul_mul_assoc, smul_smul, inv_mul_cancel₀ hcC, one_smul]
      simp only [mul_assoc]
    rw [h1, h2, smul_smul, smul_smul, ← hcc, Complex.ofReal_mul]
    rw [show (c : ℂ) * c * (c : ℂ)⁻¹ * (c : ℂ)⁻¹ = 1 by field_simp, one_smul]
  refine ⟨Y, hQY, hYQ, fun ψ x ↦ ?_, fun F M hF hα ↦ ?_, fun 𝓜 h𝓜 hK hG ↦ ?_⟩
  · -- the equation at one configuration
    set v := K ((Q + Y) ψ) with hv
    have hrc : ∀ x, d x + J ≠ 0 := fun x ↦ by linarith [hd0 x]
    have h1 : ((ε₀ : ℂ) • Q + Q * K * (Q + Y)) ψ = (ε₀ : ℂ) • Q ψ + Q v := rfl
    have hYQ' : ∀ χ, Y (Q χ) = Y χ := DFunLike.congr_fun hYQ
    have hQQ' : ∀ χ, Q (Q χ) = Q χ := DFunLike.congr_fun hQQ
    have h2 : (Q + Y) (((ε₀ : ℂ) • Q + Q * K * (Q + Y)) ψ) =
        (ε₀ : ℂ) • Q ψ + Q v + ((ε₀ : ℂ) • Y ψ + Y v) := by
      rw [h1]
      change Q _ + Y _ = _
      rw [map_add, map_add, map_smul, map_smul, hYQ', hYQ', hQQ', hQQ']
    rw [h2]
    change (d x : ℂ) * (Q ψ x + Y ψ x) + v x = (ε₀ : ℂ) * Q ψ x + Q v x +
      ((ε₀ : ℂ) * Y ψ x + Y v x)
    by_cases hx : d x = ε₀
    · have h3 : ∀ χ, Y χ x = 0 := fun χ ↦ by
        have h4 := congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) (DFunLike.congr_fun hQY χ)
        change Q (Y χ) x = 0 at h4
        rwa [bandCut_apply, ite_eq_left hx] at h4
      rw [h3, h3, bandCut_apply, bandCut_apply, ite_eq_left hx, ite_eq_left hx, hx]
      ring
    · have hne : (d x : ℂ) - ε₀ ≠ 0 := by
        rw [← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 hx)
      set r : ℝ := (√(d x + J))⁻¹ with hr
      have hrr : r * r = (d x + J)⁻¹ := by
        rw [hr, ← mul_inv, Real.mul_self_sqrt (by linarith [hd0 x])]
      have hYy : ∀ χ, Y χ x = c * (r * y χ x) := fun χ ↦ rfl
      -- the fixed point equation
      have h3 : (c : ℂ) • y = T * y * Q * (R * K * (Q + Y)) - S * (R * K * (Q + Y)) := by
        conv_lhs => rw [← hy, bandMap]
        rw [smul_sub, ← hwy, mul_smul_comm, mul_smul_comm]
        simp only [mul_assoc, hQ]
      have h4 : (c : ℂ) • (y * Q * (R * K * (Q + Y))) = y * (K * (Q + Y)) := by
        have h5 : (c : ℂ) • (y * Q * (R * K * (Q + Y))) =
            y * ((c : ℂ) • (Q * R)) * (K * (Q + Y)) := by
          rw [mul_smul_comm, smul_mul_assoc]
          simp only [mul_assoc]
        rw [h5, hQR, hyQ.1]
      have h6 : (c : ℂ) * (c * y ψ x) = (bandT d J ε₀ x : ℂ) * y v x -
          c * ((bandS d J ε₀ x : ℂ) * (r * v x)) := by
        have h7 := congrArg (fun φ : ℓ²(X, ℂ) ↦ (c : ℂ) * φ x) (DFunLike.congr_fun h3 ψ)
        have h8 := congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) (DFunLike.congr_fun h4 ψ)
        change (c : ℂ) * (c * y ψ x) = c * ((bandT d J ε₀ x : ℂ) *
          y (Q (R (K ((Q + Y) ψ)))) x - (bandS d J ε₀ x : ℂ) * (r * K ((Q + Y) ψ) x)) at h7
        change (c : ℂ) * y (Q (R (K ((Q + Y) ψ)))) x = y (K ((Q + Y) ψ)) x at h8
        rw [h7, ← hv, ← h8]
        ring
      rw [bandCut_apply, bandCut_apply, ite_eq_right hx, ite_eq_right hx, hYy, hYy]
      rw [bandT, bandS, ite_eq_right hx, ite_eq_right hx] at h6
      have hrrC : (r : ℂ) * r = ((d x : ℂ) + J)⁻¹ := by exact_mod_cast congrArg Complex.ofReal hrr
      have hccC : (c : ℂ) * c = (ε₀ : ℂ) + J := by exact_mod_cast congrArg Complex.ofReal hcc
      have hdJ : (d x : ℂ) + J ≠ 0 := by exact_mod_cast hrc x
      push_cast at h6
      have h9 : ((d x : ℂ) - ε₀) * (c * (c * y ψ x)) = c * c * y v x -
          c * (((d x : ℂ) + J) * (r * v x)) := by
        rw [h6, hccC]
        field_simp
      have h10 : ((d x : ℂ) - ε₀) * (c * (r * y ψ x)) = c * (r * y v x) - v x := by
        have h11 : (c : ℂ) * (((d x : ℂ) - ε₀) * (c * (r * y ψ x))) =
            c * (c * (r * y v x) - v x) := by
          calc _ = r * (((d x : ℂ) - ε₀) * (c * (c * y ψ x))) := by ring
            _ = c * (c * (r * y v x) - (r * r) * ((d x : ℂ) + J) * v x) := by rw [h9]; ring
            _ = _ := by rw [hrrC, inv_mul_cancel₀ hdJ, one_mul]
        exact mul_left_cancel₀ hcC h11
      linear_combination h10
  · -- the bounds of the conjugates
    set α := expConj F M hF with hαdef
    have hαc : Continuous α := continuous_expConj hF
    have hαs : ∀ (z : ℂ) A, α (z • A) = z • α A := fun z A ↦ by
      rw [hαdef, expConj_eq, expConj_eq, mul_smul_comm, smul_mul_assoc]
    have hαQ : α Q = Q := expConj_mulOp hF _
    have hαR : α R = R := expConj_mulOp hF _
    have hαS : α S = S := expConj_mulOp hF _
    have hαT : α T = T := expConj_mulOp hF _
    have hαy : ‖α y‖ ≤ 4 * (q * s) := by
      refine hyM {y | ‖α y‖ ≤ 4 * (q * s)} (isClosed_le hαc.norm continuous_const)
        (by simpa using hr0) fun y hy _ ↦ ?_
      have h4 : α (bandMap Q w S T y) = bandMap Q (α w) S T (α y) := by
        simp only [bandMap, map_sub, map_mul, map_add, hαQ, hαS, hαT]
      change ‖α (bandMap Q w S T y)‖ ≤ _
      rw [h4]
      exact norm_bandMap_le norm_bandCut_le hα hSn hTn hsq hy
    refine ⟨?_, ?_, ?_⟩
    · rw [hY, hαs, map_mul, hαR, norm_smul, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
      have h1 : ‖R‖ ≤ (√J)⁻¹ := norm_rootOp_le hJ hd0
      have h2 : √((ε₀ + J) / J) = c * (√J)⁻¹ := by
        rw [Real.sqrt_div hc0.le, div_eq_mul_inv]
      rw [h2, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul h1 hαy (norm_nonneg _) (inv_nonneg.2 (Real.sqrt_nonneg _)))) hcpos.le
    · rw [hband, hαs, map_mul, map_mul, map_add, hαQ, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hc0.le]
      have h1 : ‖Q + α y‖ ≤ 1 + 1 := (norm_add_le _ _).trans
        (add_le_add norm_bandCut_le (hαy.trans (by linarith)))
      have h2 : ‖Q * α w * (Q + α y)‖ ≤ 1 * s * (1 + 1) :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
          (mul_le_mul norm_bandCut_le hα (norm_nonneg _) zero_le_one)) h1 (norm_nonneg _)
            (by linarith))
      calc _ ≤ (ε₀ + J) * (1 * s * (1 + 1)) := mul_le_mul_of_nonneg_left h2 hc0.le
        _ = _ := by ring
    · -- the second order
      have hQKQ : Q * K * Q = ((ε₀ + J : ℝ) : ℂ) • (Q * w * Q) := bandCut_mul_mul hJ hd0 hε K
      have hQKK : Q * K * bandInverse d ε₀ δ hδ hd * K * Q =
          ((ε₀ + J : ℝ) : ℂ) • (Q * w * S * w * Q) :=
        bandCut_mul_inverse_mul hJ hd0 hε hδ hd K K
      have hrest : Q * K * (Q + Y) - (Q * K * Q - Q * K * bandInverse d ε₀ δ hδ hd * K * Q) =
          ((ε₀ + J : ℝ) : ℂ) • (Q * w * (T * y * Q * w * (Q + y) - S * w * y)) := by
        rw [hband, hQKQ, hQKK, ← smul_sub, ← smul_sub, bandMap_second hy]
      rw [hrest, hαs, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
      simp only [map_mul, map_sub, map_add, hαQ, hαT, hαS]
      refine (mul_le_mul_of_nonneg_left (norm_bandMap_second_le norm_bandCut_le hα hSn hTn hsq hαy)
        hc0.le).trans (le_of_eq (by ring))
  · -- subalgebras
    have hQm : Q ∈ 𝓜 := hG (fun t ↦ if t = ε₀ then 1 else 0) 1 _
    have hSm : S ∈ 𝓜 := hG (fun t ↦ if t = ε₀ then 0 else (t + J) / (t - ε₀)) q _
    have hTm : T ∈ 𝓜 := hG (fun t ↦ if t = ε₀ then 0 else (ε₀ + J) / (t - ε₀)) q _
    have hRm : R ∈ 𝓜 := hG (fun t ↦ (√(t + J))⁻¹) _ _
    have hwm : w ∈ 𝓜 := 𝓜.mul_mem (𝓜.mul_mem hRm hK) hRm
    refine 𝓜.smul_mem (𝓜.mul_mem hRm (hyM 𝓜 h𝓜 𝓜.zero_mem fun y hy _ ↦ ?_)) _
    have h1 : Q + y ∈ 𝓜 := 𝓜.add_mem hQm hy
    exact 𝓜.sub_mem (𝓜.mul_mem (𝓜.mul_mem (𝓜.mul_mem (𝓜.mul_mem hTm hy) hQm) hwm) h1)
      (𝓜.mul_mem (𝓜.mul_mem hSm hwm) h1)

/-- The conjugation with the inverse root `1 + u` of `1 + g` is close to the identity. -/
private theorem norm_root_conj_sub_le {𝓐 : Type*} [NormedRing 𝓐] {u g k : 𝓐} {γ κ : ℝ}
    (hone : ‖(1 : 𝓐)‖ ≤ 1) (hg : ‖g‖ ≤ γ) (hu : ‖u‖ ≤ 2 * γ) (hγ : γ ≤ 1 / 16) (hk : ‖k‖ ≤ κ) :
    ‖(1 + u) * (1 + g) * k * (1 + u) - k‖ ≤ 7 * (γ * κ) := by
  have hγ0 : 0 ≤ γ := (norm_nonneg _).trans hg
  have hκ0 : 0 ≤ κ := (norm_nonneg _).trans hk
  have hv : ‖1 + u‖ ≤ 9 / 8 := (norm_add_le _ _).trans (by linarith)
  have hg1 : ‖1 + g‖ ≤ 17 / 16 := (norm_add_le _ _).trans (by linarith)
  have h1 : (1 + u) * (1 + g) * k * (1 + u) - k =
      (1 + u) * (1 + g) * k * u + (u + (1 + u) * g) * k := by noncomm_ring
  have h2 : ‖(1 + u) * (1 + g) * k * u‖ ≤ 9 / 8 * (17 / 16) * κ * (2 * γ) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul hv hg1 (norm_nonneg _) (by norm_num))) hk
        (norm_nonneg _) (by norm_num))) hu (norm_nonneg _) (by positivity))
  have h3 : ‖(u + (1 + u) * g) * k‖ ≤ (2 * γ + 9 / 8 * γ) * κ :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_add_le _ _).trans (add_le_add hu
      ((norm_mul_le _ _).trans (mul_le_mul hv hg (norm_nonneg _) (by norm_num))))) hk
        (norm_nonneg _) (by positivity))
  rw [h1]
  refine (norm_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
  nlinarith [mul_nonneg hγ0 hκ0]

private theorem second_order_size {c s Λ q : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (hΛ : 1 ≤ Λ) : 7 * ((4 * (Λ * (q * s))) ^ 2 * (2 * (c * s))) + 12 * (c * (q ^ 2 * s ^ 3)) ≤
      240 * (c * ((Λ * q) ^ 2 * s ^ 3)) := by
  have h1 : q ^ 2 ≤ (Λ * q) ^ 2 := pow_le_pow_left₀ hq (le_mul_of_one_le_left hq hΛ) 2
  have h2 : c * (q ^ 2 * s ^ 3) ≤ c * ((Λ * q) ^ 2 * s ^ 3) := by gcongr
  have h3 : 0 ≤ c * ((Λ * q) ^ 2 * s ^ 3) := by positivity
  calc _ = 224 * (c * ((Λ * q) ^ 2 * s ^ 3)) + 12 * (c * (q ^ 2 * s ^ 3)) := by ring
    _ ≤ _ := by linarith

private theorem norm_expConj_root_conj_le {u g k L : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {F : X → ℝ} {M : ℝ}
    (hF : ∀ x, |F x| ≤ M) {c s Λ q : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hq : 0 ≤ q) (hΛ : 1 ≤ Λ)
    (hσ : 4 * (Λ * (q * s)) ≤ 1 / 4) (hg : ‖expConj F M hF g‖ ≤ (4 * (Λ * (q * s))) ^ 2)
    (hu : ‖expConj F M hF u‖ ≤ 2 * (4 * (Λ * (q * s))) ^ 2)
    (hk : ‖expConj F M hF k‖ ≤ 2 * (c * s))
    (hL : ‖expConj F M hF (k - L)‖ ≤ 12 * (c * (q ^ 2 * s ^ 3))) :
    ‖expConj F M hF ((1 + u) * (1 + g) * k * (1 + u) - L)‖ ≤
      240 * (c * ((Λ * q) ^ 2 * s ^ 3)) := by
  have h0 : 0 ≤ 4 * (Λ * (q * s)) := by positivity
  have h8 : (1 + u) * (1 + g) * k * (1 + u) - L =
      ((1 + u) * (1 + g) * k * (1 + u) - k) + (k - L) := by abel
  have h9 := norm_root_conj_sub_le ContinuousLinearMap.norm_id_le hg hu (by nlinarith) hk
  have h10 : expConj F M hF ((1 + u) * (1 + g) * k * (1 + u) - k) =
      (1 + expConj F M hF u) * (1 + expConj F M hF g) * expConj F M hF k *
        (1 + expConj F M hF u) - expConj F M hF k := by
    simp only [map_sub, map_mul, map_add, map_one]
  rw [h8, map_add, h10]
  exact (norm_add_le _ _).trans ((add_le_add h9 hL).trans (second_order_size hc hs hq hΛ))

/-- **The inverse root of `1 + Y* Y`** for a graph `Y` over the range of a projection `Q`. The
bounds of the conjugates of `Y` with `e^F` and `e^{-F}` give bounds of those of the root. -/
theorem exists_graph_root {Q Y : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {σ : ℝ} (hQs : star Q = Q)
    (hYQ : Y * Q = Y) (hYn : ‖Y‖ ≤ σ) (hσ1 : σ ≤ 1 / 4) :
    ∃ u : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), star u = u ∧ Q * u = u * Q ∧
      Commute (star Y * Y) u ∧ (1 + star Y * Y) * ((1 + u) * (1 + u)) = 1 ∧
      (∀ (F : X → ℝ) (M : ℝ) (hF : ∀ x, |F x| ≤ M), ‖expConj F M hF Y‖ ≤ σ →
        ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) Y‖ ≤ σ →
          ‖expConj F M hF (star Y * Y)‖ ≤ σ ^ 2 ∧ ‖expConj F M hF u‖ ≤ 2 * σ ^ 2) ∧
      ∀ 𝓜 : StarSubalgebra ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)),
        IsClosed (𝓜 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) → Y ∈ 𝓜 → u ∈ 𝓜 := by
  have hσ0 : 0 ≤ σ := (norm_nonneg _).trans hYn
  have hσ2 : σ ^ 2 ≤ 1 / 16 := by nlinarith
  have hσ20 : 0 ≤ σ ^ 2 := sq_nonneg σ
  have hone : ‖(1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set g := star Y * Y with hg
  have hg0 : ‖g‖ ≤ σ ^ 2 := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star, sq]
    exact mul_le_mul hYn hYn (norm_nonneg _) hσ0
  have hQYs : Q * star Y = star Y := by rw [← hQs, ← star_mul, hYQ]
  have hQg : Q * g = g := by rw [hg, ← mul_assoc, hQYs]
  have hgQ : g * Q = g := by rw [hg, mul_assoc, hYQ]
  have hgs : star g = g := by rw [hg, star_mul, star_star]
  obtain ⟨u, hu1, hu2, -, huM⟩ := exists_inverse_root hone hg0 (by linarith)
  refine ⟨u, star_eq_of_rootMap hgs huM, ?_, hu2, hu1, fun F M hF h1 h2 ↦ ?_,
    fun 𝓜 h𝓜 hY ↦ ?_⟩
  · refine huM {u | Q * u = u * Q} (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
      fun u hu _ ↦ ?_
    have h3 : Commute Q u := hu
    have h4 : Commute Q (1 + u) := (Commute.one_right Q).add_right h3
    have h5 : Commute Q g := hQg.trans hgQ.symm
    exact (((h3.mul_right h3).add_right (h5.mul_right (h4.mul_right h4))).smul_right
      (-(1 / 2) : ℂ))
  · set α := expConj F M hF with hαdef
    have hαs : ∀ (z : ℂ) A, α (z • A) = z • α A := fun z A ↦ by
      rw [hαdef, expConj_eq, expConj_eq, mul_smul_comm, smul_mul_assoc]
    have hαg : ‖α g‖ ≤ σ ^ 2 := by
      rw [hg, map_mul]
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star_expConj, sq]
      exact mul_le_mul h2 h1 (norm_nonneg _) hσ0
    refine ⟨hαg, huM {u | ‖α u‖ ≤ 2 * σ ^ 2}
      (isClosed_le (continuous_expConj hF).norm continuous_const)
      (by simp only [Set.mem_ofPred_eq, map_zero, norm_zero]; positivity) fun u hu _ ↦ ?_⟩
    have h4 : α (rootMap g u) = rootMap (α g) (α u) := by
      simp only [rootMap, hαs, map_mul, map_add, map_one]
    change ‖α (rootMap g u)‖ ≤ _
    rw [h4]
    exact norm_rootMap_le hone hαg (by linarith) hu
  · have hgm : g ∈ 𝓜 := by
      have hYs : star Y ∈ 𝓜 := star_mem hY
      exact 𝓜.mul_mem hYs hY
    refine huM 𝓜 h𝓜 𝓜.zero_mem fun u hu _ ↦ ?_
    have h3 : 1 + u ∈ 𝓜 := 𝓜.add_mem 𝓜.one_mem hu
    exact 𝓜.smul_mem (𝓜.add_mem (𝓜.mul_mem hu hu) (𝓜.mul_mem hgm (𝓜.mul_mem h3 h3))) _

/-- The algebra of `LGT.exists_band_frame`: for the graph `Q + Y` over the range of the projection
`Q` and the inverse root `v = 1 + u` of `1 + Y* Y`, the operator `Z = (Q + Y) v` satisfies
`Z* Z = Q`, and it transforms `m = e Q + k` to `v (1 + Y* Y) m v`. -/
private theorem frame_algebra {𝓐 : Type*} [Ring 𝓐] [StarRing 𝓐] [Algebra ℂ 𝓐] {Q Y u k : 𝓐} {e : ℂ}
    (hQQ : Q * Q = Q) (hQs : star Q = Q) (hQY : Q * Y = 0) (hYQ : Y * Q = Y) (hus : star u = u)
    (huQ : Q * u = u * Q) (hu2 : Commute (star Y * Y) u)
    (hu1 : (1 + star Y * Y) * ((1 + u) * (1 + u)) = 1) (hQk : Q * k = k) (hkQ : k * Q = k) :
    star ((Q + Y) * (1 + u)) * ((Q + Y) * (1 + u)) = Q ∧ (Q + Y) * (1 + u) * Q = (Q + Y) * (1 + u) ∧
      Q * ((1 + u) * (1 + star Y * Y) * (e • Q + k) * (1 + u)) =
        (1 + u) * (1 + star Y * Y) * (e • Q + k) * (1 + u) ∧
      (1 + u) * (1 + star Y * Y) * (e • Q + k) * (1 + u) * Q =
        (1 + u) * (1 + star Y * Y) * (e • Q + k) * (1 + u) ∧
      (Q + Y) * (e • Q + k) * (1 + u) =
        (Q + Y) * (1 + u) * ((1 + u) * (1 + star Y * Y) * (e • Q + k) * (1 + u)) ∧
      (1 + u) * (1 + star Y * Y) * (e • Q + k) * (1 + u) - e • Q =
        (1 + u) * (1 + star Y * Y) * k * (1 + u) := by
  have hYsQ : star Y * Q = 0 := by rw [← hQs, ← star_mul, hQY, star_zero]
  have hQYs : Q * star Y = star Y := by rw [← hQs, ← star_mul, hYQ]
  set g := star Y * Y with hg
  have hQg : Q * g = g := by rw [hg, ← mul_assoc, hQYs]
  have hgQ : g * Q = g := by rw [hg, mul_assoc, hYQ]
  set v := 1 + u with hv
  have hvs : star v = v := by rw [hv, star_add, star_one, hus]
  have hvQ : v * Q = Q * v := by rw [hv, add_mul, mul_add, one_mul, mul_one, huQ]
  have hvg : (1 + g) * v = v * (1 + g) := by
    have h1 : Commute g u := hu2
    exact ((Commute.one_left (1 + u)).add_left ((Commute.one_right g).add_right h1)).eq
  have hinv : v * (v * (1 + g)) = 1 := by
    rw [← hvg, ← mul_assoc, ← hvg, mul_assoc]
    exact hu1
  set m := e • Q + k with hm
  have hQm : Q * m = m := by rw [hm, mul_add, mul_smul_comm, hQQ, hQk]
  have hmQ : m * Q = m := by rw [hm, add_mul, smul_mul_assoc, hQQ, hkQ]
  have hQg1 : Q * (1 + g) = (1 + g) * Q := by rw [mul_add, add_mul, mul_one, one_mul, hQg, hgQ]
  have hZQ : (Q + Y) * Q = Q + Y := by rw [add_mul, hQQ, hYQ]
  have hZs : star ((Q + Y) * v) * ((Q + Y) * v) = Q := by
    have h1 : star (Q + Y) * (Q + Y) = Q * (1 + g) := by
      rw [star_add, hQs, add_mul, mul_add, mul_add, hQQ, hQY, hYsQ, zero_add, add_zero, mul_add,
        mul_one, hQg]
    calc _ = v * (star (Q + Y) * (Q + Y)) * v := by rw [star_mul, hvs]; simp only [mul_assoc]
      _ = v * Q * ((1 + g) * v) := by rw [h1]; simp only [mul_assoc]
      _ = Q * (v * (v * (1 + g))) := by rw [hvQ, hvg, mul_assoc]
      _ = Q := by rw [hinv, mul_one]
  have hhk : v * (1 + g) * m * v - e • Q = v * (1 + g) * k * v := by
    have h1 : v * (1 + g) * Q * v = Q := by
      calc _ = v * ((1 + g) * Q) * v := by simp only [mul_assoc]
        _ = v * Q * ((1 + g) * v) := by rw [← hQg1]; simp only [mul_assoc]
        _ = Q * (v * (v * (1 + g))) := by rw [hvQ, hvg, mul_assoc]
        _ = Q := by rw [hinv, mul_one]
    rw [hm, mul_add (v * (1 + g)) _ k, add_mul _ _ v, mul_smul_comm, smul_mul_assoc, h1,
      add_sub_cancel_left]
  refine ⟨hZs, ?_, ?_, ?_, ?_, hhk⟩
  · rw [mul_assoc, hvQ, ← mul_assoc, hZQ]
  · calc _ = Q * v * (1 + g) * m * v := by simp only [mul_assoc]
      _ = v * (Q * (1 + g)) * m * v := by rw [← hvQ]; simp only [mul_assoc]
      _ = v * (1 + g) * (Q * m) * v := by rw [hQg1]; simp only [mul_assoc]
      _ = _ := by rw [hQm]
  · calc _ = v * (1 + g) * m * (v * Q) := by simp only [mul_assoc]
      _ = v * (1 + g) * (m * Q) * v := by rw [hvQ]; simp only [mul_assoc]
      _ = _ := by rw [hmQ]
  · calc _ = (Q + Y) * (v * (v * (1 + g))) * m * v := by rw [hinv, mul_one]
      _ = _ := by simp only [mul_assoc]

/-- **An orthonormal frame of an isolated band.** Let `R = (d + J)^{-1/2}`, `‖R K R‖ ≤ s`, and
`16 ((ε₀ + J) / J) (1 + (ε₀ + J) / δ) s ≤ 1`, and let `Q` be the projection on the functions
supported where `d = ε₀`. There are operators `Z` and `h` with `Z* Z = Q`, `Z Q = Z`,
`Q h = h = h Q` and `(d + K) Z ψ = Z h ψ`. If `α` is a conjugation with `e^F` such that
`‖α (R K R)‖ ≤ s` and the same holds for `-F`, then
`‖α (Z - Q)‖ ≤ 8 ((ε₀ + J) / J) (1 + (ε₀ + J) / δ) s` and `‖α (h - ε₀ Q)‖ ≤ 4 (ε₀ + J) s`; for
`F = 0` these are bounds of the norms. Moreover, `h - ε₀ Q` is the second order
`Q K Q - Q K (d - ε₀)⁻¹ K Q` up to an error of the order `s³`. The operators `Z` and
`h` lie in every closed star subalgebra that contains `K` and the bounded functions of `d`. -/
theorem exists_band_frame (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) (hε : 0 ≤ ε₀) (hδ : 0 < δ)
    (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) (hs : ‖rootOp d J hJ hd0 * K * rootOp d J hJ hd0‖ ≤ s)
    (hsq : 16 * ((ε₀ + J) / J * ((1 + (ε₀ + J) / δ) * s)) ≤ 1) :
    ∃ Z h : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), star Z * Z = bandCut d ε₀ ∧ Z * bandCut d ε₀ = Z ∧
      bandCut d ε₀ * h = h ∧ h * bandCut d ε₀ = h ∧
      (∀ ψ x, (d x : ℂ) * Z ψ x + K (Z ψ) x = Z (h ψ) x) ∧
      (∀ (F : X → ℝ) (M : ℝ) (hF : ∀ x, |F x| ≤ M),
        ‖expConj F M hF (rootOp d J hJ hd0 * K * rootOp d J hJ hd0)‖ ≤ s →
        ‖expConj (fun x ↦ -F x) M (abs_neg_le hF)
          (rootOp d J hJ hd0 * K * rootOp d J hJ hd0)‖ ≤ s →
        ‖expConj F M hF (Z - bandCut d ε₀)‖ ≤
          8 * ((ε₀ + J) / J * ((1 + (ε₀ + J) / δ) * s)) ∧
        ‖expConj F M hF (h - (ε₀ : ℂ) • bandCut d ε₀)‖ ≤ 4 * ((ε₀ + J) * s) ∧
        ‖expConj F M hF (h - (ε₀ : ℂ) • bandCut d ε₀ - (bandCut d ε₀ * K * bandCut d ε₀ -
            bandCut d ε₀ * K * bandInverse d ε₀ δ hδ hd * K * bandCut d ε₀))‖ ≤
          240 * ((ε₀ + J) * (((ε₀ + J) / J * (1 + (ε₀ + J) / δ)) ^ 2 * s ^ 3))) ∧
      ∀ 𝓜 : StarSubalgebra ℂ (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)),
        IsClosed (𝓜 : Set (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))) → K ∈ 𝓜 →
        (∀ (G : ℝ → ℝ) (C : ℝ) (hG : ∀ x, |G (d x)| ≤ C),
          mulOp (fun x ↦ G (d x)) C hG ∈ 𝓜) → Z ∈ 𝓜 ∧ h ∈ 𝓜 := by
  have hc0 : 0 < ε₀ + J := by linarith
  have hs0 : 0 ≤ s := (norm_nonneg _).trans hs
  have hqs0 : 0 ≤ (1 + (ε₀ + J) / δ) * s := by positivity
  have hΛ : 1 ≤ (ε₀ + J) / J := (one_le_div hJ).2 (by linarith)
  have hqs1 := le_mul_of_one_le_left hqs0 hΛ
  obtain ⟨Y, hQY, hYQ, hYH, hYF, hYM⟩ := exists_invariant_graph hJ hd0 hε hδ hd hs (by linarith)
  set Q := bandCut d ε₀ with hQ
  set w := rootOp d J hJ hd0 * K * rootOp d J hJ hd0 with hw
  have hQQ : Q * Q = Q := bandCut_mul_self
  have hQs : star Q = Q := isSelfAdjoint_bandCut
  have hYsQ : star Y * Q = 0 := by rw [← hQs, ← star_mul, hQY, star_zero]
  have hQYs : Q * star Y = star Y := by rw [← hQs, ← star_mul, hYQ]
  -- the bound of the graph
  set σ := 4 * ((ε₀ + J) / J * ((1 + (ε₀ + J) / δ) * s)) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hσ1 : σ ≤ 1 / 4 := by linarith
  have hrho : √((ε₀ + J) / J) * (4 * ((1 + (ε₀ + J) / δ) * s)) ≤ σ := by
    have h1 : √((ε₀ + J) / J) ≤ (ε₀ + J) / J := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right h1 hqs0]
  have hYn : ‖Y‖ ≤ σ := by
    have h1 := (hYF (fun _ ↦ 0) 0 (fun _ ↦ abs_zero.le) (by rwa [expConj_zero])).1.trans hrho
    rwa [expConj_zero] at h1
  obtain ⟨u, hus, huQ, hu2, hu1, huF, huM⟩ := exists_graph_root hQs hYQ hYn hσ1
  set g := star Y * Y with hg
  have hone : ‖(1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hQg : Q * g = g := by rw [hg, ← mul_assoc, hQYs]
  have hgQ : g * Q = g := by rw [hg, mul_assoc, hYQ]
  set v := 1 + u with hv
  set k := Q * K * (Q + Y) with hk
  have hQk : Q * k = k := by rw [hk, ← mul_assoc, ← mul_assoc, hQQ]
  have hkQ : k * Q = k := by rw [hk, mul_assoc, add_mul, hQQ, hYQ]
  obtain ⟨hZs, hZQ, hQh, hhQ, h3, hhk⟩ :=
    frame_algebra (e := (ε₀ : ℂ)) hQQ hQs hQY hYQ hus huQ hu2 hu1 hQk hkQ
  rw [← hv] at hZs hZQ
  rw [← hg, ← hv] at hQh hhQ h3 hhk
  set m := (ε₀ : ℂ) • Q + k with hm
  refine ⟨(Q + Y) * v, v * (1 + g) * m * v, hZs, hZQ, hQh, hhQ, fun ψ x ↦ ?_,
    fun F M hF h1 h2 ↦ ?_, fun 𝓜 h𝓜 hK hG ↦ ?_⟩
  · refine (hYH (v ψ) x).trans ?_
    exact congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) (DFunLike.congr_fun h3 ψ)
  · -- the bounds
    set α := expConj F M hF with hαdef
    have hαQ : α Q = Q := expConj_mulOp hF _
    obtain ⟨hαg2, hαu2⟩ := huF F M hF ((hYF _ _ _ h1).1.trans hrho) ((hYF _ _ _ h2).1.trans hrho)
    have hαg : ‖α g‖ ≤ σ / 4 := hαg2.trans (by nlinarith)
    have hαu : ‖α u‖ ≤ 2 * (σ / 4) := hαu2.trans (by nlinarith)
    have hαv : ‖α v‖ ≤ 5 / 4 := by
      rw [hv, map_add, map_one]
      exact (norm_add_le _ _).trans (by linarith)
    have hαg1 : ‖α (1 + g)‖ ≤ 17 / 16 := by
      rw [map_add, map_one]
      exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨h3, h4, h5⟩ := hYF F M hF h1
    refine ⟨?_, ?_, ?_⟩
    · have h5 : (Q + Y) * v - Q = Y * v + Q * u := by
        rw [hv]
        noncomm_ring
      rw [h5, map_add, map_mul, map_mul, hαQ]
      have h6 : ‖α Y * α v‖ ≤ σ * (5 / 4) := (norm_mul_le _ _).trans
        (mul_le_mul (h3.trans hrho) hαv (norm_nonneg _) hσ0)
      have h7 : ‖Q * α u‖ ≤ 1 * (2 * (σ / 4)) := (norm_mul_le _ _).trans
        (mul_le_mul norm_bandCut_le hαu (norm_nonneg _) zero_le_one)
      refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans ?_)
      linarith
    · rw [hhk, map_mul, map_mul, map_mul]
      have h6 : 0 ≤ (ε₀ + J) * s := by positivity
      refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul hαv hαg1 (norm_nonneg _) (by norm_num))) h4
          (norm_nonneg _) (by norm_num))) hαv (norm_nonneg _) (by positivity)).trans ?_)
      linarith only [h6]
    · -- the second order
      rw [hhk]
      exact norm_expConj_root_conj_le hF hc0.le hs0 (by positivity) hΛ hσ1 hαg2 hαu2 h4 h5
  · -- subalgebras
    have hQm' : Q ∈ 𝓜 := hG (fun t ↦ if t = ε₀ then 1 else 0) 1 _
    have hYm : Y ∈ 𝓜 := hYM 𝓜.toSubalgebra h𝓜 hK hG
    have hYs : star Y ∈ 𝓜 := star_mem hYm
    have hgm : g ∈ 𝓜 := 𝓜.mul_mem hYs hYm
    have hum : u ∈ 𝓜 := huM 𝓜 h𝓜 hYm
    have hvm : v ∈ 𝓜 := 𝓜.add_mem 𝓜.one_mem hum
    have h3 : Q + Y ∈ 𝓜 := 𝓜.add_mem hQm' hYm
    have hkm : k ∈ 𝓜 := 𝓜.mul_mem (𝓜.mul_mem hQm' hK) h3
    exact ⟨𝓜.mul_mem h3 hvm, 𝓜.mul_mem (𝓜.mul_mem (𝓜.mul_mem hvm (𝓜.add_mem 𝓜.one_mem hgm))
      (𝓜.add_mem (𝓜.smul_mem hQm' _) hkm)) hvm⟩

/-- **The second order for a sum of operators of different orders.** Only the leading operator `A₀`
occurs in the quadratic term, up to an error of a higher order. -/
theorem norm_second_order_sub_le (hJ : 0 < J) (hd0 : ∀ x, 0 ≤ d x) (hε : 0 ≤ ε₀) (hδ : 0 < δ)
    (hd : ∀ x, d x = ε₀ ∨ δ ≤ |d x - ε₀|) {A₀ A₁ A₂ : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {t t' : ℝ}
    {F : X → ℝ} {M : ℝ} (hF : ∀ x, |F x| ≤ M)
    (h₀ : ‖expConj F M hF (rootOp d J hJ hd0 * A₀ * rootOp d J hJ hd0)‖ ≤ s)
    (h₁ : ‖expConj F M hF (rootOp d J hJ hd0 * A₁ * rootOp d J hJ hd0)‖ ≤ t)
    (h₂ : ‖expConj F M hF (rootOp d J hJ hd0 * A₂ * rootOp d J hJ hd0)‖ ≤ t') (hts : t + t' ≤ s) :
    ‖expConj F M hF ((bandCut d ε₀ * (A₀ + (A₁ + A₂)) * bandCut d ε₀ -
        bandCut d ε₀ * (A₀ + (A₁ + A₂)) * bandInverse d ε₀ δ hδ hd * (A₀ + (A₁ + A₂)) *
          bandCut d ε₀) -
        (bandCut d ε₀ * A₀ * bandCut d ε₀ + bandCut d ε₀ * A₁ * bandCut d ε₀ -
          bandCut d ε₀ * A₀ * bandInverse d ε₀ δ hδ hd * A₀ * bandCut d ε₀))‖ ≤
      (ε₀ + J) * (t' + 3 * ((1 + (ε₀ + J) / δ) * (s * (t + t')))) := by
  have hc0 : 0 < ε₀ + J := by linarith
  have hs0 : 0 ≤ s := (norm_nonneg _).trans h₀
  have ht0 : 0 ≤ t := (norm_nonneg _).trans h₁
  have ht0' : 0 ≤ t' := (norm_nonneg _).trans h₂
  set q := 1 + (ε₀ + J) / δ with hq
  have hq0 : 0 ≤ q := by positivity
  set R := rootOp d J hJ hd0 with hR
  set Q := bandCut d ε₀ with hQ
  set S := mulOp (bandS d J ε₀) q (abs_bandS_le hJ hε hδ hd) with hS
  have hSn : ‖S‖ ≤ q := norm_mulOp_le _ _ _ hq0
  have h3 : R * (A₀ + (A₁ + A₂)) * R = R * A₀ * R + (R * A₁ * R + R * A₂ * R) := by
    simp only [mul_add, add_mul]
  have e1 : ∀ A, Q * A * Q = ((ε₀ + J : ℝ) : ℂ) • (Q * (R * A * R) * Q) :=
    fun A ↦ bandCut_mul_mul hJ hd0 hε A
  have e2 : ∀ A, Q * A * bandInverse d ε₀ δ hδ hd * A * Q =
      ((ε₀ + J : ℝ) : ℂ) • (Q * (R * A * R) * S * (R * A * R) * Q) :=
    fun A ↦ bandCut_mul_inverse_mul hJ hd0 hε hδ hd A A
  rw [e1 (A₀ + (A₁ + A₂)), e1 A₀, e1 A₁, e2 (A₀ + (A₁ + A₂)), e2 A₀, h3]
  set w₀ := R * A₀ * R
  set w₁ := R * A₁ * R
  set w₂ := R * A₂ * R
  have h4 : ((ε₀ + J : ℝ) : ℂ) • (Q * (w₀ + (w₁ + w₂)) * Q) -
      ((ε₀ + J : ℝ) : ℂ) • (Q * (w₀ + (w₁ + w₂)) * S * (w₀ + (w₁ + w₂)) * Q) -
        (((ε₀ + J : ℝ) : ℂ) • (Q * w₀ * Q) + ((ε₀ + J : ℝ) : ℂ) • (Q * w₁ * Q) -
          ((ε₀ + J : ℝ) : ℂ) • (Q * w₀ * S * w₀ * Q)) = ((ε₀ + J : ℝ) : ℂ) •
        (Q * (w₂ - (w₀ * S * (w₁ + w₂) + (w₁ + w₂) * S * (w₀ + (w₁ + w₂)))) * Q) := by
    simp only [← smul_sub, ← smul_add]
    congr 1
    noncomm_ring
  set α := expConj F M hF with hα
  have hαs : ∀ (z : ℂ) A, α (z • A) = z • α A := fun z A ↦ by
    rw [hα, expConj_eq, expConj_eq, mul_smul_comm, smul_mul_assoc]
  have hαQ : α Q = Q := expConj_mulOp hF _
  have hαS : α S = S := expConj_mulOp hF _
  rw [h4, hαs, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc0.le]
  refine mul_le_mul_of_nonneg_left ?_ hc0.le
  simp only [map_mul, map_sub, map_add, hαQ, hαS]
  have h12 : ‖α w₁ + α w₂‖ ≤ t + t' := (norm_add_le _ _).trans (add_le_add h₁ h₂)
  have h5 : ‖α w₀ + (α w₁ + α w₂)‖ ≤ 2 * s :=
    (norm_add_le _ _).trans ((add_le_add h₀ (h12.trans hts)).trans (by linarith))
  have h6 : ‖α w₀ * S * (α w₁ + α w₂)‖ ≤ s * q * (t + t') :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h₀ hSn
      (norm_nonneg _) hs0)) h12 (norm_nonneg _) (by positivity))
  have h7 : ‖(α w₁ + α w₂) * S * (α w₀ + (α w₁ + α w₂))‖ ≤ (t + t') * q * (2 * s) :=
    (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h12 hSn
      (norm_nonneg _) (by positivity))) h5 (norm_nonneg _) (by positivity))
  have h8 := (norm_sub_le (α w₂) (α w₀ * S * (α w₁ + α w₂) +
    (α w₁ + α w₂) * S * (α w₀ + (α w₁ + α w₂)))).trans
      (add_le_add h₂ ((norm_add_le _ _).trans (add_le_add h6 h7)))
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    norm_bandCut_le).trans ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      norm_bandCut_le).trans (h8.trans (le_of_eq (by ring))))))

end Frame

end LGT

end
