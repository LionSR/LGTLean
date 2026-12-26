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

/-- **The invariant graph over an isolated band.** Let `R = (d + J)^{-1/2}`, `‖R K R‖ ≤ s`, and
`8 (1 + (ε₀ + J) / δ) s ≤ 1`. There is an operator `Y` with `Q Y = 0`, `Y Q = Y` and
`(d + K) (Q + Y) ψ = (Q + Y) (ε₀ Q + Q K (Q + Y)) ψ`. If `α` is a conjugation with `e^F` and
`‖α (R K R)‖ ≤ s`, then `‖α Y‖ ≤ 4 √((ε₀ + J) / J) (1 + (ε₀ + J) / δ) s` and
`‖α (Q K (Q + Y))‖ ≤ 2 (ε₀ + J) s`. The operator `Y` lies in every closed subalgebra that contains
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
        ‖expConj F M hF (bandCut d ε₀ * K * (bandCut d ε₀ + Y))‖ ≤ 2 * ((ε₀ + J) * s)) ∧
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
  have hQS : Q * S = 0 := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change Q (S ψ) x = 0
    rw [bandCut_apply]
    split_ifs with h
    · change ((bandS d J ε₀ x : ℝ) : ℂ) * ψ x = 0
      rw [bandS, ite_eq_left h, Complex.ofReal_zero, zero_mul]
    · rfl)
  have hQT : Q * T = 0 := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change Q (T ψ) x = 0
    rw [bandCut_apply]
    split_ifs with h
    · change ((bandT d J ε₀ x : ℝ) : ℂ) * ψ x = 0
      rw [bandT, ite_eq_left h, Complex.ofReal_zero, zero_mul]
    · rfl)
  have hRQ : (c : ℂ) • (R * Q) = Q := ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ by
    change (c : ℂ) * (((√(d x + J))⁻¹ : ℝ) * Q ψ x) = Q ψ x
    rw [bandCut_apply]
    split_ifs with h
    · rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hcpos.ne', Complex.ofReal_one,
        one_mul]
    · rw [mul_zero, mul_zero])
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
    constructor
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

/-- **An orthonormal frame of an isolated band.** Let `R = (d + J)^{-1/2}`, `‖R K R‖ ≤ s`, and
`16 ((ε₀ + J) / J) (1 + (ε₀ + J) / δ) s ≤ 1`, and let `Q` be the projection on the functions
supported where `d = ε₀`. There are operators `Z` and `h` with `Z* Z = Q`, `Z Q = Z`,
`Q h = h = h Q` and `(d + K) Z ψ = Z h ψ`. If `α` is a conjugation with `e^F` such that
`‖α (R K R)‖ ≤ s` and the same holds for `-F`, then `‖α Z‖ ≤ 2` and
`‖α (h - ε₀ Q)‖ ≤ 4 (ε₀ + J) s`; for `F = 0` these are bounds of the norms. The operators `Z` and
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
        ‖expConj F M hF Z‖ ≤ 2 ∧
        ‖expConj F M hF (h - (ε₀ : ℂ) • bandCut d ε₀)‖ ≤ 4 * ((ε₀ + J) * s)) ∧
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
  have hrho : √((ε₀ + J) / J) * (4 * ((1 + (ε₀ + J) / δ) * s)) ≤ 1 / 4 := by
    have h1 : √((ε₀ + J) / J) ≤ (ε₀ + J) / J := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right h1 hqs0]
  set g := star Y * Y with hg
  have hone : ‖(1 : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hgF : ∀ (F : X → ℝ) (M : ℝ) (hF : ∀ x, |F x| ≤ M), ‖expConj F M hF w‖ ≤ s →
      ‖expConj (fun x ↦ -F x) M (abs_neg_le hF) w‖ ≤ s → ‖expConj F M hF g‖ ≤ 1 / 16 :=
    fun F M hF h1 h2 ↦ by
      rw [hg, map_mul]
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star_expConj]
      refine (mul_le_mul ((hYF _ _ _ h2).1.trans hrho) ((hYF _ _ _ h1).1.trans hrho)
        (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hF0 : ∀ A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ),
      expConj (fun _ ↦ (0 : ℝ)) 0 (fun _ ↦ abs_zero.le) A = A := fun A ↦
    ext_ketL2_apply fun x y ↦ by
      rw [expConj_ketL2_apply, sub_self, Real.exp_zero, Complex.ofReal_one, one_mul]
  have hg0 : ‖g‖ ≤ 1 / 16 := by
    have h1 := hgF (fun _ ↦ 0) 0 (fun _ ↦ abs_zero.le) (by rwa [hF0])
      (by simp only [neg_zero]; rwa [hF0])
    rwa [hF0] at h1
  have hQg : Q * g = g := by rw [hg, ← mul_assoc, hQYs]
  have hgQ : g * Q = g := by rw [hg, mul_assoc, hYQ]
  have hgs : star g = g := by rw [hg, star_mul, star_star]
  obtain ⟨u, hu1, hu2, -, huM⟩ := exists_inverse_root hone hg0
  have huQ : Q * u = u * Q := by
    refine huM {u | Q * u = u * Q} (isClosed_eq (by fun_prop) (by fun_prop)) (by simp)
      fun u hu _ ↦ ?_
    have h3 : Commute Q u := hu
    have h4 : Commute Q (1 + u) := (Commute.one_right Q).add_right h3
    have h5 : Commute Q g := hQg.trans hgQ.symm
    exact (((h3.mul_right h3).add_right (h5.mul_right (h4.mul_right h4))).smul_right
      (-(1 / 2) : ℂ))
  have hus : star u = u := by
    refine (huM {u | star u = u ∧ g * u = u * g} ((isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))) (by simp) fun u hu _ ↦ ?_).1
    have h3 : Commute g u := hu.2
    have h4 : Commute g (1 + u) := (Commute.one_right g).add_right h3
    have h5 : Commute g ((1 + u) * (1 + u)) := h4.mul_right h4
    refine ⟨?_, ((h3.mul_right h3).add_right ((Commute.refl g).mul_right h5)).smul_right
      (-(1 / 2) : ℂ)⟩
    rw [rootMap, star_smul, star_add, star_mul, star_mul, star_mul, star_add, star_one, hu.1, hgs,
      ← h5.eq]
    congr 1
    norm_num
  set v := 1 + u with hv
  have hvs : star v = v := by rw [hv, star_add, star_one, hus]
  have hvQ : v * Q = Q * v := by rw [hv, add_mul, mul_add, one_mul, mul_one, huQ]
  have hvg : (1 + g) * v = v * (1 + g) := by
    have h1 : Commute g u := hu2
    exact ((Commute.one_left (1 + u)).add_left ((Commute.one_right g).add_right h1)).eq
  have hinv : v * (v * (1 + g)) = 1 := by
    rw [← hvg, ← mul_assoc, ← hvg, mul_assoc]
    exact hu1
  set k := Q * K * (Q + Y) with hk
  have hQk : Q * k = k := by rw [hk, ← mul_assoc, ← mul_assoc, hQQ]
  have hkQ : k * Q = k := by rw [hk, mul_assoc, add_mul, hQQ, hYQ]
  set m := (ε₀ : ℂ) • Q + k with hm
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
  have hhk : v * (1 + g) * m * v - (ε₀ : ℂ) • Q = v * (1 + g) * k * v := by
    have h1 : v * (1 + g) * Q * v = Q := by
      calc _ = v * ((1 + g) * Q) * v := by simp only [mul_assoc]
        _ = v * Q * ((1 + g) * v) := by rw [← hQg1]; simp only [mul_assoc]
        _ = Q * (v * (v * (1 + g))) := by rw [hvQ, hvg, mul_assoc]
        _ = Q := by rw [hinv, mul_one]
    rw [hm, mul_add (v * (1 + g)) _ k, add_mul _ _ v, mul_smul_comm, smul_mul_assoc, h1,
      add_sub_cancel_left]
  refine ⟨(Q + Y) * v, v * (1 + g) * m * v, hZs, ?_, ?_, ?_, fun ψ x ↦ ?_,
    fun F M hF h1 h2 ↦ ?_, fun 𝓜 h𝓜 hK hG ↦ ?_⟩
  · rw [mul_assoc, hvQ, ← mul_assoc, hZQ]
  · calc _ = Q * v * (1 + g) * m * v := by simp only [mul_assoc]
      _ = v * (Q * (1 + g)) * m * v := by rw [← hvQ]; simp only [mul_assoc]
      _ = v * (1 + g) * (Q * m) * v := by rw [hQg1]; simp only [mul_assoc]
      _ = _ := by rw [hQm]
  · calc _ = v * (1 + g) * m * (v * Q) := by simp only [mul_assoc]
      _ = v * (1 + g) * (m * Q) * v := by rw [hvQ]; simp only [mul_assoc]
      _ = _ := by rw [hmQ]
  · refine (hYH (v ψ) x).trans ?_
    have h3 : (Q + Y) * m * v = (Q + Y) * v * (v * (1 + g) * m * v) := by
      calc _ = (Q + Y) * (v * (v * (1 + g))) * m * v := by rw [hinv, mul_one]
        _ = _ := by simp only [mul_assoc]
    exact congrArg (fun φ : ℓ²(X, ℂ) ↦ φ x) (DFunLike.congr_fun h3 ψ)
  · -- the bounds
    set α := expConj F M hF with hαdef
    have hαs : ∀ (z : ℂ) A, α (z • A) = z • α A := fun z A ↦ by
      rw [hαdef, expConj_eq, expConj_eq, mul_smul_comm, smul_mul_assoc]
    have hαQ : α Q = Q := expConj_mulOp hF _
    have hαg : ‖α g‖ ≤ 1 / 16 := hgF F M hF h1 h2
    have hαu : ‖α u‖ ≤ 1 / 4 := by
      refine huM {u | ‖α u‖ ≤ 1 / 4} (isClosed_le (continuous_expConj hF).norm continuous_const)
        (by simp) fun u hu _ ↦ ?_
      have h4 : α (rootMap g u) = rootMap (α g) (α u) := by
        simp only [rootMap, hαs, map_mul, map_add, map_one]
      change ‖α (rootMap g u)‖ ≤ _
      rw [h4]
      exact norm_rootMap_le hone hαg hu
    have hαv : ‖α v‖ ≤ 5 / 4 := by
      rw [hv, map_add, map_one]
      exact (norm_add_le _ _).trans (by linarith)
    have hαg1 : ‖α (1 + g)‖ ≤ 17 / 16 := by
      rw [map_add, map_one]
      exact (norm_add_le _ _).trans (by linarith)
    obtain ⟨h3, h4⟩ := hYF F M hF h1
    constructor
    · rw [map_mul, map_add, hαQ]
      have h5 : ‖Q + α Y‖ ≤ 5 / 4 := (norm_add_le _ _).trans
        (by linarith [norm_bandCut_le (d := d) (ε₀ := ε₀), h3.trans hrho])
      exact (norm_mul_le _ _).trans ((mul_le_mul h5 hαv (norm_nonneg _) (by norm_num)).trans
        (by norm_num))
    · rw [hhk, map_mul, map_mul, map_mul]
      have h6 : 0 ≤ (ε₀ + J) * s := by positivity
      refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul hαv hαg1 (norm_nonneg _) (by norm_num))) h4
          (norm_nonneg _) (by norm_num))) hαv (norm_nonneg _) (by positivity)).trans ?_)
      nlinarith
  · -- subalgebras
    have hQm' : Q ∈ 𝓜 := hG (fun t ↦ if t = ε₀ then 1 else 0) 1 _
    have hYm : Y ∈ 𝓜 := hYM 𝓜.toSubalgebra h𝓜 hK hG
    have hYs : star Y ∈ 𝓜 := star_mem hYm
    have hgm : g ∈ 𝓜 := 𝓜.mul_mem hYs hYm
    have hum : u ∈ 𝓜 := huM 𝓜 h𝓜 𝓜.zero_mem fun u hu _ ↦ by
      have h3 : 1 + u ∈ 𝓜 := 𝓜.add_mem 𝓜.one_mem hu
      exact 𝓜.smul_mem (𝓜.add_mem (𝓜.mul_mem hu hu)
        (𝓜.mul_mem hgm (𝓜.mul_mem h3 h3))) _
    have hvm : v ∈ 𝓜 := 𝓜.add_mem 𝓜.one_mem hum
    have h3 : Q + Y ∈ 𝓜 := 𝓜.add_mem hQm' hYm
    have hkm : k ∈ 𝓜 := 𝓜.mul_mem (𝓜.mul_mem hQm' hK) h3
    exact ⟨𝓜.mul_mem h3 hvm, 𝓜.mul_mem (𝓜.mul_mem (𝓜.mul_mem hvm (𝓜.add_mem 𝓜.one_mem hgm))
      (𝓜.add_mem (𝓜.smul_mem hQm' _) hkm)) hvm⟩

end Frame

end LGT

end
