/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Spectral.Filter.Gaussian.GroundEstimate

/-!
# The Gaussian filter between two Hamiltonians, with a gap on the range of a projection

Let `H`, `H'` be Hermitian matrices, `P` a projection that commutes with `H` and `P'` one that
commutes with `H'`, and let `W` satisfy `P' W = W P`. Then the filter

`M = ∫ e^{i t H'} W e^{-i t H} g(t) dt`

does not change if `H` is replaced by `H + λ (1 - P)` and `H'` by `H' + λ (1 - P')`, for every `λ`
(`GaussianFilter.gaussianIntertwinerTruncated_add_smul`). For large `λ` a gap of `H` **on the range
of `P`** is one of `H + λ (1 - P)` on all vectors
(`GaussianFilter.exists_posSemidef_add_smul_one_sub`). So the two-sided estimate of the filter on
the ground vectors holds with the gaps on the ranges of `P` and `P'` only, and `λ` enters no
constant (`GaussianFilter.gaussianIntertwinerTruncated_two_sided_of_gap_on_range`).

The statements belong in QICLean.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal ComplexOrder

noncomputable section

namespace GaussianFilter

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A penalty that the operator intertwines drops out of the filter.** -/
theorem gaussianIntertwinerTruncated_add_smul (h : ℝ≥0) (T : ℝ) {H' H R' R W : Matrix n n ℂ}
    (hc' : Commute H' R') (hc : Commute H R) (hW : R' * W = W * R) (l : ℂ) :
    gaussianIntertwinerTruncated h T (H' + l • R') (H + l • R) W =
      gaussianIntertwinerTruncated h T H' H W := by
  have h1 : ∀ t : ℝ, hermitianUnitaryPath (l • R') t * W = W * hermitianUnitaryPath (l • R) t :=
    fun t ↦ by
      let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
      have h2 : SemiconjBy W (t • (Complex.I • l • R)) (t • (Complex.I • l • R')) := by
        change W * (t • (Complex.I • l • R)) = t • (Complex.I • l • R') * W
        simp only [Matrix.mul_smul, Matrix.smul_mul, hW]
      exact h2.exp_right.eq.symm
  unfold gaussianIntertwinerTruncated
  congr 1
  funext t
  rw [hermitianUnitaryPath_add_of_commute _ _ (hc'.smul_right l),
    hermitianUnitaryPath_add_of_commute _ _ (hc.smul_right l)]
  have h3 : hermitianUnitaryPath (l • R) t * hermitianUnitaryPath (l • R) (-t) = 1 := by
    rw [← hermitianUnitaryPath_add, add_neg_cancel, hermitianUnitaryPath_zero]
  have h4 : Commute (hermitianUnitaryPath H (-t)) (hermitianUnitaryPath (l • R) (-t)) := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (Matrix n n ℂ)
    unfold hermitianUnitaryPath
    exact (((hc.smul_right l).smul_left _).smul_right _ |>.smul_left _ |>.smul_right _).exp
  calc _ = hermitianUnitaryPath H' t * (hermitianUnitaryPath (l • R') t * W) *
          (hermitianUnitaryPath H (-t) * hermitianUnitaryPath (l • R) (-t)) := by
        simp only [Matrix.mul_assoc]
    _ = hermitianUnitaryPath H' t * W *
          (hermitianUnitaryPath (l • R) t * hermitianUnitaryPath (l • R) (-t)) *
          hermitianUnitaryPath H (-t) := by
        rw [h1, h4.eq]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h3, Matrix.mul_one]

/-- **A gap on the range of a projection is a gap on all vectors, with a penalty.** Let `P` be a
projection that commutes with the Hermitian matrix `H`, and let `Ψ` be a vector in its range with
`⟨v, H v⟩ ≥ E ‖v‖² + Δ (‖v‖² - |⟨Ψ, v⟩|²)` for all `v` in the range. Then
`H + λ (1 - P) ≥ E + Δ (1 - |Ψ⟩⟨Ψ|)` for large `λ`. -/
theorem exists_posSemidef_add_smul_one_sub {H P : Matrix n n ℂ} (hH : H.IsHermitian)
    (hP : IsStarProjection P) (hc : Commute H P) {E₀ Δ : ℝ} {Ψ : EuclideanSpace ℂ n}
    (hPΨ : toEuclideanLin P Ψ = Ψ)
    (hgap : ∀ v, toEuclideanLin P v = v → Δ * (‖v‖ ^ 2 - ‖⟪Ψ, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2) :
    ∃ l₀ : ℝ, ∀ l : ℝ, l₀ ≤ l → (H + (l : ℂ) • (1 - P) - (E₀ : ℂ) • 1 -
      (Δ : ℂ) • (1 - vecMulVec (WithLp.ofLp Ψ) (star (WithLp.ofLp Ψ)))).PosSemidef := by
  refine ⟨‖H‖ + E₀ + Δ, fun l hl ↦ ?_⟩
  have hPh : P.IsHermitian := hP.isSelfAdjoint
  have hH' : (H + (l : ℂ) • (1 - P)).IsHermitian :=
    hH.add ((isHermitian_one.sub hPh).smul (Complex.conj_ofReal l))
  refine (hH'.posSemidef_gap_iff E₀ Δ Ψ).2 fun v ↦ ?_
  have hsP := isSymmetric_toEuclideanLin_iff.2 hPh
  set a := toEuclideanLin P v
  set c := v - a
  have hv : v = a + c := (add_sub_cancel a v).symm
  have ha : toEuclideanLin P a = a := by
    change toEuclideanLin P (toEuclideanLin P v) = _
    rw [← toEuclideanLin_mul_apply, hP.isIdempotentElem.eq]
  have hc0 : toEuclideanLin P c = 0 := by rw [map_sub, ha]; exact sub_self a
  have hPH (x : EuclideanSpace ℂ n) :
      toEuclideanLin P (toEuclideanLin H x) = toEuclideanLin H (toEuclideanLin P x) := by
    rw [← toEuclideanLin_mul_apply, ← toEuclideanLin_mul_apply, hc.eq]
  have horth (x y : EuclideanSpace ℂ n) (hx : toEuclideanLin P x = x)
      (hy : toEuclideanLin P y = 0) : ⟪x, y⟫_ℂ = 0 := by
    rw [← hx, hsP x y, hy, inner_zero_right]
  have horth' (x y : EuclideanSpace ℂ n) (hx : toEuclideanLin P x = x)
      (hy : toEuclideanLin P y = 0) : ⟪y, x⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth x y hx hy, map_zero]
  have h1 : ⟪Ψ, v⟫_ℂ = ⟪Ψ, a⟫_ℂ := by rw [hv, inner_add_right, horth Ψ c hPΨ hc0, add_zero]
  have h2 : ‖v‖ ^ 2 = ‖a‖ ^ 2 + ‖c‖ ^ 2 := by
    rw [hv, @norm_add_sq ℂ, horth a c ha hc0]
    simp
  have hHa : toEuclideanLin P (toEuclideanLin H a) = toEuclideanLin H a := by rw [hPH, ha]
  have hHc : toEuclideanLin P (toEuclideanLin H c) = 0 := by rw [hPH, hc0, map_zero]
  have h3 : ⟪v, toEuclideanLin H v⟫_ℂ =
      ⟪a, toEuclideanLin H a⟫_ℂ + ⟪c, toEuclideanLin H c⟫_ℂ := by
    rw [hv, map_add, inner_add_left, inner_add_right, inner_add_right, horth a _ ha hHc,
      horth' _ c hHa hc0]
    ring
  have h4 : ⟪v, toEuclideanLin (1 - P) v⟫_ℂ = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    have h5 : toEuclideanLin (1 - P) v = c := by
      rw [map_sub, LinearMap.sub_apply, toLpLin_one]
      rfl
    rw [h5, hv, inner_add_left, horth a c ha hc0, zero_add, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h5 : -(‖H‖ * ‖c‖ ^ 2) ≤ (⟪c, toEuclideanLin H c⟫_ℂ).re := by
    refine (abs_le.1 ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))).1
    have h6 : ‖toEuclideanLin H c‖ ≤ ‖H‖ * ‖c‖ := H.l2_opNorm_mulVec c
    calc _ ≤ ‖c‖ * (‖H‖ * ‖c‖) := mul_le_mul_of_nonneg_left h6 (norm_nonneg _)
      _ = _ := by ring
  have h6 := hgap a ha
  rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
    inner_smul_right, h3, h4, h1, h2, Complex.add_re, Complex.add_re, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  have h7 : 0 ≤ (l - (‖H‖ + E₀ + Δ)) * ‖c‖ ^ 2 := mul_nonneg (sub_nonneg.2 hl) (sq_nonneg _)
  nlinarith

/-- **The two-sided estimate of the filter with gaps on the ranges of two projections.** Let `Ψ` be
a unit eigenvector of `H` in the range of the projection `P`, with the gap `Δ` on this range, and
`Φ` one of `H'` with the same eigenvalue in the range of `P'`, with the gap `Δ` on that range. If
`P' W = W P`, the filter maps `Ψ` to `z Φ` and its adjoint maps `Φ` to `z̄ Ψ`, `z = ⟨Φ, W Ψ⟩`, with
the error of `gaussianIntertwinerTruncated_two_sided_ground_estimate`. -/
theorem gaussianIntertwinerTruncated_two_sided_of_gap_on_range (h : ℝ≥0) {T : ℝ} (hT : 0 ≤ T)
    {H' H P' P : Matrix n n ℂ} (hH' : H'.IsHermitian) (hH : H.IsHermitian)
    (hP' : IsStarProjection P') (hP : IsStarProjection P) (hc' : Commute H' P') (hc : Commute H P)
    {W : Matrix n n ℂ} (hW : P' * W = W * P) {E₀ Δ : ℝ} {Ψ Φ : EuclideanSpace ℂ n}
    (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (hHΨ : toEuclideanLin H Ψ = (E₀ : ℂ) • Ψ)
    (hH'Φ : toEuclideanLin H' Φ = (E₀ : ℂ) • Φ) (hPΨ : toEuclideanLin P Ψ = Ψ)
    (hP'Φ : toEuclideanLin P' Φ = Φ) (hΔ : 0 < Δ)
    (hgap : ∀ v, toEuclideanLin P v = v → Δ * (‖v‖ ^ 2 - ‖⟪Ψ, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin H v⟫_ℂ).re - E₀ * ‖v‖ ^ 2)
    (hgap' : ∀ v, toEuclideanLin P' v = v → Δ * (‖v‖ ^ 2 - ‖⟪Φ, v⟫_ℂ‖ ^ 2) ≤
      (⟪v, toEuclideanLin H' v⟫_ℂ).re - E₀ * ‖v‖ ^ 2) :
    let z := ⟪Φ, toEuclideanLin W Ψ⟫_ℂ
    let ε := (Real.exp (-(h : ℝ) * Δ ^ 2 / 2) +
      2 * Real.exp (-T ^ 2 / (2 * (h : ℝ)))) * ‖W‖
    ‖toEuclideanLin (gaussianIntertwinerTruncated h T H' H W) Ψ - z • Φ‖ ≤ ε ∧
      ‖toEuclideanLin (gaussianIntertwinerTruncated h T H' H W)ᴴ Φ - star z • Ψ‖ ≤ ε := by
  obtain ⟨l₁, h1⟩ := exists_posSemidef_add_smul_one_sub hH hP hc hPΨ hgap
  obtain ⟨l₂, h2⟩ := exists_posSemidef_add_smul_one_sub hH' hP' hc' hP'Φ hgap'
  set l := max l₁ l₂
  have hherm {A Q : Matrix n n ℂ} (hA : A.IsHermitian) (hQ : IsStarProjection Q) :
      (A + (l : ℂ) • (1 - Q)).IsHermitian :=
    hA.add ((isHermitian_one.sub hQ.isSelfAdjoint).smul (Complex.conj_ofReal l))
  have heig {A Q : Matrix n n ℂ} {v : EuclideanSpace ℂ n}
      (hA : toEuclideanLin A v = (E₀ : ℂ) • v) (hQ : toEuclideanLin Q v = v) :
      (A + (l : ℂ) • (1 - Q)) *ᵥ WithLp.ofLp v = (E₀ : ℂ) • WithLp.ofLp v := by
    refine congrArg WithLp.ofLp
      (show toEuclideanLin (A + (l : ℂ) • (1 - Q)) v = (E₀ : ℂ) • v from ?_)
    rw [map_add, map_smul, map_sub, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, toLpLin_one, LinearMap.id_apply, hQ, sub_self, smul_zero, add_zero, hA]
  have h3 := gaussianIntertwinerTruncated_two_sided_ground_estimate h hT (hherm hH' hP')
    (hherm hH hP) W hΨ hΦ (heig hHΨ hPΨ) (heig hH'Φ hP'Φ) (h1 l (le_max_left _ _))
    (h2 l (le_max_right _ _)) hΔ
  rwa [gaussianIntertwinerTruncated_add_smul h T ((Commute.one_right _).sub_right hc')
    ((Commute.one_right _).sub_right hc)
    (by rw [Matrix.sub_mul, Matrix.mul_sub, hW, Matrix.one_mul, Matrix.mul_one])] at h3

end GaussianFilter

end
