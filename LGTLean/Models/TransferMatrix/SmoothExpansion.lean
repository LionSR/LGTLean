/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TransferMatrix.Smoothing
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The smoothing of an integrable function of the links is continuously differentiable

Setting: functions `h` on `SU(N)^L`, for a finite set `L` of links, with the normalized Haar
measure, and their smoothing

`(smooth δ h)(Y) = m_δ⁻¹ ∫ ρ_δ(Y V⁻¹) h(V) dV`

at a scale `δ`, a function of a family `Y` of complex `N × N` matrices
(`LGTLean/Models/TransferMatrix/Smoothing.lean`). The gradient of a function along the left action
of the group is `groupGrad`, with values in the families of traceless skew-Hermitian matrices, and
`⟨X, Y⟩ = ∑_l Re tr(X_l† Y_l)` (`innF`).

For integrable `h` the file proves that `φ = smooth δ h` is `C¹`, and that there are constants
`A₀` and `C(η)`, which depend on `δ` but not on `h`, such that `‖groupGrad φ(U)‖ ≤ A₀ ‖h‖₁` and,
for every `η > 0` and all `U, V ∈ SU(N)^L`,

`|φ(V U) - φ(U) - ⟨groupGrad φ(U), V⟩| ≤ A₀ ‖h‖₁ (η |V| + C(η) |V|²)`, `|V| = ∑_l ‖V_l - 1‖`.

Since the measure is a probability measure, `‖h‖₁ ≤ ‖h‖₂`, and the estimates are uniform over the
unit ball of `L²`.

*Idea of the proof.* One may differentiate under the integral. The kernel and its derivative are
uniformly continuous on a compact set, and `h` enters only through the integral of `|h|`.

## Main results

* `LGT.TransferMatrix.contDiff_integral_mul`, `LGT.TransferMatrix.contDiff_smooth`,
  `LGT.TransferMatrix.exists_smooth_expansion`
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

section Parametric

variable {Ω E : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [SecondCountableTopology Ω] [MeasurableSpace Ω] [BorelSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Φ : Ω × E → ℝ}
  {Φ' : Ω × E → E →L[ℝ] ℝ} {h : Ω → ℝ}

/-- Two continuous functions of `(z, Y)`, with `z` in a compact space, are bounded for `Y` in the
closed ball of radius one about `Y₀`. -/
theorem exists_local_bound (hΦ : Continuous Φ) (hΦ' : Continuous Φ') (Y₀ : E) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ∀ Y ∈ Metric.closedBall Y₀ 1, ‖Φ (z, Y)‖ ≤ M ∧ ‖Φ' (z, Y)‖ ≤ M := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hK : IsCompact ((univ : Set Ω) ×ˢ Metric.closedBall Y₀ 1) :=
    isCompact_univ.prod (isCompact_closedBall Y₀ 1)
  obtain ⟨M₁, h1⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  obtain ⟨M₂, h2⟩ := hK.exists_bound_of_continuousOn hΦ'.continuousOn
  exact ⟨max 0 (max M₁ M₂), le_max_left _ _, fun z Y hY ↦
    ⟨(h1 (z, Y) ⟨mem_univ _, hY⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h2 (z, Y) ⟨mem_univ _, hY⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩

theorem aestronglyMeasurable_smul_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] {Ψ : Ω × E → F} (hΨ : Continuous Ψ) (hh : Integrable h P) (Y : E) :
    AEStronglyMeasurable (fun z ↦ h z • Ψ (z, Y)) P := by
  have h1 : Continuous fun z ↦ Ψ (z, Y) := hΨ.comp (continuous_id.prodMk continuous_const)
  exact hh.aestronglyMeasurable.smul h1.aestronglyMeasurable

theorem integrable_smul_param {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [SecondCountableTopology F] {Ψ : Ω × E → F} (hΨ : Continuous Ψ) (hh : Integrable h P) {Y : E}
    {M : ℝ} (hM : ∀ z, ‖Ψ (z, Y)‖ ≤ M) : Integrable (fun z ↦ h z • Ψ (z, Y)) P :=
  (hh.norm.mul_const M).mono' (aestronglyMeasurable_smul_param hΨ hh Y)
    (Eventually.of_forall fun z ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM z) (norm_nonneg _))

/-- Differentiation under the integral: if `Φ(z, ·)` has the derivative `Φ'(z, ·)`, with `Φ` and
`Φ'` jointly continuous and `z` in a compact space, and `h` is integrable, then
`Y ↦ ∫ h(z) Φ(z, Y) dz` has the derivative `∫ h(z) Φ'(z, Y) dz`. -/
theorem hasFDerivAt_integral_smul (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (hd : ∀ z Y, HasFDerivAt (fun Y ↦ Φ (z, Y)) (Φ' (z, Y)) Y) (hh : Integrable h P) (Y₀ : E) :
    HasFDerivAt (fun Y ↦ ∫ z, h z • Φ (z, Y) ∂P) (∫ z, h z • Φ' (z, Y₀) ∂P) Y₀ := by
  obtain ⟨M, hM0, hM⟩ := exists_local_bound hΦ hΦ' Y₀
  have hY₀ : Y₀ ∈ Metric.closedBall Y₀ 1 := Metric.mem_closedBall_self zero_le_one
  have h1 : Integrable (fun z ↦ h z • Φ (z, Y₀)) P :=
    integrable_smul_param hΦ hh fun z ↦ (hM z Y₀ hY₀).1
  have h2 : ∀ᵐ z ∂P, ∀ Y ∈ Metric.closedBall Y₀ 1, ‖h z • Φ' (z, Y)‖ ≤ ‖h z‖ * M :=
    Eventually.of_forall fun z Y hY ↦ by
      rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM z Y hY).2 (norm_nonneg _)
  have h3 : ∀ᵐ z ∂P, ∀ Y ∈ Metric.closedBall Y₀ 1,
      HasFDerivAt (fun Y ↦ h z • Φ (z, Y)) (h z • Φ' (z, Y)) Y :=
    Eventually.of_forall fun z Y _ ↦ (hd z Y).const_smul (h z)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := P)
    (F := fun Y z ↦ h z • Φ (z, Y)) (F' := fun Y z ↦ h z • Φ' (z, Y))
    (bound := fun z ↦ ‖h z‖ * M) (Metric.closedBall_mem_nhds Y₀ one_pos)
    (Eventually.of_forall (aestronglyMeasurable_smul_param hΦ hh)) h1
    (aestronglyMeasurable_smul_param hΦ' hh Y₀) h2 (hh.norm.mul_const M) h3

/-- For integrable `h` and jointly continuous `Φ`, `Φ'` on a compact space times `E`, the map
`Y ↦ ∫ h(z) Φ'(z, Y) dz` is continuous. -/
theorem continuous_integral_smul (hΦ : Continuous Φ) (hΦ' : Continuous Φ') (hh : Integrable h P) :
    Continuous fun Y ↦ ∫ z, h z • Φ' (z, Y) ∂P :=
  continuous_iff_continuousAt.2 fun Y₀ ↦ by
    obtain ⟨M, hM0, hM⟩ := exists_local_bound hΦ hΦ' Y₀
    have h1 : ∀ᶠ Y in 𝓝 Y₀, ∀ᵐ z ∂P, ‖h z • Φ' (z, Y)‖ ≤ ‖h z‖ * M := by
      filter_upwards [Metric.closedBall_mem_nhds Y₀ one_pos] with Y hY
      exact Eventually.of_forall fun z ↦ by
        rw [norm_smul]; exact mul_le_mul_of_nonneg_left (hM z Y hY).2 (norm_nonneg _)
    have h2 : ∀ᵐ z ∂P, ContinuousAt (fun Y ↦ h z • Φ' (z, Y)) Y₀ :=
      Eventually.of_forall fun z ↦ by
        have : Continuous fun Y ↦ Φ' (z, Y) := hΦ'.comp (continuous_const.prodMk continuous_id)
        exact (this.const_smul (h z)).continuousAt
    exact continuousAt_of_dominated (μ := P) (F := fun Y z ↦ h z • Φ' (z, Y))
      (bound := fun z ↦ ‖h z‖ * M)
      (Eventually.of_forall (aestronglyMeasurable_smul_param hΦ' hh)) h1 (hh.norm.mul_const M) h2

/-- Let `Φ(z, Y)` and its derivative in `Y` be jointly continuous, with `z` in a compact space,
and let `h` be integrable. Then `Y ↦ ∫ h(z) Φ(z, Y) dz` is `C¹`, and its derivative is the
integral of `h(z)` times the derivative of `Φ(z, ·)`. -/
theorem contDiff_integral_mul (hΦ : Continuous Φ) (hΦ' : Continuous Φ')
    (hd : ∀ z Y, HasFDerivAt (fun Y ↦ Φ (z, Y)) (Φ' (z, Y)) Y) (hh : Integrable h P) :
    ContDiff ℝ 1 (fun Y ↦ ∫ z, h z * Φ (z, Y) ∂P) ∧
      ∀ Y X, fderiv ℝ (fun Y ↦ ∫ z, h z * Φ (z, Y) ∂P) Y X = ∫ z, h z * Φ' (z, Y) X ∂P := by
  have h1 := hasFDerivAt_integral_smul hΦ hΦ' hd hh
  have hfd : fderiv ℝ (fun Y ↦ ∫ z, h z • Φ (z, Y) ∂P) = fun Y ↦ ∫ z, h z • Φ' (z, Y) ∂P :=
    funext fun Y ↦ (h1 Y).fderiv
  have h2 : ContDiff ℝ 1 fun Y ↦ ∫ z, h z • Φ (z, Y) ∂P :=
    contDiff_one_iff_fderiv.2 ⟨fun Y ↦ (h1 Y).differentiableAt, by
      rw [hfd]; exact continuous_integral_smul hΦ hΦ' hh⟩
  refine ⟨h2, fun Y X ↦ ?_⟩
  obtain ⟨M, hM0, hM⟩ := exists_local_bound hΦ hΦ' Y
  have h3 : Integrable (fun z ↦ h z • Φ' (z, Y)) P := integrable_smul_param hΦ' hh fun z ↦
    (hM z Y (Metric.mem_closedBall_self zero_le_one)).2
  have h4 := ContinuousLinearMap.integral_apply h3 X
  exact (DFunLike.congr_fun (congrFun hfd Y) X).trans h4

end Parametric

open Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-- The kernel `(V, Y) ↦ ρ_δ(Y V†)` as a function of two families of complex matrices. -/
def bumpPair (δ : ℝ) (p : (L → Matrix n n ℂ) × (L → Matrix n n ℂ)) : ℝ :=
  bumpKernel δ fun l ↦ p.2 l * (p.1 l)ᴴ

theorem contDiff_bumpPair (δ : ℝ) : ContDiff ℝ 1 (bumpPair (n := n) (L := L) δ) := by
  have h1 : ∀ l, ContDiff ℝ 1 fun p : (L → Matrix n n ℂ) × (L → Matrix n n ℂ) ↦ p.1 l :=
    fun l ↦ contDiff_pi.1 contDiff_fst l
  have h2 : ∀ l, ContDiff ℝ 1 fun p : (L → Matrix n n ℂ) × (L → Matrix n n ℂ) ↦ p.2 l :=
    fun l ↦ contDiff_pi.1 contDiff_snd l
  exact (contDiff_bumpKernel δ).comp
    (contDiff_pi.2 fun l ↦ (h2 l).mul (contDiff_conjTranspose (h1 l)))

theorem bumpPair_eq (δ : ℝ) (V : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    bumpPair δ (coeLinks V, Y) = bumpKernel δ (biAct 1 V Y) := by
  rw [bumpPair]
  congr 1
  funext l
  change _ = 1 * Y l * (V l : Matrix n n ℂ)ᴴ
  rw [Matrix.one_mul]; rfl

/-- The derivative of `Y ↦ ρ_δ(Y V†)` at a family `V` of group elements. -/
def bumpPairDeriv (δ : ℝ) (q : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ)) :
    (L → Matrix n n ℂ) →L[ℝ] ℝ :=
  (fderiv ℝ (bumpPair δ) (coeLinks q.1, q.2)).comp
    (ContinuousLinearMap.inr ℝ (L → Matrix n n ℂ) (L → Matrix n n ℂ))

theorem continuous_bumpPairDeriv (δ : ℝ) :
    Continuous (bumpPairDeriv (n := n) (L := L) δ) := by
  have h1 : Continuous fun q : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      (coeLinks q.1, q.2) := (continuous_coeLinks.comp continuous_fst).prodMk continuous_snd
  exact (((contDiff_bumpPair δ).continuous_fderiv one_ne_zero).comp h1).clm_comp continuous_const

theorem hasFDerivAt_bumpPair (δ : ℝ) (V : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    HasFDerivAt (fun Y ↦ bumpPair δ (coeLinks V, Y)) (bumpPairDeriv δ (V, Y)) Y :=
  HasFDerivAt.comp (g := bumpPair δ) (f := fun Y ↦ (coeLinks V, Y)) Y
    ((contDiff_bumpPair δ).differentiable one_ne_zero _).hasFDerivAt
    (hasFDerivAt_prodMk_right (coeLinks V) Y)

theorem bumpPairDeriv_apply (δ : ℝ) (V : L → specialUnitaryGroup n ℂ) (Y X : L → Matrix n n ℂ) :
    bumpPairDeriv δ (V, Y) X = fderiv ℝ (bumpKernel δ) (biAct 1 V Y) (biAct 1 V X) := by
  have h1 := hasFDerivAt_bumpPair δ V Y
  simp only [bumpPair_eq] at h1
  have h2 : HasFDerivAt (fun Y ↦ bumpKernel δ (biAct 1 V Y))
      ((fderiv ℝ (bumpKernel δ) (biAct 1 V Y)).comp
        ((biAct 1 V).toContinuousLinearEquiv : (L → Matrix n n ℂ) →L[ℝ] (L → Matrix n n ℂ))) Y :=
    HasFDerivAt.comp (g := bumpKernel δ) (f := fun Y ↦ biAct 1 V Y) Y
      ((contDiff_bumpKernel δ).differentiable one_ne_zero _).hasFDerivAt
      ((biAct 1 V).toContinuousLinearEquiv.hasFDerivAt)
  rw [h1.unique h2]; rfl

/-- The family `q(V_l - 1) U_l` of matrices, with `q` the orthogonal projection onto the Lie
algebra of `SU(N)`: the tangent vector of the group at `U` that approximates `V U - U`. -/
def tangent (V U : L → specialUnitaryGroup n ℂ) : L → Matrix n n ℂ :=
  fun l ↦ lieProj ((V l : Matrix n n ℂ) - 1) * coeLinks U l

/-- The derivative of `φ` at `U` along `tangent V U` is the scalar product `⟨groupGrad φ(U), V⟩`.
-/
theorem fderiv_tangent [Nonempty n] (φ : (L → Matrix n n ℂ) → ℝ)
    (V U : L → specialUnitaryGroup n ℂ) :
    fderiv ℝ φ (coeLinks U) (tangent V U) = innF (groupGrad φ (coeLinks U)) (coeLinks V) := by
  rw [← innF_grad]
  exact Finset.sum_congr rfl fun l _ ↦ inn_groupGrad_eq _ _ _

theorem biAct_tangent (V U W : L → specialUnitaryGroup n ℂ) :
    biAct 1 W (tangent V U) = tangent V (U * W⁻¹) := by
  funext l
  change 1 * (lieProj ((V l : Matrix n n ℂ) - 1) * coeLinks U l) * (W l : Matrix n n ℂ)ᴴ =
    lieProj ((V l : Matrix n n ℂ) - 1) * ((U l : Matrix n n ℂ) * (W l : Matrix n n ℂ)ᴴ)
  rw [Matrix.one_mul, Matrix.mul_assoc]; rfl

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν] [ν.IsHaarMeasure]
  {h : (L → specialUnitaryGroup n ℂ) → ℝ}

theorem smooth_eq (δ : ℝ) (h : (L → specialUnitaryGroup n ℂ) → ℝ) :
    smooth ν δ h = fun Y ↦ (bumpMass ν L δ)⁻¹ *
      ∫ V, h V * bumpPair δ (coeLinks V, Y) ∂(haarLinks ν L) := funext fun Y ↦ by
  rw [smooth]
  simp only [bumpPair_eq, mul_comm (h _)]

/-- For integrable `h` the smoothing is `C¹`, and its derivative is the integral of `h` times the
derivative of the kernel. -/
theorem smooth_deriv (δ : ℝ) (hh : Integrable h (haarLinks ν L)) :
    ContDiff ℝ 1 (smooth ν δ h) ∧ ∀ Y X, fderiv ℝ (smooth ν δ h) Y X = (bumpMass ν L δ)⁻¹ *
      ∫ V, h V * bumpPairDeriv δ (V, Y) X ∂(haarLinks ν L) := by
  have hc : Continuous fun q : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
      bumpPair δ (coeLinks q.1, q.2) :=
    (contDiff_bumpPair δ).continuous.comp
      ((continuous_coeLinks.comp continuous_fst).prodMk continuous_snd)
  obtain ⟨h1, h2⟩ := contDiff_integral_mul (P := haarLinks ν L)
    (Φ := fun q ↦ bumpPair δ (coeLinks q.1, q.2)) (Φ' := bumpPairDeriv δ) hc
    (continuous_bumpPairDeriv δ) (hasFDerivAt_bumpPair δ) hh
  rw [smooth_eq]
  refine ⟨contDiff_const.mul h1, fun Y X ↦ ?_⟩
  have h3 := ((h1.differentiable one_ne_zero Y).hasFDerivAt.const_mul (bumpMass ν L δ)⁻¹).fderiv
  rw [h3, _root_.smul_apply, h2, smul_eq_mul]

/-- The smoothing of an integrable function on `SU(N)^L` is `C¹` on the families of complex
matrices. -/
theorem contDiff_smooth (δ : ℝ) (hh : Integrable h (haarLinks ν L)) :
    ContDiff ℝ 1 (smooth ν δ h) := (smooth_deriv ν δ hh).1

/-- **The first-order expansion of a smoothed function, uniform in the function.** There are
`A₀ ≥ 0` and `C(η) ≥ 0`, independent of the integrable function `h`, such that with
`φ = smooth δ h`, `‖h‖₁ = ∫ |h|` and `|V| = ∑_l ‖V_l - 1‖` one has
`‖groupGrad φ(U)‖² ≤ (A₀ ‖h‖₁)²` and, for all `η > 0`,
`|φ(V U) - φ(U) - ⟨groupGrad φ(U), V⟩| ≤ A₀ ‖h‖₁ (η |V| + C(η) |V|²)`. -/
theorem exists_smooth_expansion [Nonempty n] (δ : ℝ) :
    ∃ (A₀ : ℝ) (C : ℝ → ℝ), 0 ≤ A₀ ∧ (∀ η, 0 < η → 0 ≤ C η) ∧
      ∀ h : (L → specialUnitaryGroup n ℂ) → ℝ, Integrable h (haarLinks ν L) →
        (∀ U, sqF (groupGrad (smooth ν δ h) (coeLinks U)) ≤
          (A₀ * ∫ V, |h V| ∂(haarLinks ν L)) ^ 2) ∧
        ∀ η, 0 < η → ∀ V U, |smooth ν δ h (coeLinks (V * U)) - smooth ν δ h (coeLinks U) -
          innF (groupGrad (smooth ν δ h) (coeLinks U)) (coeLinks V)| ≤
            (A₀ * ∫ V, |h V| ∂(haarLinks ν L)) * (η * totalDist V + C η * totalDist V ^ 2) := by
  have hm := inv_nonneg.2 (bumpMass_pos (n := n) ν (L := L) δ).le
  -- the derivative of the kernel is bounded on the group
  have hbc : Continuous fun q : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      bumpPairDeriv δ (q.1, coeLinks q.2) := (continuous_bumpPairDeriv δ).comp
    (continuous_fst.prodMk (continuous_coeLinks.comp continuous_snd))
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous hbc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (1, 1))
  choose! C hC0 hC using fun (η : ℝ) (hη : 0 < η) ↦
    exists_abs_sub_groupGrad_le (n := n) (L := L) (contDiff_bumpKernel δ) hη
  refine ⟨(bumpMass ν L δ)⁻¹ * (M + 1), C, by positivity, hC0, fun h hh ↦ ⟨fun U ↦ ?_,
    fun η hη V U ↦ ?_⟩⟩
  · set I := ∫ V, |h V| ∂(haarLinks ν L) with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
    set s := sqF (groupGrad (smooth ν δ h) (coeLinks U)) with hs
    have hs0 : 0 ≤ s := sqF_nonneg _
    let X : L → Matrix n n ℂ := fun l ↦ groupGrad (smooth ν δ h) (coeLinks U) l * coeLinks U l
    have h1 : fderiv ℝ (smooth ν δ h) (coeLinks U) X = s := by
      rw [← innF_grad]; exact innF_grad_groupGrad _ _
    have hX : ‖X‖ ≤ √s := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun l ↦ by
      refine Real.le_sqrt_of_sq_le ?_
      simp only [X]
      rw [norm_mul_unitary (coeLinks_right U l)]
      exact Finset.single_le_sum
        (f := fun l ↦ ‖groupGrad (smooth ν δ h) (coeLinks U) l‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)
    have h2 : |∫ V, h V * bumpPairDeriv δ (V, coeLinks U) X ∂(haarLinks ν L)| ≤
        I * (M * √s) := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [hI, ← integral_mul_const]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hh.abs.mul_const _) (Eventually.of_forall fun V ↦ ?_)
      simp only [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      calc _ ≤ ‖bumpPairDeriv δ (V, coeLinks U)‖ * ‖X‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ M * √s := mul_le_mul (hM (V, U)) hX (norm_nonneg _) hM0
    have h3 : s ≤ (bumpMass ν L δ)⁻¹ * (I * (M * √s)) := by
      calc s = fderiv ℝ (smooth ν δ h) (coeLinks U) X := h1.symm
        _ = _ := (smooth_deriv ν δ hh).2 _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2) hm
    have h4 : √s ≤ (bumpMass ν L δ)⁻¹ * (M + 1) * I := by
      rcases (Real.sqrt_nonneg s).eq_or_lt with h5 | h5
      · rw [← h5]; positivity
      · have h6 : √s * √s ≤ ((bumpMass ν L δ)⁻¹ * M * I) * √s := by
          rw [Real.mul_self_sqrt hs0]; exact h3.trans_eq (by ring)
        refine (le_of_mul_le_mul_right h6 h5).trans ?_
        have : 0 ≤ (bumpMass ν L δ)⁻¹ * I := mul_nonneg hm hI0
        nlinarith
    calc s = √s ^ 2 := (Real.sq_sqrt hs0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2
  · set I := ∫ V, |h V| ∂(haarLinks ν L) with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ abs_nonneg _
    have hd := totalDist_nonneg V
    have hCη := hC0 η hη
    let r : (L → specialUnitaryGroup n ℂ) → ℝ := fun W ↦
      bumpKernel δ (coeLinks (V * (U * W⁻¹))) - bumpKernel δ (coeLinks (U * W⁻¹)) -
        innF (groupGrad (bumpKernel δ) (coeLinks (U * W⁻¹))) (coeLinks V)
    have hbd : ∀ (Z : L → specialUnitaryGroup n ℂ),
        Integrable (fun W ↦ h W * bumpKernel δ (coeLinks (Z * W⁻¹))) (haarLinks ν L) := fun Z ↦ by
      refine hh.mul_bdd (c := 1) ((continuous_bumpKernel_coeLinks δ).comp
        (continuous_const.mul continuous_inv)).aestronglyMeasurable
          (Eventually.of_forall fun W ↦ ?_)
      change ‖bumpKernel δ (coeLinks (Z * W⁻¹))‖ ≤ 1
      rw [Real.norm_eq_abs, abs_of_nonneg (bumpKernel_nonneg δ _)]
      exact bumpKernel_le_one δ _
    have hder : ∀ W, bumpPairDeriv δ (W, coeLinks U) (tangent V U) =
        innF (groupGrad (bumpKernel δ) (coeLinks (U * W⁻¹))) (coeLinks V) := fun W ↦ by
      rw [bumpPairDeriv_apply, biAct_tangent, biAct_coeLinks, one_mul, fderiv_tangent]
    have hbd' : Integrable (fun W ↦ h W *
        innF (groupGrad (bumpKernel δ) (coeLinks (U * W⁻¹))) (coeLinks V)) (haarLinks ν L) := by
      simp only [← hder]
      refine hh.mul_bdd (c := M * ‖tangent V U‖) (((hbc.comp
        (continuous_id.prodMk continuous_const)).clm_apply
          continuous_const).aestronglyMeasurable) (Eventually.of_forall fun W ↦ ?_)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hM (W, U)) (norm_nonneg _))
    have e1 : ∀ Z : L → specialUnitaryGroup n ℂ, smooth ν δ h (coeLinks Z) =
        (bumpMass ν L δ)⁻¹ * ∫ W, h W * bumpKernel δ (coeLinks (Z * W⁻¹)) ∂(haarLinks ν L) :=
      fun Z ↦ by
        rw [smooth_eq]
        simp only [bumpPair_eq, bumpKernel_biAct_coeLinks]
    have e2 : innF (groupGrad (smooth ν δ h) (coeLinks U)) (coeLinks V) =
        (bumpMass ν L δ)⁻¹ * ∫ W, h W *
          innF (groupGrad (bumpKernel δ) (coeLinks (U * W⁻¹))) (coeLinks V) ∂(haarLinks ν L) := by
      rw [← fderiv_tangent, (smooth_deriv ν δ hh).2]
      simp only [hder]
    have e3 : smooth ν δ h (coeLinks (V * U)) - smooth ν δ h (coeLinks U) -
        innF (groupGrad (smooth ν δ h) (coeLinks U)) (coeLinks V) =
          (bumpMass ν L δ)⁻¹ * ∫ W, h W * r W ∂(haarLinks ν L) := by
      have i3 : Integrable (fun W ↦ h W * bumpKernel δ (coeLinks (V * U * W⁻¹)) -
          h W * bumpKernel δ (coeLinks (U * W⁻¹))) (haarLinks ν L) := (hbd (V * U)).sub (hbd U)
      rw [e1, e1, e2, ← mul_sub, ← mul_sub, ← integral_sub (hbd (V * U)) (hbd U),
        ← integral_sub i3 hbd']
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
      simp only [r, mul_assoc]
      ring
    have h2 : |∫ W, h W * r W ∂(haarLinks ν L)| ≤
        I * (η * totalDist V + C η * totalDist V ^ 2) := by
      refine abs_integral_le_integral_abs.trans ?_
      rw [hI, ← integral_mul_const]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (hh.abs.mul_const _) (Eventually.of_forall fun W ↦ ?_)
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_left (hC η hη V (U * W⁻¹)) (abs_nonneg _)
    rw [e3, abs_mul, abs_of_nonneg hm]
    have h3 : 0 ≤ I * (η * totalDist V + C η * totalDist V ^ 2) := by positivity
    calc _ ≤ (bumpMass ν L δ)⁻¹ * (I * (η * totalDist V + C η * totalDist V ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hm
      _ ≤ (bumpMass ν L δ)⁻¹ * (M + 1) * (I * (η * totalDist V + C η * totalDist V ^ 2)) := by
          refine mul_le_mul_of_nonneg_right ?_ h3
          exact le_mul_of_one_le_right hm (by linarith)
      _ = _ := by ring

end LGT.TransferMatrix
