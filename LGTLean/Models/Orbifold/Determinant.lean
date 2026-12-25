/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.InfiniteMass

/-!
# The determinant term of the orbifold lattice cannot be dropped

arXiv:2506.00755v4, Section 5, suggests that "the constraint term that enforces `det U = 1` may
prove less critical than previously thought". Without it, `m²_U(1) = 0`, the orbifold action is
invariant under the multiplication of all spatial links of one direction by a common phase. The
expectation of `det Z_l` therefore tends to zero, while in the `SU(N)` theory the determinant,
in units of the scale, is one: the infinite-mass limit is not the `SU(N)` theory
(`LGT.Orbifold.not_tendsto_orbifoldMean_wilsonMean`).

The observable is invariant under the gauge group `SU(N)`, and is one of those measured in the
source (Section 4.1). This does not decide how much observables without a net determinant, such as
plaquettes, differ in the two limits.
-/

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.Orbifold

variable {n Λ D : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [Fintype D] [LinearOrder D]
  (Γ : SpacetimeLattice Λ D) (P : Couplings)

/-- Multiplication of the links of direction `j` by a phase. -/
def phaseFactor (j : D) (z : ℂ) (l : Λ × D) : ℂ := if l.2 = j then z else 1

omit [Fintype Λ] [Fintype D] in
theorem phaseFactor_mul_star (j : D) {z : ℂ} (hz : z * star z = 1) (x y : Λ) (k : D) :
    phaseFactor j z (x, k) * star (phaseFactor j z (y, k)) = 1 := by
  unfold phaseFactor
  split_ifs <;> simp_all

omit [DecidableEq n] in
/-- The Wilson action is invariant under a common phase of all links of one direction. -/
theorem wilsonAction_phase (j : D) {z : ℂ} (hz : z * star z = 1) (V : Λ × D → Matrix n n ℂ)
    (U : Λ → Matrix n n ℂ) :
    wilsonAction Γ P (fun l ↦ phaseFactor j z l • V l) U = wilsonAction Γ P V U := by
  have h : ∀ (x y : Λ) (k : D), phaseFactor j z (x, k) * star (phaseFactor j z (y, k)) = 1 :=
    fun x y k ↦ phaseFactor_mul_star j hz x y k
  have t1 : ∀ (x : Λ) (k : D), U x * (phaseFactor j z (Γ.time x, k) • V (Γ.time x, k)) *
      (U (Γ.space k x))ᴴ * (phaseFactor j z (x, k) • V (x, k))ᴴ =
      U x * V (Γ.time x, k) * (U (Γ.space k x))ᴴ * (V (x, k))ᴴ := by
    intro x k
    simp only [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm, h, one_smul]
  have t2 : ∀ (x : Λ) (k : D), (U x)ᴴ * (phaseFactor j z (x, k) • V (x, k)) * U (Γ.space k x) *
      (phaseFactor j z (Γ.time x, k) • V (Γ.time x, k))ᴴ =
      (U x)ᴴ * V (x, k) * U (Γ.space k x) * (V (Γ.time x, k))ᴴ := by
    intro x k
    simp only [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [mul_comm, h, one_smul]
  have t3 : ∀ (x y w v : Λ) (i k : D), (phaseFactor j z (x, i) • V (x, i)) *
      (phaseFactor j z (y, k) • V (y, k)) * (phaseFactor j z (w, i) • V (w, i))ᴴ *
      (phaseFactor j z (v, k) • V (v, k))ᴴ = V (x, i) * V (y, k) * (V (w, i))ᴴ * (V (v, k))ᴴ := by
    intro x y w v i k
    simp only [conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    have : star (phaseFactor j z (v, k)) * (star (phaseFactor j z (w, i)) *
        (phaseFactor j z (y, k) * phaseFactor j z (x, i))) = 1 := by
      calc _ = (phaseFactor j z (y, k) * star (phaseFactor j z (v, k))) *
            (phaseFactor j z (x, i) * star (phaseFactor j z (w, i))) := by ring
        _ = 1 := by rw [h, h, one_mul]
    rw [this, one_smul]
  simp only [wilsonAction, t1, t2, t3]

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

/-- The real part of the determinant of a spatial link in units of the scale, an observable
invariant under `SU(N)` gauge transformations. -/
def detObservable (n : Type*) [Fintype n] [DecidableEq n] (P : Couplings) (l : Λ × D) :
    Observable n Λ D :=
  fun p ↦ (((√(P.scale D))⁻¹ • p.1 l).det).re

omit [Fintype Λ] [LinearOrder D] [MeasurableSpace (specialUnitaryGroup n ℂ)]
  [BorelSpace (specialUnitaryGroup n ℂ)] in
theorem detObservable_smul (l : Λ × D) (V : Λ × D → Matrix n n ℂ) (U : Λ → Matrix n n ℂ) :
    detObservable n P l (√(P.scale D) • V, U) = ((V l).det).re := by
  have hc : √(P.scale D) ≠ 0 := (Real.sqrt_pos.2 P.scale_pos).ne'
  change (((√(P.scale D))⁻¹ • (√(P.scale D) • V l)).det).re = _
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

omit [LinearOrder D] [MeasurableSpace (specialUnitaryGroup n ℂ)]
  [BorelSpace (specialUnitaryGroup n ℂ)] in
theorem contDiff_detObservable (l : Λ × D) :
    ContDiff ℝ 2 (detObservable (Λ := Λ) (D := D) n P l) :=
  Complex.reCLM.contDiff.comp (contDiff_det
    (contDiff_real_smul contDiff_const ((contDiff_pi.1 contDiff_fst) l)))

/-- The determinant is bounded by a power of the norm. -/
theorem exists_norm_det_le (n : Type*) [Fintype n] [DecidableEq n] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A : Matrix n n ℂ, ‖A.det‖ ≤ K * Real.exp (‖A‖ ^ 2) := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Matrix n n ℂ) 1).exists_bound_of_continuousOn
    (contDiff_matrix_det (n := n) (m := 0)).continuous.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Metric.mem_closedBall_self zero_le_one))
  set N := Fintype.card n
  refine ⟨K * (N.factorial * Real.exp 1 + 1), by positivity, fun A ↦ ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp (‖A‖ ^ 2) := Real.one_le_exp (sq_nonneg _)
  have h0 : 0 ≤ K * (N.factorial * Real.exp 1) * Real.exp (‖A‖ ^ 2) := by positivity
  rcases le_or_gt ‖A‖ 1 with hA | hA
  · have := hK A (mem_closedBall_zero_iff.2 hA)
    nlinarith
  · have hA0 : 0 < ‖A‖ := by linarith
    have h2 : A = ((‖A‖ : ℝ) : ℂ) • (((‖A‖⁻¹ : ℝ) : ℂ) • A) := by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hA0.ne', Complex.ofReal_one, one_smul]
    have h3 : ‖((‖A‖⁻¹ : ℝ) : ℂ) • A‖ = 1 := by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hA0.ne']
    have h4 : ‖A.det‖ = ‖A‖ ^ N * ‖(((‖A‖⁻¹ : ℝ) : ℂ) • A).det‖ := by
      conv_lhs => rw [h2]
      rw [det_smul, norm_mul, norm_pow, Complex.norm_real, norm_norm]
    have h5 := hK _ (mem_closedBall_zero_iff.2 h3.le)
    have h6 : ‖A‖ ^ N ≤ N.factorial * (Real.exp 1 * Real.exp (‖A‖ ^ 2)) := by
      have := Real.pow_div_factorial_le_exp _ hA0.le N
      rw [div_le_iff₀ (by positivity), mul_comm] at this
      refine this.trans ?_
      rw [← Real.exp_add]
      gcongr
      nlinarith [sq_nonneg (‖A‖ - 1)]
    calc ‖A.det‖ ≤ N.factorial * (Real.exp 1 * Real.exp (‖A‖ ^ 2)) * K := by rw [h4]; gcongr
      _ ≤ _ := by
          have : 0 ≤ K * Real.exp (‖A‖ ^ 2) := by positivity
          linarith

omit [LinearOrder D] [MeasurableSpace (specialUnitaryGroup n ℂ)]
  [BorelSpace (specialUnitaryGroup n ℂ)] in
theorem hasGaussianGrowth_detObservable (l : Λ × D) :
    HasGaussianGrowth (detObservable (Λ := Λ) (D := D) n P l) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_det_le n
  refine ⟨K, (√(P.scale D))⁻¹ ^ 2, by positivity, fun Z U ↦ ?_⟩
  refine (Complex.abs_re_le_norm _).trans ((hK _).trans ?_)
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  gcongr
  exact Finset.single_le_sum (f := fun l ↦ ‖Z l‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l)

/-- In the `SU(N)` theory the determinant of a link is one. -/
theorem wilsonMean_detObservable [ν.IsHaarMeasure] (l : Λ × D) :
    wilsonMean (specialUnitaryGroup n ℂ).subtype ν ν Γ P (detObservable n P l) = 1 := by
  have hd : ∀ g : specialUnitaryGroup n ℂ, ((specialUnitaryGroup n ℂ).subtype g).det = 1 :=
    fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2
  have hι : IsUnitaryHom (specialUnitaryGroup n ℂ).subtype := ⟨fun g ↦
    mul_eq_one_comm.1 (mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 g.property).1)⟩
  have h : wilsonIntegral (specialUnitaryGroup n ℂ).subtype ν ν Γ P (detObservable n P l) =
      wilsonIntegral (specialUnitaryGroup n ℂ).subtype ν ν Γ P fun _ ↦ 1 := by
    simp only [wilsonIntegral, detObservable_smul, hd, Complex.one_re]
  have hpos := integral_reduced_one_pos ν Γ P ν
    (ι := (specialUnitaryGroup n ℂ).subtype) continuous_subtypeVal
  rw [integral_reduced ν Γ P ν hι] at hpos
  rw [wilsonMean, h]
  exact div_self ((mul_pos_iff_of_pos_left (Real.exp_pos _)).1 hpos).ne'

section Unitary

variable [MeasurableSpace (unitaryGroup n ℂ)] [BorelSpace (unitaryGroup n ℂ)]
  (σ : Measure (unitaryGroup n ℂ)) [σ.IsHaarMeasure] [IsProbabilityMeasure σ]

omit [BorelSpace (specialUnitaryGroup n ℂ)] [IsProbabilityMeasure ν] [IsProbabilityMeasure σ] in
/-- With spatial links in `U(N)` the mean determinant of a link vanishes, by the invariance under a
common phase of the links of one direction. -/
theorem wilsonMeanUnitary_detObservable [Nonempty n] (l : Λ × D) :
    wilsonMean (unitaryGroup n ℂ).subtype σ ν Γ P (detObservable n P l) = 0 := by
  have : SecondCountableTopology (unitaryGroup n ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  set N := Fintype.card n
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := n)).ne'
  -- a phase whose `N`-th power is `-1`
  set z : ℂ := Complex.exp ((Real.pi / N : ℝ) * Complex.I) with hz
  have hzN : z ^ N = -1 := by
    rw [hz, ← Complex.exp_natCast_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have hz1 : z * star z = 1 := by
    have h : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h, hz, Complex.norm_exp_ofReal_mul_I]; simp
  have hp1 : ∀ k : Λ × D, phaseFactor l.2 z k * star (phaseFactor l.2 z k) = 1 :=
    fun k ↦ phaseFactor_mul_star l.2 hz1 k.1 k.1 k.2
  let w : Λ × D → unitaryGroup n ℂ := fun k ↦
    ⟨phaseFactor l.2 z k • 1, by
      rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_smul, conjTranspose_one,
        Matrix.smul_mul, Matrix.one_mul, smul_smul, hp1, one_smul]⟩
  have hw : ∀ (V : Λ × D → unitaryGroup n ℂ) k,
      (unitaryGroup n ℂ).subtype ((w * V) k) =
        phaseFactor l.2 z k • (unitaryGroup n ℂ).subtype (V k) := by
    intro V k
    change (phaseFactor l.2 z k • (1 : Matrix n n ℂ)) * (V k : Matrix n n ℂ) = _
    rw [Matrix.smul_mul, Matrix.one_mul]
    rfl
  have hneg : wilsonIntegral (unitaryGroup n ℂ).subtype σ ν Γ P (detObservable n P l) =
      -wilsonIntegral (unitaryGroup n ℂ).subtype σ ν Γ P (detObservable n P l) := by
    conv_lhs => rw [wilsonIntegral, ← integral_mul_left_eq_self _ w]
    rw [wilsonIntegral, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
    simp only
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
    simp only [hw]
    rw [detObservable_smul, detObservable_smul,
      wilsonAction_phase Γ P l.2 hz1 (fun k ↦ (unitaryGroup n ℂ).subtype (V k))]
    have : phaseFactor l.2 z l = z := by simp [phaseFactor]
    rw [det_smul, this, hzN, neg_one_mul, Complex.neg_re, neg_mul]
  have h0 : wilsonIntegral (unitaryGroup n ℂ).subtype σ ν Γ P (detObservable n P l) = 0 := by
    linarith
  rw [wilsonMean, h0, zero_div]

end Unitary

/-- **Without the determinant term the infinite-mass limit is not the `SU(N)` theory.** For
`m²_U(1) = 0` the expectation of `Re det` of a link, an `SU(N)`-invariant observable, tends to `0`
as `m² → ∞`. -/
theorem tendsto_orbifoldMean_detObservable [Nonempty n] (μ : Measure (Λ × D → Matrix n n ℂ))
    [μ.IsAddHaarMeasure] (l : Λ × D) :
    Tendsto (fun m2 ↦ orbifoldMean μ ν Γ P m2 0 (detObservable n P l)) atTop (nhds 0) := by
  let _ : MeasurableSpace (unitaryGroup n ℂ) := borel _
  have : BorelSpace (unitaryGroup n ℂ) := ⟨rfl⟩
  let K : TopologicalSpace.PositiveCompacts (unitaryGroup n ℂ) := ⊤
  let σ : Measure (unitaryGroup n ℂ) := Measure.haarMeasure K
  have : IsProbabilityMeasure σ := ⟨by
    have : (Set.univ : Set (unitaryGroup n ℂ)) = K := rfl
    rw [this]; exact Measure.haarMeasure_self⟩
  obtain ⟨C, hC⟩ := exists_abs_orbifoldMean_sub_wilsonMeanUnitary_le ν Γ P μ σ
    (contDiff_detObservable P l) (hasGaussianGrowth_detObservable P l)
  rw [wilsonMeanUnitary_detObservable Γ P ν σ l] at hC
  refine squeeze_zero_norm' (a := fun m2 ↦ C / m2) (hC.mono fun m2 h ↦ ?_)
    (tendsto_const_nhds.div_atTop tendsto_id)
  rwa [sub_zero] at h

/-- The expectations for `m²_U(1) = 0` do not tend to those of the `SU(N)` theory. -/
theorem not_tendsto_orbifoldMean_wilsonMean [Nonempty n] [ν.IsHaarMeasure]
    (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure] (l : Λ × D) :
    ¬ Tendsto (fun m2 ↦ orbifoldMean μ ν Γ P m2 0 (detObservable n P l)) atTop
      (nhds (wilsonMean (specialUnitaryGroup n ℂ).subtype ν ν Γ P (detObservable n P l))) := by
  intro h
  have := tendsto_nhds_unique h (tendsto_orbifoldMean_detObservable Γ P ν μ l)
  rw [wilsonMean_detObservable] at this
  exact one_ne_zero this

end LGT.Orbifold
