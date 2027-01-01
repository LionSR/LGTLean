/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GroupGradient
import LGTLean.Models.Orbifold.JointLimit
import LGTLean.Realization.CompactLieAlgebra

/-!
# The average over the group and the gradient along the group

For a function `ψ` of the links let `f` be the square root of the average of `ψ²` over left
multiplication by special unitary matrices. Then `|∇f|²` is at most the average of
`|∇ψ|² - |∇_∥ ψ|²`, where `∇_∥` is the gradient along the group
(`LGT.Orbifold.sqF_grad_radialPart_le`). The gradient along the group is, on unitary matrices, the
electric energy of the Kogut–Susskind Hamiltonian.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-! ### The average over the group -/

/-- One-parameter subgroups of `SU(N)`. -/
theorem exp_mem_specialUnitaryGroup {T : Matrix n n ℂ} (hT : Tᴴ = -T) (ht : trace T = 0)
    (s : ℝ) : NormedSpace.exp (s • T) ∈ specialUnitaryGroup n ℂ := by
  rw [mem_specialUnitaryGroup_iff]
  constructor
  · have hH : ((-Complex.I) • T).IsHermitian := by
      rw [IsHermitian, conjTranspose_smul, hT, star_neg, Complex.star_def, Complex.conj_I,
        neg_neg, smul_neg, neg_smul]
    have h := RepFunctions.exp_mem_unitaryGroup hH s
    have e : ((s * Complex.I : ℂ) • ((-Complex.I) • T)) = s • T := by
      rw [smul_smul]
      have : (s * Complex.I : ℂ) * -Complex.I = s := by
        rw [mul_neg, mul_assoc, Complex.I_mul_I]; ring
      rw [this]; rfl
    rwa [e] at h
  · -- the determinant has derivative `det (exp (s T)) Tr T = 0`
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • T)).det) 0 s := by
      intro s
      have h1 := (((contDiff_matrix_det (n := n) (m := 1)).differentiable one_ne_zero
        (NormedSpace.exp (s • T))).hasFDerivAt).comp_hasDerivAt s (hasDerivAt_exp_smul_const T s)
      rw [fderiv_det_mul, ht, mul_zero] at h1
      exact h1
    have h2 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) s 0
    rw [h2, zero_smul, NormedSpace.exp_zero, det_one]

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]

/-- Left multiplication of the links by special unitary matrices. -/
def act (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) : L → Matrix n n ℂ :=
  fun l ↦ (u l : Matrix n n ℂ) * Y l

theorem linkAction_eq_act (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    linkAction L isUnitaryHom_subtype u Y = act u Y := rfl

theorem continuous_act : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → Matrix n n ℂ) ↦
    act p.1 p.2 :=
  continuous_pi fun l ↦ (continuous_subtypeVal.comp
    ((continuous_apply l).comp continuous_fst)).mul ((continuous_apply l).comp continuous_snd)

theorem unitary_left (u : specialUnitaryGroup n ℂ) : (u : Matrix n n ℂ)ᴴ * (u : Matrix n n ℂ) = 1 :=
  isUnitaryHom_subtype.conjTranspose_mul_self u

theorem unitary_right (u : specialUnitaryGroup n ℂ) :
    (u : Matrix n n ℂ) * (u : Matrix n n ℂ)ᴴ = 1 := mul_eq_one_comm.1 (unitary_left u)

theorem act_add_smul (u : L → specialUnitaryGroup n ℂ) (Y W : L → Matrix n n ℂ) (s : ℝ) :
    act u (Y + s • W) = act u Y + s • act u W := by
  funext l
  simp only [act, Pi.add_apply, Pi.smul_apply, Matrix.mul_add, Matrix.mul_smul]

theorem act_mul (u v : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    act (u * v) Y = act u (act v Y) := funext fun _ ↦ Matrix.mul_assoc _ _ _

theorem norm_act (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    ‖act u Y‖ = ‖Y‖ := by
  rw [← linkAction_eq_act, LinearIsometryEquiv.norm_map]

theorem sqF_act (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    sqF (act u Y) = sqF Y :=
  Finset.sum_congr rfl fun l _ ↦ by rw [act, norm_unitary_mul (unitary_left (u l))]

theorem maxDefect_act (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    maxDefect (act u Y) = maxDefect Y :=
  Finset.sum_congr rfl fun l _ ↦ by rw [act, norm_defect_unitary_mul (unitary_right (u l))]

/-- The average of `g` over the group. -/
def average (g : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  ∫ u : L → specialUnitaryGroup n ℂ, g (act u Y) ∂(Measure.pi fun _ ↦ ν)

theorem continuous_act_left (Y : L → Matrix n n ℂ) :
    Continuous fun u : L → specialUnitaryGroup n ℂ ↦ act u Y :=
  continuous_act.comp (continuous_id.prodMk continuous_const)

theorem integrable_act {g : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g)
    (Y : L → Matrix n n ℂ) :
    Integrable (fun u : L → specialUnitaryGroup n ℂ ↦ g (act u Y)) (Measure.pi fun _ ↦ ν) :=
  (hg.comp (continuous_act_left Y)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem average_act [ν.IsHaarMeasure] (g : (L → Matrix n n ℂ) → ℝ)
    (v : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    average ν g (act v Y) = average ν g Y := by
  have hright : (Measure.pi fun _ : L ↦ ν).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  have h := integral_mul_right_eq_self
    (μ := Measure.pi fun _ : L ↦ ν) (fun u ↦ g (act u Y)) v
  rw [average, average, ← h]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [act_mul]

/-- The average has the same integral. -/
theorem integral_average {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]
    {g : (L → Matrix n n ℂ) → ℝ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Integrable (average ν g) μ ∧ ∫ Y, average ν g Y ∂μ = ∫ Y, g Y ∂μ := by
  obtain ⟨R, hR⟩ := hs.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hg
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hB : Integrable ((Metric.closedBall (0 : L → Matrix n n ℂ) R).indicator fun _ ↦ C) μ :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h := integral_average_mul μ (Measure.pi fun _ : L ↦ ν)
    (linkAction L (isUnitaryHom_subtype (n := n))) continuous_act hg (w := fun _ ↦ 1)
    continuous_const (fun _ _ ↦ rfl) hB fun u Y ↦ by
      rw [mul_one]
      by_cases hY : Y ∈ Metric.closedBall (0 : L → Matrix n n ℂ) R
      · rw [indicator_of_mem hY]; exact hC _
      · have h0 : g (act u Y) = 0 := image_eq_zero_of_notMem_tsupport fun h' ↦ hY (by
          have h2 := hR h'
          rw [mem_closedBall_zero_iff, norm_act] at h2
          exact mem_closedBall_zero_iff.2 h2)
        rw [indicator_of_notMem hY]
        change ‖g (act u Y)‖ ≤ 0
        rw [h0, norm_zero]
  simp only [mul_one] at h
  exact h

/-- The average of `ψ²` is `C¹`. -/
theorem contDiff_average_sq {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ) :
    ContDiff ℝ 1 (average ν fun Y ↦ ψ Y ^ 2) := by
  let j : (L → specialUnitaryGroup n ℂ) → (L → Matrix n n ℂ) := fun U x ↦ U x
  have hj : Continuous j := continuous_pi fun x ↦ continuous_subtypeVal.comp (continuous_apply x)
  have hjm : Topology.IsClosedEmbedding j :=
    hj.isClosedEmbedding fun U V h ↦ funext fun x ↦ Subtype.ext (congrFun h x)
  let g : (L → Matrix n n ℂ) → (L → Matrix n n ℂ) → ℝ := fun Y U ↦
    ψ (fun l ↦ U l * Y l) ^ 2
  have hg : ContDiff ℝ (1 : ℕ∞) (Function.uncurry g) := by
    refine (h.comp (contDiff_pi.2 fun l ↦ ?_)).pow 2
    exact (contDiff_pi.1 contDiff_snd l).mul (contDiff_pi.1 contDiff_fst l)
  have h' := hg.parametric_integral (μ := (Measure.pi fun _ : L ↦ ν).map j)
    (isCompact_range hj) (Set.Subset.refl _) (measure_ne_top _ _)
  have hr : ((Measure.pi fun _ : L ↦ ν).map j).restrict (Set.range j) =
      (Measure.pi fun _ : L ↦ ν).map j := by
    rw [Measure.restrict_map hj.measurable (isCompact_range hj).measurableSet]
    simp
  have he : average ν (fun Y ↦ ψ Y ^ 2) = fun Y ↦
      ∫ U in Set.range j, g Y U ∂((Measure.pi fun _ : L ↦ ν).map j) := by
    funext Y
    rw [hr, hjm.measurableEmbedding.integral_map]
    rfl
  rw [he]
  exact h'

theorem hasDerivAt_act_line {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ)
    (u : L → specialUnitaryGroup n ℂ) (Y W : L → Matrix n n ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ψ (act u (Y + s • W)) ^ 2)
      (2 * (ψ (act u (Y + s • W)) * fderiv ℝ ψ (act u (Y + s • W)) (act u W))) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ act u (Y + s • W)) (act u W) s := by
    simp only [act_add_smul]
    have h2 := ((hasDerivAt_id s).smul_const (act u W)).const_add (act u Y)
    rw [one_smul] at h2
    exact h2
  have h3 := (h.differentiable one_ne_zero (act u (Y + s • W))).hasFDerivAt
  refine ((h3.comp_hasDerivAt s h1).pow 2).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Function.comp]
  ring

theorem continuous_act_deriv {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ)
    (Y W : L → Matrix n n ℂ) : Continuous fun u : L → specialUnitaryGroup n ℂ ↦
      2 * (ψ (act u Y) * fderiv ℝ ψ (act u Y) (act u W)) :=
  continuous_const.mul ((h.continuous.comp (continuous_act_left Y)).mul
    (((h.continuous_fderiv one_ne_zero).comp (continuous_act_left Y)).clm_apply
      (continuous_act_left W)))

theorem exists_act_deriv_bound {ψ : (L → Matrix n n ℂ) → ℝ} (h : IsTest ψ) : ∃ C : ℝ,
    ∀ (u : L → specialUnitaryGroup n ℂ) (Y W : L → Matrix n n ℂ),
      ‖2 * (ψ (act u Y) * fderiv ℝ ψ (act u Y) (act u W))‖ ≤ C * ‖W‖ := by
  obtain ⟨A, hA⟩ := h.hasCompactSupport.exists_bound_of_continuous h.contDiff.continuous
  obtain ⟨B, hB⟩ := (h.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (h.contDiff.continuous_fderiv one_ne_zero)
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  refine ⟨2 * (A * B), fun u Y W ↦ ?_⟩
  rw [norm_mul, norm_mul, Real.norm_two]
  have h1 : ‖fderiv ℝ ψ (act u Y) (act u W)‖ ≤ B * ‖W‖ := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_act]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  calc _ ≤ 2 * (A * (B * ‖W‖)) := by gcongr; exact hA _
    _ = _ := by ring

/-- Differentiation under the integral over a probability space with a bounded derivative. -/
theorem hasDerivAt_integral_of_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G G' : ℝ → Ω → ℝ} {C : ℝ} (hG : ∀ s, Integrable (G s) P)
    (hm : AEStronglyMeasurable (G' 0) P) (hC : ∀ s ω, ‖G' s ω‖ ≤ C)
    (hd : ∀ s ω, HasDerivAt (fun s ↦ G s ω) (G' s ω) s) :
    HasDerivAt (fun s ↦ ∫ ω, G s ω ∂P) (∫ ω, G' 0 ω ∂P) 0 :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ C) univ_mem
    (Eventually.of_forall fun s ↦ (hG s).aestronglyMeasurable) (hG 0) hm
    (Eventually.of_forall fun ω s _ ↦ hC s ω) (integrable_const C)
    (Eventually.of_forall fun ω s _ ↦ hd s ω)).2

theorem hasDerivAt_average_line {ψ : (L → Matrix n n ℂ) → ℝ} (h : IsTest ψ)
    (Y W : L → Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ ↦ average ν (fun Y ↦ ψ Y ^ 2) (Y + s • W))
      (∫ u : L → specialUnitaryGroup n ℂ,
        2 * (ψ (act u (Y + (0 : ℝ) • W)) *
          fderiv ℝ ψ (act u (Y + (0 : ℝ) • W)) (act u W)) ∂(Measure.pi fun _ ↦ ν)) 0 := by
  obtain ⟨C, hC⟩ := exists_act_deriv_bound h
  let G : ℝ → (L → specialUnitaryGroup n ℂ) → ℝ := fun s u ↦ ψ (act u (Y + s • W)) ^ 2
  let G' : ℝ → (L → specialUnitaryGroup n ℂ) → ℝ := fun s u ↦
    2 * (ψ (act u (Y + s • W)) * fderiv ℝ ψ (act u (Y + s • W)) (act u W))
  have h1 : ∀ s, Integrable (G s) (Measure.pi fun _ : L ↦ ν) := fun s ↦
    integrable_act ν (g := fun Y ↦ ψ Y ^ 2) (h.contDiff.continuous.pow 2) (Y + s • W)
  have h2 : AEStronglyMeasurable (G' 0) (Measure.pi fun _ : L ↦ ν) :=
    (continuous_act_deriv h.contDiff (Y + (0 : ℝ) • W) W).aestronglyMeasurable
  have h3 : ∀ s u, ‖G' s u‖ ≤ C * ‖W‖ := fun s u ↦ hC u _ W
  have h4 : ∀ s u, HasDerivAt (fun s ↦ G s u) (G' s u) s := fun s u ↦
    hasDerivAt_act_line h.contDiff u Y W s
  have h5 := hasDerivAt_integral_of_bounded (P := Measure.pi fun _ : L ↦ ν) (G := G) (G' := G')
    (C := C * ‖W‖) h1 h2 h3 h4
  exact h5

/-- The derivative of the average of `ψ²`. -/
theorem fderiv_average_sq {ψ : (L → Matrix n n ℂ) → ℝ} (h : IsTest ψ)
    (Y W : L → Matrix n n ℂ) :
    fderiv ℝ (average ν fun Y ↦ ψ Y ^ 2) Y W =
      ∫ u : L → specialUnitaryGroup n ℂ,
        2 * (ψ (act u Y) * fderiv ℝ ψ (act u Y) (act u W)) ∂(Measure.pi fun _ ↦ ν) := by
  have h1 := hasDerivAt_average_line ν h Y W
  have h2 : Y + (0 : ℝ) • W = Y := by rw [zero_smul, add_zero]
  rw [h2] at h1
  exact fderiv_eq_of_hasDerivAt (contDiff_average_sq ν h.contDiff) h1

/-- The average of `ψ²` is constant along the orbits. -/
theorem fderiv_average_sq_orbit [ν.IsHaarMeasure] {ψ : (L → Matrix n n ℂ) → ℝ}
    (h : ContDiff ℝ 1 ψ) (Y T : L → Matrix n n ℂ)
    (hT : ∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0) :
    fderiv ℝ (average ν fun Y ↦ ψ Y ^ 2) Y (fun l ↦ T l * Y l) = 0 := by
  set g := average ν fun Y ↦ ψ Y ^ 2 with hg
  let c : ℝ → (L → Matrix n n ℂ) := fun s l ↦ NormedSpace.exp (s • T l) * Y l
  have hc : HasDerivAt c (fun l ↦ T l * Y l) 0 := by
    refine hasDerivAt_pi.2 fun l ↦ ?_
    have h1 := (hasDerivAt_exp_smul_const (T l) (0 : ℝ)).mul_const (Y l)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    exact h1
  have hc0 : c 0 = Y := funext fun l ↦ by simp [c, NormedSpace.exp_zero]
  have hgd := ((contDiff_average_sq ν h).differentiable one_ne_zero (c 0)).hasFDerivAt
  have h2 := hgd.comp_hasDerivAt 0 hc
  have h3 : (fun s ↦ g (c s)) = fun _ ↦ g Y := by
    funext s
    let v : L → specialUnitaryGroup n ℂ := fun l ↦
      ⟨NormedSpace.exp (s • T l), exp_mem_specialUnitaryGroup (hT l).1 (hT l).2 s⟩
    exact average_act ν (fun Y ↦ ψ Y ^ 2) v Y
  have h4 : HasDerivAt (fun s ↦ g (c s)) (fderiv ℝ g (c 0) fun l ↦ T l * Y l) 0 := h2
  rw [h3, hc0] at h4
  exact h4.unique (hasDerivAt_const 0 _)

end LGT.Orbifold
