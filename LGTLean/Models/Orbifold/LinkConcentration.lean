/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.DeterminantDensity

/-!
# Concentration of one orbifold link when both masses tend to infinity

The weight `exp (-α ‖Z Zᴴ - 1‖² - β |det Z - 1|²)` concentrates on the special unitary group when
`α` and `β` tend to infinity, without any relation between the two
(`LGT.Orbifold.tendsto_farIntegral_div`). Two regions are far from the group.

* `‖Z Zᴴ - 1‖² ≥ δ`: the comparison of `LGTLean/Models/Orbifold/DeterminantDensity.lean` is
  uniform in `β`.
* `|det Z - 1|² ≥ δ`: finitely many unitary matrices move every matrix near the unitary group to one
  with determinant near `1`, which compares the integrals uniformly in `α`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The weight of one link with two independent masses. -/
def linkWeight (α β : ℝ) (Z : Matrix n n ℂ) : ℝ :=
  Real.exp (-(α * ‖defect Z‖ ^ 2 + β * ‖Z.det - 1‖ ^ 2))

theorem linkWeight_pos (α β : ℝ) (Z : Matrix n n ℂ) : 0 < linkWeight α β Z := Real.exp_pos _

theorem continuous_norm_defect_sq : Continuous fun Z : Matrix n n ℂ ↦ ‖defect Z‖ ^ 2 :=
  (contDiff_norm_defect_sq (m := 0)).continuous

theorem continuous_norm_det_sq : Continuous fun Z : Matrix n n ℂ ↦ ‖Z.det - 1‖ ^ 2 :=
  (((contDiff_matrix_det (n := n) (m := 0)).continuous.sub continuous_const).norm.pow 2)

theorem continuous_linkWeight (α β : ℝ) : Continuous (linkWeight (n := n) α β) :=
  Real.continuous_exp.comp ((continuous_const.mul continuous_norm_defect_sq).add
    (continuous_const.mul continuous_norm_det_sq)).neg

theorem linkWeight_le {α α' β β' : ℝ} (h : α' ≤ α) (h' : β' ≤ β) (Z : Matrix n n ℂ) :
    linkWeight α β Z ≤ linkWeight α' β' Z :=
  Real.exp_le_exp.2 (neg_le_neg (add_le_add (mul_le_mul_of_nonneg_right h (sq_nonneg _))
    (mul_le_mul_of_nonneg_right h' (sq_nonneg _))))

variable (μ : Measure (Matrix n n ℂ)) [μ.IsAddHaarMeasure]

theorem integrable_linkWeight {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β) :
    Integrable (linkWeight α β) μ := by
  refine ((integrable_exp_neg_mul_norm_sq μ two_pos).const_mul
    (Real.exp (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2))).mono' (continuous_linkWeight α β).aestronglyMeasurable
    (Eventually.of_forall fun Z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (linkWeight_pos _ _ _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h := two_mul_norm_sq_le (κ := 0) le_rfl Z
  rw [linkPotential, zero_mul, add_zero] at h
  have h1 : ‖defect Z‖ ^ 2 ≤ α * ‖defect Z‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hα
  have h2 : 0 ≤ β * ‖Z.det - 1‖ ^ 2 := by positivity
  linarith

/-- The partition function of one link. -/
def linkIntegral (α β : ℝ) : ℝ := ∫ Z, linkWeight α β Z ∂μ

theorem linkIntegral_pos {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β) : 0 < linkIntegral μ α β :=
  have : NeZero μ := ⟨NeZero.ne μ⟩
  integral_exp_pos (integrable_linkWeight μ hα hβ)

/-- The part of the integral of `exp (b ‖Z Zᴴ - 1‖²)` far from the special unitary group. -/
def farIntegral (δ b α β : ℝ) : ℝ :=
  ∫ Z in {Z : Matrix n n ℂ | δ ≤ ‖defect Z‖ ^ 2 ∨ δ ≤ ‖Z.det - 1‖ ^ 2}, linkWeight (α - b) β Z ∂μ

theorem measurableSet_defect_ge (δ : ℝ) :
    MeasurableSet {Z : Matrix n n ℂ | δ ≤ ‖defect Z‖ ^ 2} :=
  (isClosed_le continuous_const continuous_norm_defect_sq).measurableSet

theorem measurableSet_det_ge (δ : ℝ) :
    MeasurableSet {Z : Matrix n n ℂ | δ ≤ ‖Z.det - 1‖ ^ 2} :=
  (isClosed_le continuous_const continuous_norm_det_sq).measurableSet

theorem isCompact_defect_le (δ : ℝ) : IsCompact {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ} := by
  have := isCompact_linkPotential_le (n := n) (κ := 0) le_rfl δ
  simpa [linkPotential] using this

/-! ### Far from the unitary group -/

theorem exists_far_defect_le [Nonempty n] {δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α β : ℝ, b + 1 ≤ α → 0 ≤ α → 1 ≤ α → 1 ≤ β →
      ∫ Z in {Z : Matrix n n ℂ | δ ≤ ‖defect Z‖ ^ 2}, linkWeight (α - b) β Z ∂μ ≤
        C * Real.exp (-(α * (δ / 2))) * linkIntegral μ α β := by
  obtain ⟨C, hC0, hC⟩ := exists_integral_det_le μ (half_pos hδ)
  refine ⟨Real.exp ((b + 1) * δ) * C, by positivity, fun α β hα hα0 hα1 hβ ↦ ?_⟩
  have hβ0 : 0 ≤ β := by linarith
  set T := {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ / 2}
  have hTc : IsCompact T := isCompact_defect_le _
  have h1 : ∫ Z in {Z : Matrix n n ℂ | δ ≤ ‖defect Z‖ ^ 2}, linkWeight (α - b) β Z ∂μ ≤
      Real.exp (-((α - b - 1) * δ)) * ∫ Z, linkWeight 1 β Z ∂μ := by
    rw [← integral_const_mul]
    have hi := (integrable_linkWeight μ (le_refl 1) hβ0).const_mul (Real.exp (-((α - b - 1) * δ)))
    refine (setIntegral_mono_on
      (integrable_linkWeight μ (by linarith) hβ0).integrableOn hi.integrableOn
      (measurableSet_defect_ge δ) fun Z hZ ↦ ?_).trans
      (setIntegral_le_integral hi (Eventually.of_forall fun Z ↦
        mul_nonneg (Real.exp_pos _).le (linkWeight_pos _ _ _).le))
    rw [linkWeight, linkWeight, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hZ' : δ ≤ ‖defect Z‖ ^ 2 := hZ
    nlinarith [mul_le_mul_of_nonneg_left hZ' (by linarith : 0 ≤ α - b - 1)]
  have h2 := hC β hβ
  have h3 : ∫ Z, linkWeight 1 β Z ∂μ =
      ∫ Z : Matrix n n ℂ, Real.exp (-(‖defect Z‖ ^ 2 + β * ‖Z.det - 1‖ ^ 2)) ∂μ := by
    simp only [linkWeight, one_mul]
  have h4 : ∫ Z in T, Real.exp (-(β * ‖Z.det - 1‖ ^ 2)) ∂μ ≤
      Real.exp (α * (δ / 2)) * linkIntegral μ α β := by
    rw [linkIntegral, ← integral_const_mul]
    have hi := (integrable_linkWeight μ hα1 hβ0).const_mul (Real.exp (α * (δ / 2)))
    have hcont : Continuous fun Z : Matrix n n ℂ ↦ Real.exp (-(β * ‖Z.det - 1‖ ^ 2)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_norm_det_sq).neg
    refine (setIntegral_mono_on (hcont.continuousOn.integrableOn_compact hTc) hi.integrableOn
      hTc.measurableSet fun Z hZ ↦ ?_).trans
      (setIntegral_le_integral hi (Eventually.of_forall fun Z ↦
        mul_nonneg (Real.exp_pos _).le (linkWeight_pos _ _ _).le))
    rw [linkWeight, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hZ' : ‖defect Z‖ ^ 2 ≤ δ / 2 := hZ
    linarith [mul_le_mul_of_nonneg_left hZ' hα0]
  calc _ ≤ Real.exp (-((α - b - 1) * δ)) * ∫ Z, linkWeight 1 β Z ∂μ := h1
    _ ≤ Real.exp (-((α - b - 1) * δ)) *
        (C * (Real.exp (α * (δ / 2)) * linkIntegral μ α β)) := by
        rw [h3]; gcongr; exact h2.trans (by gcongr)
    _ = Real.exp (-((α - b - 1) * δ)) * Real.exp (α * (δ / 2)) * C * linkIntegral μ α β := by ring
    _ = Real.exp ((b + 1) * δ) * Real.exp (-(α * (δ / 2))) * C * linkIntegral μ α β := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = _ := by ring

/-! ### Near the unitary group, far from determinant one -/

/-- Finitely many unitary matrices move every matrix near the unitary group to one with
determinant near one. -/
theorem exists_finite_unitary_cover {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ t : Finset (Matrix n n ℂ), (∀ U ∈ t, Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧
      ∀ Z : Matrix n n ℂ, ‖defect Z‖ ^ 2 ≤ δ' → ∃ U ∈ t, ‖(U * Z).det - 1‖ ^ 2 < δ := by
  have hopen : IsOpen {Z : Matrix n n ℂ | ‖Z.det - 1‖ ^ 2 < δ} :=
    isOpen_lt continuous_norm_det_sq continuous_const
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hopen 1 (by simpa using hδ)
  set s := min (r / 2) (1 / 2) with hs
  have hs0 : 0 < s := lt_min (half_pos hr) (by norm_num)
  have hmove : ∀ Z : Matrix n n ℂ, ‖defect Z‖ ^ 2 ≤ s ^ 2 →
      ∃ U : Matrix n n ℂ, (Uᴴ * U = 1 ∧ U * Uᴴ = 1) ∧ ‖(U * Z).det - 1‖ ^ 2 < δ := by
    intro Z hZ
    have h1 : ‖defect Z‖ ≤ s := (sq_le_sq₀ (norm_nonneg _) hs0.le).1 hZ
    obtain ⟨U, h2, h3, h4, -, -⟩ := exists_unitary_second_order (Z := Z)
      (h1.trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
    refine ⟨Uᴴ, ⟨by simpa using h3, by simpa using h2⟩, hrs ?_⟩
    rw [mem_ball_iff_norm]
    have h5 : Uᴴ * Z - 1 = Uᴴ * (Z - U) := by rw [Matrix.mul_sub, h2]
    rw [h5, norm_unitary_mul (by simpa using h3)]
    exact (h4.trans (h1.trans (min_le_left _ _))).trans_lt (half_lt_self hr)
  choose! f hf1 hf2 using hmove
  have hcomp : IsCompact {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ s ^ 2} := isCompact_defect_le _
  obtain ⟨t, ht, htc⟩ := hcomp.elim_nhds_subcover'
    (fun Z _ ↦ {Y : Matrix n n ℂ | ‖(f Z * Y).det - 1‖ ^ 2 < δ}) fun Z hZ ↦
      (isOpen_lt (continuous_norm_det_sq.comp (continuous_const.mul continuous_id))
        continuous_const).mem_nhds (hf2 Z hZ)
  classical
  refine ⟨s ^ 2, by positivity, t.image fun Z ↦ f Z, fun U hU ↦ ?_, fun Z hZ ↦ ?_⟩
  · obtain ⟨Z, -, rfl⟩ := Finset.mem_image.1 hU
    exact hf1 Z Z.property
  · obtain ⟨Y, hY, hYZ⟩ := mem_iUnion₂.1 (ht hZ)
    exact ⟨f Y, Finset.mem_image_of_mem _ hY, hYZ⟩

end LGT.Orbifold
