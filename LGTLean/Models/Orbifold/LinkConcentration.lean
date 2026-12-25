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
    (Real.exp (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2))).mono'
    (continuous_linkWeight α β).aestronglyMeasurable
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
  obtain ⟨t, ht⟩ := hcomp.elim_nhds_subcover'
    (fun Z _ ↦ {Y : Matrix n n ℂ | ‖(f Z * Y).det - 1‖ ^ 2 < δ}) fun Z hZ ↦
      (isOpen_lt (continuous_norm_det_sq.comp (continuous_const.mul continuous_id))
        continuous_const).mem_nhds (hf2 Z hZ)
  classical
  refine ⟨s ^ 2, by positivity, t.image fun Z ↦ f Z.val, fun U hU ↦ ?_, fun Z hZ ↦ ?_⟩
  · obtain ⟨Z, -, rfl⟩ := Finset.mem_image.1 hU
    exact hf1 Z Z.property
  · obtain ⟨Y, hY, hYZ⟩ := mem_iUnion₂.1 (ht hZ)
    exact ⟨f Y, Finset.mem_image_of_mem _ hY, hYZ⟩

/-- Left multiplication by a unitary matrix preserves integrals. -/
theorem integral_unitary_mul {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) (f : Matrix n n ℂ → ℝ) :
    ∫ Z, f (U * Z) ∂μ = ∫ Z, f Z ∂μ := by
  have hι : IsUnitaryHom (unitaryGroup n ℂ).subtype :=
    ⟨fun g ↦ mul_eq_one_comm.1 (mem_unitaryGroup_iff.1 g.property)⟩
  let g : unitaryGroup n ℂ := ⟨U, mem_unitaryGroup_iff.2 (mul_eq_one_comm.1 hU)⟩
  exact (measurePreserving_linearIsometryEquiv μ (mulLeftIsometry hι g)).integral_comp
    (mulLeftIsometry hι g).toHomeomorph.measurableEmbedding f

theorem integrable_unitary_mul {U : Matrix n n ℂ} (hU : Uᴴ * U = 1) {f : Matrix n n ℂ → ℝ}
    (hf : Integrable f μ) : Integrable (fun Z ↦ f (U * Z)) μ := by
  have hι : IsUnitaryHom (unitaryGroup n ℂ).subtype :=
    ⟨fun g ↦ mul_eq_one_comm.1 (mem_unitaryGroup_iff.1 g.property)⟩
  let g : unitaryGroup n ℂ := ⟨U, mem_unitaryGroup_iff.2 (mul_eq_one_comm.1 hU)⟩
  have h := measurePreserving_linearIsometryEquiv μ (mulLeftIsometry hι g)
  exact h.integrable_comp_of_integrable hf

/-- The mass near the unitary group is, uniformly in `α`, at most `exp (β δ)` times the mass with
the determinant term. -/
theorem exists_near_unitary_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ α β : ℝ, 1 ≤ α → 0 ≤ β →
      ∫ Z in {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ'}, linkWeight α 0 Z ∂μ ≤
        M * Real.exp (β * δ) * linkIntegral μ α β := by
  obtain ⟨δ', hδ', t, ht, hcov⟩ := exists_finite_unitary_cover (n := n) hδ
  refine ⟨δ', hδ', t.card, by positivity, fun α β hα hβ ↦ ?_⟩
  set T := {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ'} with hT
  have hTm : MeasurableSet T := (isCompact_defect_le _).measurableSet
  have hi := integrable_linkWeight μ hα hβ
  have hsum : Integrable (fun Z ↦ ∑ U ∈ t, Real.exp (β * δ) * linkWeight α β (U * Z)) μ :=
    integrable_finsetSum _ fun U hU ↦ (integrable_unitary_mul μ (ht U hU).1 hi).const_mul _
  have h0 : ∀ Z, 0 ≤ ∑ U ∈ t, Real.exp (β * δ) * linkWeight α β (U * Z) := fun Z ↦
    Finset.sum_nonneg fun U _ ↦ mul_nonneg (Real.exp_pos _).le (linkWeight_pos _ _ _).le
  calc ∫ Z in T, linkWeight α 0 Z ∂μ
      ≤ ∫ Z in T, ∑ U ∈ t, Real.exp (β * δ) * linkWeight α β (U * Z) ∂μ := by
        refine setIntegral_mono_on (integrable_linkWeight μ hα le_rfl).integrableOn
          hsum.integrableOn hTm fun Z hZ ↦ ?_
        obtain ⟨U, hU, hUZ⟩ := hcov Z hZ
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun U ↦ Real.exp (β * δ) * linkWeight α β (U * Z)) (fun U _ ↦
            mul_nonneg (Real.exp_pos _).le (linkWeight_pos _ _ _).le) hU)
        rw [linkWeight, linkWeight, ← Real.exp_add, norm_defect_unitary_mul (ht U hU).2]
        refine Real.exp_le_exp.2 ?_
        linarith [mul_le_mul_of_nonneg_left hUZ.le hβ]
    _ ≤ ∫ Z, ∑ U ∈ t, Real.exp (β * δ) * linkWeight α β (U * Z) ∂μ :=
        setIntegral_le_integral hsum (Eventually.of_forall h0)
    _ = _ := by
        rw [integral_finsetSum _ fun U hU ↦
          (integrable_unitary_mul μ (ht U hU).1 hi).const_mul _]
        have : ∀ U ∈ t, ∫ Z, Real.exp (β * δ) * linkWeight α β (U * Z) ∂μ =
            Real.exp (β * δ) * linkIntegral μ α β := fun U hU ↦ by
          rw [integral_const_mul, integral_unitary_mul μ (ht U hU).1]; rfl
        rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_assoc]

theorem exists_far_det_le {δ : ℝ} (hδ : 0 < δ) {b : ℝ} (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α β : ℝ, b + 1 ≤ α → 0 ≤ β →
      ∫ Z in {Z : Matrix n n ℂ | δ ≤ ‖Z.det - 1‖ ^ 2}, linkWeight (α - b) β Z ∂μ ≤
        C * Real.exp (-(β * (δ / 2))) * linkIntegral μ α β := by
  obtain ⟨δ', hδ', M, hM0, hM⟩ := exists_near_unitary_le μ (half_pos hδ)
  set A := ∫ Z, linkWeight 1 0 Z ∂μ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun _ ↦ (linkWeight_pos _ _ _).le
  set S := {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ' / 2} with hS
  have hSfin : μ S ≠ ⊤ := (isCompact_defect_le _).measure_lt_top.ne
  set m := μ.real S with hm
  have hm0 : 0 < m := by
    refine ENNReal.toReal_pos (ne_of_gt ?_) hSfin
    have hopen : IsOpen {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 < δ' / 2} :=
      isOpen_lt continuous_norm_defect_sq continuous_const
    exact (hopen.measure_pos μ ⟨1, by simp [defect, hδ']⟩).trans_le
      (measure_mono fun Z (hZ : ‖defect Z‖ ^ 2 < δ' / 2) ↦
        show ‖defect Z‖ ^ 2 ≤ δ' / 2 from hZ.le)
  refine ⟨(Real.exp (b * δ') + A / m * Real.exp ((b + 1) * δ')) * M, by positivity,
    fun α β hα hβ ↦ ?_⟩
  have hα1 : 1 ≤ α := by linarith
  have hα0 : 0 ≤ α := by linarith
  set T := {Z : Matrix n n ℂ | ‖defect Z‖ ^ 2 ≤ δ'} with hT
  have hTm : MeasurableSet T := (isCompact_defect_le _).measurableSet
  set R := ∫ Z in T, linkWeight α 0 Z ∂μ with hR
  have hiα := integrable_linkWeight μ hα1 (le_refl 0)
  have hib := integrable_linkWeight μ (by linarith : 1 ≤ α - b) (le_refl 0)
  have hR1 : Real.exp (-(α * (δ' / 2))) * m ≤ R := by
    have hST : S ⊆ T := fun Z (hZ : ‖defect Z‖ ^ 2 ≤ δ' / 2) ↦
      show ‖defect Z‖ ^ 2 ≤ δ' by linarith
    calc _ = ∫ _Z in S, Real.exp (-(α * (δ' / 2))) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ Z in S, linkWeight α 0 Z ∂μ := by
          refine setIntegral_mono_on (integrableOn_const hSfin) hiα.integrableOn
            (isCompact_defect_le _).measurableSet fun Z hZ ↦ Real.exp_le_exp.2 ?_
          have hZ' : ‖defect Z‖ ^ 2 ≤ δ' / 2 := hZ
          linarith [mul_le_mul_of_nonneg_left hZ' hα0]
      _ ≤ _ := setIntegral_mono_set hiα.integrableOn
          (Eventually.of_forall fun _ ↦ (linkWeight_pos _ _ _).le) (Eventually.of_forall hST)
  have hR0 : 0 ≤ R := le_trans (by positivity) hR1
  -- all of the mass, without the determinant term
  have h1 : ∫ Z, linkWeight (α - b) 0 Z ∂μ ≤
      (Real.exp (b * δ') + A / m * Real.exp ((b + 1) * δ')) * R := by
    rw [← integral_add_compl hTm hib, add_mul]
    refine add_le_add ?_ ?_
    · rw [hR, ← integral_const_mul]
      refine setIntegral_mono_on hib.integrableOn (hiα.const_mul _).integrableOn hTm
        fun Z hZ ↦ ?_
      have hZ' : ‖defect Z‖ ^ 2 ≤ δ' := hZ
      rw [linkWeight, linkWeight, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      linarith [mul_le_mul_of_nonneg_left hZ' hb]
    · have h2 : ∫ Z in Tᶜ, linkWeight (α - b) 0 Z ∂μ ≤ Real.exp (-((α - b - 1) * δ')) * A := by
        rw [hA, ← integral_const_mul]
        have hi1 := (integrable_linkWeight μ (le_refl 1) (le_refl 0)).const_mul
          (Real.exp (-((α - b - 1) * δ')))
        refine (setIntegral_mono_on hib.integrableOn hi1.integrableOn hTm.compl
          fun Z hZ ↦ ?_).trans (setIntegral_le_integral hi1 (Eventually.of_forall fun Z ↦
            mul_nonneg (Real.exp_pos _).le (linkWeight_pos _ _ _).le))
        have hZ' : δ' ≤ ‖defect Z‖ ^ 2 := (not_le.1 hZ).le
        rw [linkWeight, linkWeight, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        linarith [mul_le_mul_of_nonneg_left hZ' (by linarith : 0 ≤ α - b - 1)]
      refine h2.trans ?_
      have h3 : Real.exp (-((α - b - 1) * δ')) ≤
          Real.exp ((b + 1) * δ') * Real.exp (-(α * (δ' / 2))) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith
      calc _ ≤ Real.exp ((b + 1) * δ') * Real.exp (-(α * (δ' / 2))) * A := by gcongr
        _ = A / m * Real.exp ((b + 1) * δ') * (Real.exp (-(α * (δ' / 2))) * m) := by field_simp
        _ ≤ _ := by gcongr
  have h2 : ∫ Z in {Z : Matrix n n ℂ | δ ≤ ‖Z.det - 1‖ ^ 2}, linkWeight (α - b) β Z ∂μ ≤
      Real.exp (-(β * δ)) * ∫ Z, linkWeight (α - b) 0 Z ∂μ := by
    rw [← integral_const_mul]
    refine (setIntegral_mono_on
      (integrable_linkWeight μ (by linarith) hβ).integrableOn (hib.const_mul _).integrableOn
      (measurableSet_det_ge δ) fun Z hZ ↦ ?_).trans
      (setIntegral_le_integral (hib.const_mul _) (Eventually.of_forall fun Z ↦
        mul_nonneg (Real.exp_pos _).le (linkWeight_pos _ _ _).le))
    have hZ' : δ ≤ ‖Z.det - 1‖ ^ 2 := hZ
    rw [linkWeight, linkWeight, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    linarith [mul_le_mul_of_nonneg_left hZ' hβ]
  have hD0 : 0 ≤ linkIntegral μ α β := (linkIntegral_pos μ hα1 hβ).le
  set c := Real.exp (b * δ') + A / m * Real.exp ((b + 1) * δ') with hc
  have hc0 : 0 ≤ c := by positivity
  calc _ ≤ Real.exp (-(β * δ)) * (c * (M * Real.exp (β * (δ / 2)) * linkIntegral μ α β)) :=
        h2.trans (by gcongr; exact h1.trans (by gcongr; exact hM α β hα1 hβ))
    _ = c * M * (Real.exp (-(β * δ)) * Real.exp (β * (δ / 2))) * linkIntegral μ α β := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-! ### Concentration -/

/-- **Concentration of one link**: the part of the mean of `exp (b ‖Z Zᴴ - 1‖²)` far from the
special unitary group tends to zero when both masses tend to infinity, independently. -/
theorem tendsto_farIntegral_div [Nonempty n] {δ : ℝ} (hδ : 0 < δ) {b : ℝ} (hb : 0 ≤ b) :
    Tendsto (fun p : ℝ × ℝ ↦ farIntegral μ δ b p.1 p.2 / linkIntegral μ p.1 p.2)
      (atTop ×ˢ atTop) (𝓝 0) := by
  obtain ⟨C₁, -, h1⟩ := exists_far_defect_le μ hδ b
  obtain ⟨C₂, -, h2⟩ := exists_far_det_le μ hδ hb
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(x * (δ / 2)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (half_pos hδ))
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ C₁ * Real.exp (-(p.1 * (δ / 2))) +
      C₂ * Real.exp (-(p.2 * (δ / 2)))) (atTop ×ˢ atTop) (𝓝 0) := by
    simpa using ((hexp.comp tendsto_fst).const_mul C₁).add ((hexp.comp tendsto_snd).const_mul C₂)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 0)] with p hp
    exact div_nonneg (integral_nonneg fun _ ↦ (linkWeight_pos _ _ _).le)
      (linkIntegral_pos μ hp.1 hp.2).le
  · filter_upwards [(eventually_ge_atTop (b + 1)).prod_mk (eventually_ge_atTop 1)] with p hp
    obtain ⟨hp1, hp2⟩ := hp
    have hβ0 : (0 : ℝ) ≤ p.2 := by linarith
    rw [div_le_iff₀ (linkIntegral_pos μ (by linarith) hβ0), add_mul]
    refine le_trans ?_ (add_le_add (h1 p.1 p.2 hp1 (by linarith) (by linarith) hp2)
      (h2 p.1 p.2 hp1 hβ0))
    have hint : ∀ s : Set (Matrix n n ℂ), IntegrableOn (linkWeight (p.1 - b) p.2) s μ :=
      fun s ↦ (integrable_linkWeight μ (by linarith) hβ0).integrableOn
    set S₁ := {Z : Matrix n n ℂ | δ ≤ ‖defect Z‖ ^ 2} with hS₁
    set S₂ := {Z : Matrix n n ℂ | δ ≤ ‖Z.det - 1‖ ^ 2} with hS₂
    have hU : {Z : Matrix n n ℂ | δ ≤ ‖defect Z‖ ^ 2 ∨ δ ≤ ‖Z.det - 1‖ ^ 2} = S₁ ∪ S₂ := rfl
    rw [farIntegral, hU]
    rw [← union_sdiff_self, setIntegral_union disjoint_sdiff_right
      ((measurableSet_det_ge δ).diff (measurableSet_defect_ge δ)) (hint _) (hint _)]
    refine add_le_add le_rfl (setIntegral_mono_set (hint _)
      (Eventually.of_forall fun _ ↦ (linkWeight_pos _ _ _).le) (Eventually.of_forall ?_))
    exact sdiff_subset

end LGT.Orbifold
