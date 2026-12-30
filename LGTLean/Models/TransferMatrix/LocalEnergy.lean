/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GroupTrial
import LGTLean.Models.TransferMatrix.LinkWeights

/-!
# The kinetic form of the transfer matrix and the electric energy

For a function `φ` of the links that is `C¹` the kinetic form of the transfer matrix converges, as
the time step tends to zero, to half the squared gradient along the group. The estimate
(`LGT.TransferMatrix.IsTemporalWeight.abs_kineticForm_sub_le`) is uniform over functions with a
common first-order expansion, which is what the lower bound of the levels needs.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.TransferMatrix

open Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]

/-- The sum of the distances of the links from the identity. -/
def totalDist (V : L → specialUnitaryGroup n ℂ) : ℝ := ∑ l, dist1 (V l)

theorem totalDist_nonneg (V : L → specialUnitaryGroup n ℂ) : 0 ≤ totalDist V :=
  Finset.sum_nonneg fun _ _ ↦ dist1_nonneg _

theorem continuous_totalDist : Continuous (totalDist (n := n) (L := L)) :=
  continuous_finsetSum _ fun l _ ↦ continuous_dist1.comp (continuous_apply l)

theorem totalDist_pow_four_le (V : L → specialUnitaryGroup n ℂ) :
    totalDist V ^ 4 ≤ (Fintype.card L : ℝ) ^ 3 * ∑ l, dist1 (V l) ^ 4 := by
  have h1 : totalDist V ^ 2 ≤ Fintype.card L * ∑ l, dist1 (V l) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l ↦ dist1 (V l))
    rwa [Finset.card_univ] at this
  have h2 : (∑ l, dist1 (V l) ^ 2) ^ 2 ≤ Fintype.card L * ∑ l, dist1 (V l) ^ 4 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun l ↦ dist1 (V l) ^ 2)
    simp only [← pow_mul] at this
    rwa [Finset.card_univ] at this
  calc totalDist V ^ 4 = (totalDist V ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card L * ∑ l, dist1 (V l) ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (Fintype.card L : ℝ) ^ 2 * (∑ l, dist1 (V l) ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card L : ℝ) ^ 2 * (Fintype.card L * ∑ l, dist1 (V l) ^ 4) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

/-! ### First-order expansions -/

/-- The first-order expansion of a `C¹` function is uniform on compact sets. -/
theorem exists_abs_sub_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ψ : E → ℝ} (hψ : ContDiff ℝ 1 ψ) {K : Set E} (hK : IsCompact K) {η : ℝ}
    (hη : 0 < η) : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ K, ∀ h : E, ‖h‖ ≤ r →
      |ψ (x + h) - ψ x - fderiv ℝ ψ x h| ≤ η * ‖h‖ := by
  have hK' : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK'.uniformContinuousOn_of_continuous (hψ.continuous_fderiv one_ne_zero).continuousOn) η hη
  refine ⟨min 1 (δ / 2), by positivity, fun x hx h hh ↦ ?_⟩
  have hmem : ∀ z ∈ Metric.closedBall x ‖h‖, z ∈ Metric.cthickening 1 K ∧ dist z x < δ :=
    fun z hz ↦ by
      have h1 : dist z x ≤ ‖h‖ := hz
      refine ⟨Metric.mem_cthickening_of_dist_le z x 1 K hx (h1.trans (hh.trans (min_le_left _ _))),
        ?_⟩
      have := hh.trans (min_le_right _ _)
      linarith
  have h0 := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := ψ)
    (f' := fderiv ℝ ψ) (φ := fderiv ℝ ψ x) (C := η)
    (fun z _ ↦ ((hψ.differentiable one_ne_zero) z).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ by
      rw [← dist_eq_norm]
      exact (hu z (hmem z hz).1 x (Metric.self_subset_cthickening K hx) (hmem z hz).2).le)
    (x := x) (y := x + h) (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left])
  rwa [add_sub_cancel_left, Real.norm_eq_abs] at h0

theorem coeLinks_mul (V U : L → specialUnitaryGroup n ℂ) :
    coeLinks (V * U) = coeLinks U + fun l ↦ ((V l : Matrix n n ℂ) - 1) * (U l : Matrix n n ℂ) := by
  funext l
  rw [Pi.add_apply, Matrix.sub_mul, Matrix.one_mul]
  exact (add_sub_cancel _ _).symm

theorem continuous_innF : Continuous fun p : (L → Matrix n n ℂ) × (L → Matrix n n ℂ) ↦
    innF p.1 p.2 :=
  (ContDiff.sum fun l _ ↦ contDiff_inn (m := 0) ((contDiff_apply ℝ _ l).comp contDiff_fst)
    ((contDiff_apply ℝ _ l).comp contDiff_snd)).continuous

theorem continuous_innF_comp {Z : Type*} [TopologicalSpace Z] {f g : Z → L → Matrix n n ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun z ↦ innF (f z) (g z) := by
  have h : Continuous fun z ↦ (f z, g z) := hf.prodMk hg
  have h' := (continuous_innF (n := n) (L := L)).comp h
  exact h'

theorem continuous_innF_groupGrad {φ : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ) :
    Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      innF (groupGrad φ (coeLinks p.2)) (coeLinks p.1) := by
  have h1 : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      groupGrad φ (coeLinks p.2) :=
    (continuous_groupGrad hφ).comp (continuous_coeLinks.comp continuous_snd)
  have h2 : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      coeLinks p.1 := continuous_coeLinks.comp continuous_fst
  exact continuous_innF_comp h1 h2

/-- The map of the links that fixes the group and projects the derivative on it. -/
def towardsLinks (Y : L → Matrix n n ℂ) : L → Matrix n n ℂ := fun l ↦ towards (Y l)

theorem contDiff_towardsLinks : ContDiff ℝ 1 (towardsLinks (n := n) (L := L)) :=
  contDiff_pi.2 fun l ↦ contDiff_towards.comp (contDiff_apply ℝ _ l)

theorem towardsLinks_coeLinks (U : L → specialUnitaryGroup n ℂ) :
    towardsLinks (coeLinks U) = coeLinks U :=
  funext fun l ↦ towards_eq (coeLinks_right U l) (det_coeLinks U l)

theorem fderiv_towardsLinks (U : L → specialUnitaryGroup n ℂ) (H : L → Matrix n n ℂ) :
    fderiv ℝ towardsLinks (coeLinks U) H =
      fun l ↦ lieProj (H l * (coeLinks U l)ᴴ) * coeLinks U l := by
  funext l
  have h1 : HasFDerivAt (fun Y : L → Matrix n n ℂ ↦ towardsLinks Y l)
      ((fderiv ℝ towards (coeLinks U l)).comp (ContinuousLinearMap.proj l)) (coeLinks U) :=
    HasFDerivAt.comp (g := towards) (f := fun Y : L → Matrix n n ℂ ↦ Y l) (coeLinks U)
      (contDiff_towards.differentiable one_ne_zero (coeLinks U l)).hasFDerivAt
      (hasFDerivAt_apply l (coeLinks U))
  have h2 := (hasFDerivAt_pi'.1
    (contDiff_towardsLinks.differentiable one_ne_zero (coeLinks U)).hasFDerivAt) l
  have h3 := DFunLike.congr_fun (h2.unique h1) H
  exact h3.trans (fderiv_towards (coeLinks_right U l) (det_coeLinks U l) (H l))

theorem inn_groupGrad_eq [Nonempty n] (B Y V : Matrix n n ℂ) :
    inn B (lieProj (V - 1) * Y) = inn (lieProj (B * Yᴴ)) V := by
  set A := B * Yᴴ with hA
  have e2 : ∀ T : Matrix n n ℂ, inn B (T * Y) = inn A T := fun T ↦ by
    rw [hA, inn, inn, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc]
  rw [e2, inn_lieProj_comm]
  have e3 : V - 1 = V + (-1 : ℝ) • (1 : Matrix n n ℂ) := by module
  have e4 : inn (lieProj A) 1 = 0 := by
    rw [inn, conjTranspose_lieProj, Matrix.mul_one, trace_neg, trace_lieProj]; simp
  rw [e3, inn_add_right, inn_smul_right, e4, mul_zero, add_zero]

/-- The displacement of the links under left multiplication by `V`. -/
def leftStep (V U : L → specialUnitaryGroup n ℂ) : L → Matrix n n ℂ :=
  fun l ↦ ((V l : Matrix n n ℂ) - 1) * coeLinks U l

theorem norm_leftStep_le (V U : L → specialUnitaryGroup n ℂ) : ‖leftStep V U‖ ≤ totalDist V :=
  (pi_norm_le_iff_of_nonneg (totalDist_nonneg V)).2 fun l ↦ by
    rw [leftStep, norm_mul_unitary (coeLinks_right U l)]
    exact Finset.single_le_sum (f := fun l ↦ dist1 (V l)) (fun _ _ ↦ dist1_nonneg _)
      (Finset.mem_univ l)

theorem fderiv_leftStep [Nonempty n] {φ : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (V U : L → specialUnitaryGroup n ℂ) :
    fderiv ℝ (φ ∘ towardsLinks) (coeLinks U) (leftStep V U) =
      innF (groupGrad φ (coeLinks U)) (coeLinks V) := by
  rw [fderiv_comp _ (by rw [towardsLinks_coeLinks]; exact hφ.differentiable one_ne_zero _)
    (contDiff_towardsLinks.differentiable one_ne_zero _), ContinuousLinearMap.comp_apply,
    fderiv_towardsLinks, towardsLinks_coeLinks, ← innF_grad]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have e1 : leftStep V U l * (coeLinks U l)ᴴ = (V l : Matrix n n ℂ) - 1 := by
    rw [leftStep, Matrix.mul_assoc, coeLinks_right, Matrix.mul_one]
  simp only [e1]
  exact inn_groupGrad_eq _ _ _

/-- **The first-order expansion of a `C¹` function along the group.** -/
theorem exists_abs_sub_groupGrad_le [Nonempty n] {φ : (L → Matrix n n ℂ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {η : ℝ} (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ V U : L → specialUnitaryGroup n ℂ,
        |φ (coeLinks (V * U)) - φ (coeLinks U) - innF (groupGrad φ (coeLinks U)) (coeLinks V)| ≤
          η * totalDist V + C * totalDist V ^ 2 := by
  have hψ : ContDiff ℝ 1 (φ ∘ towardsLinks) := hφ.comp contDiff_towardsLinks
  have hK : IsCompact (range (coeLinks (n := n) (L := L))) := isCompact_range continuous_coeLinks
  obtain ⟨r, hr, h⟩ := exists_abs_sub_fderiv_le hψ hK hη
  have c1 : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      φ (coeLinks (p.1 * p.2)) := hφ.continuous.comp (continuous_coeLinks.comp continuous_mul)
  have c2 : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      φ (coeLinks p.2) := hφ.continuous.comp (continuous_coeLinks.comp continuous_snd)
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_compactSpace _).exists_bound_of_continuous
    ((c1.sub c2).sub (continuous_innF_groupGrad hφ))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM (1, 1))
  refine ⟨M / r ^ 2, by positivity, fun V U ↦ ?_⟩
  have hd := totalDist_nonneg V
  rcases le_total (totalDist V) r with hVr | hVr
  · have h1 := h (coeLinks U) ⟨U, rfl⟩ (leftStep V U) ((norm_leftStep_le V U).trans hVr)
    have e : coeLinks U + leftStep V U = coeLinks (V * U) := (coeLinks_mul V U).symm
    rw [fderiv_leftStep hφ, e, Function.comp, Function.comp, towardsLinks_coeLinks,
      towardsLinks_coeLinks] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_left (norm_leftStep_le V U) hη.le).trans ?_)
    have : 0 ≤ M / r ^ 2 * totalDist V ^ 2 := by positivity
    linarith
  · have h1 : M ≤ M / r ^ 2 * totalDist V ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hVr 2) hM0
    have h2 := hM (V, U)
    rw [Real.norm_eq_abs] at h2
    have : 0 ≤ η * totalDist V := by positivity
    exact h2.trans (by linarith)

/-! ### The kinetic form of functions with a first-order expansion -/

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [IsProbabilityMeasure ν]
  {w : ℝ → specialUnitaryGroup n ℂ → ℝ}

theorem continuous_innF_coeLinks (X : L → Matrix n n ℂ) :
    Continuous fun V : L → specialUnitaryGroup n ℂ ↦ innF X (coeLinks V) :=
  continuous_finsetSum _ fun l _ ↦
    (contDiff_inn (m := 0) contDiff_const contDiff_id).continuous.comp
      (continuous_subtypeVal.comp (continuous_apply l))

/-- **The kinetic form is close to the electric energy**, uniformly over functions `g` with the
first-order expansion `g (V U) = g U + ⟨G U, V⟩ + A o(|V|)` and `|G|² ≤ A²`. -/
theorem IsTemporalWeight.abs_kineticForm_sub_le (hw : IsTemporalWeight ν w) [ν.IsHaarMeasure]
    {C : ℝ → ℝ} (hC : ∀ η, 0 < η → 0 ≤ C η) {ω : ℝ} (hω : 0 < ω) :
    ∀ᶠ τ in 𝓝[>] 0, ∀ (A : ℝ) (g : (L → specialUnitaryGroup n ℂ) → ℝ)
      (G : (L → specialUnitaryGroup n ℂ) → L → Matrix n n ℂ), Continuous g → Continuous G →
      (∀ U l, (G U l)ᴴ = -G U l ∧ trace (G U l) = 0) → (∀ U, sqF (G U) ≤ A ^ 2) →
      (∀ η, 0 < η → ∀ V U, |g (V * U) - g U - innF (G U) (coeLinks V)| ≤
        A * (η * totalDist V + C η * totalDist V ^ 2)) →
      |kineticForm ν w τ g - ∫ U, 1 / 2 * sqF (G U) ∂(haarLinks ν L)| ≤ ω * A ^ 2 := by
  obtain ⟨C₄, hC₄, h4⟩ := hw.moment_four_links (L := L)
  set M : ℝ := (Fintype.card L : ℝ) ^ 3 * C₄ with hM
  have hM0 : 0 ≤ M := by positivity
  -- the parameters
  set θ : ℝ := min 1 (ω / 4) with hθ
  have hθ0 : 0 < θ := by positivity
  set B : ℝ := (1 + 1 / θ) * (1 + M) with hB
  have hB0 : 0 < B := by positivity
  set η : ℝ := min 1 (ω / (8 * B)) with hη
  have hη0 : 0 < η := by positivity
  have hηB : η ^ 2 * B ≤ ω / 8 := by
    have h1 : η ^ 2 ≤ η := by
      have : η ≤ 1 := min_le_left _ _
      nlinarith
    calc _ ≤ ω / (8 * B) * B := mul_le_mul_of_nonneg_right (h1.trans (min_le_right _ _)) hB0.le
      _ = _ := by field_simp
  have hCη := hC η hη0
  have hlim : Tendsto (fun τ : ℝ ↦ (1 + 1 / θ) * C η ^ 2 * M * τ) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun τ : ℝ ↦ (1 + 1 / θ) * C η ^ 2 * M * τ := by fun_prop
    have h := this.tendsto 0
    rw [mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, h4, hw.moment_two_links (L := L)
    (show 0 < min 1 (ω / 4) by positivity), hlim.eventually (gt_mem_nhds
      (show 0 < ω / 8 by positivity))] with τ (hτ : 0 < τ) h4 h2 hsmall A g G hg hG hGl hGA hexp
  have hWc := hw.continuous_links (L := L) hτ
  have hW0 := hw.links_nonneg (L := L) hτ
  have hdc := continuous_totalDist (n := n) (L := L)
  have int : ∀ {F : (L → specialUnitaryGroup n ℂ) → ℝ}, Continuous F →
      Integrable F (haarLinks ν L) := fun hF ↦ integrable_links ν hF
  -- moments of the total distance
  have m4 : ∫ V, linkWeights w τ V * totalDist V ^ 4 ∂(haarLinks ν L) ≤ M * τ ^ 2 := by
    have hc : Continuous fun V : L → specialUnitaryGroup n ℂ ↦
        linkWeights w τ V * ∑ l, dist1 (V l) ^ 4 := hWc.mul (continuous_finsetSum _ fun l _ ↦
      (continuous_dist1.comp (continuous_apply l)).pow 4)
    calc _ ≤ ∫ V, (Fintype.card L : ℝ) ^ 3 *
          (linkWeights w τ V * ∑ l, dist1 (V l) ^ 4) ∂(haarLinks ν L) := by
          refine integral_mono (int (hWc.mul (hdc.pow 4))) ((int hc).const_mul _) fun V ↦ ?_
          change linkWeights w τ V * totalDist V ^ 4 ≤ _
          calc _ ≤ linkWeights w τ V * ((Fintype.card L : ℝ) ^ 3 * ∑ l, dist1 (V l) ^ 4) :=
                mul_le_mul_of_nonneg_left (totalDist_pow_four_le V) (hW0 V)
            _ = _ := by ring
      _ ≤ (Fintype.card L : ℝ) ^ 3 * (C₄ * τ ^ 2) := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [hM]; ring
  have m2 : ∫ V, linkWeights w τ V * totalDist V ^ 2 ∂(haarLinks ν L) ≤ (1 + M) * τ := by
    have i1 : Integrable (fun V ↦ τ * linkWeights w τ V) (haarLinks ν L) := (int hWc).const_mul _
    have i2 : Integrable (fun V ↦ τ⁻¹ * (linkWeights w τ V * totalDist V ^ 4)) (haarLinks ν L) :=
      (int (hWc.mul (hdc.pow 4))).const_mul _
    calc _ ≤ ∫ V, (τ * linkWeights w τ V + τ⁻¹ * (linkWeights w τ V * totalDist V ^ 4))
          ∂(haarLinks ν L) := by
          refine integral_mono (int (hWc.mul (hdc.pow 2))) (i1.add i2) fun V ↦ ?_
          change linkWeights w τ V * totalDist V ^ 2 ≤
            τ * linkWeights w τ V + τ⁻¹ * (linkWeights w τ V * totalDist V ^ 4)
          have h : totalDist V ^ 2 ≤ τ + τ⁻¹ * totalDist V ^ 4 := by
            have e : τ + τ⁻¹ * totalDist V ^ 4 - totalDist V ^ 2 =
                τ⁻¹ * ((τ - totalDist V ^ 2 / 2) ^ 2 + 3 / 4 * totalDist V ^ 4) := by
              field_simp; ring
            have : 0 ≤ τ⁻¹ * ((τ - totalDist V ^ 2 / 2) ^ 2 + 3 / 4 * totalDist V ^ 4) := by
              positivity
            linarith
          calc _ ≤ linkWeights w τ V * (τ + τ⁻¹ * totalDist V ^ 4) :=
                mul_le_mul_of_nonneg_left h (hW0 V)
            _ = _ := by ring
      _ ≤ τ + τ⁻¹ * (M * τ ^ 2) := by
          rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hw.integral_links hτ,
            mul_one]
          gcongr
      _ = _ := by field_simp
  -- one configuration
  have hU : ∀ U, |(2 * τ)⁻¹ * ∫ V, linkWeights w τ V * (g (V * U) - g U) ^ 2 ∂(haarLinks ν L) -
      1 / 2 * sqF (G U)| ≤ ω * A ^ 2 := fun U ↦ by
    set a : (L → specialUnitaryGroup n ℂ) → ℝ := fun V ↦ innF (G U) (coeLinks V) with ha
    have hac : Continuous a := continuous_innF_coeLinks _
    have hgc : Continuous fun V : L → specialUnitaryGroup n ℂ ↦ g (V * U) - g U :=
      (hg.comp (continuous_id.mul continuous_const)).sub continuous_const
    have h2U := h2 (G U) (hGl U)
    set Q := τ⁻¹ * ∫ V, linkWeights w τ V * a V ^ 2 ∂(haarLinks ν L) with hQ
    have hs0 := sqF_nonneg (G U)
    have hθω : min 1 (ω / 4) * sqF (G U) ≤ ω / 4 * A ^ 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hs0).trans
        (mul_le_mul_of_nonneg_left (hGA U) (by positivity))
    have hQle : Q ≤ 2 * A ^ 2 := by
      have h5 := (abs_le.1 h2U).2
      have h6 : min 1 (ω / 4) * sqF (G U) ≤ 1 * sqF (G U) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) hs0
      linarith [hGA U]
    -- the pointwise estimate
    have hpt : ∀ V, |(g (V * U) - g U) ^ 2 - a V ^ 2| ≤ θ * a V ^ 2 +
        (1 + 1 / θ) * (A ^ 2 * (2 * η ^ 2 * totalDist V ^ 2 + 2 * C η ^ 2 * totalDist V ^ 4)) :=
      fun V ↦ by
        set b := g (V * U) - g U - a V with hb
        have h3 : |b| ≤ A * (η * totalDist V + C η * totalDist V ^ 2) := hexp η hη0 V U
        have h4 : b ^ 2 ≤
          A ^ 2 * (2 * η ^ 2 * totalDist V ^ 2 + 2 * C η ^ 2 * totalDist V ^ 4) := by
          have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
          rw [sq_abs] at h5
          refine h5.trans ?_
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          nlinarith [sq_nonneg (η * totalDist V - C η * totalDist V ^ 2)]
        have h5 : (g (V * U) - g U) ^ 2 - a V ^ 2 = 2 * a V * b + b ^ 2 := by rw [hb]; ring
        have h6 : |2 * a V * b| ≤ θ * a V ^ 2 + 1 / θ * b ^ 2 := by
          have e1 : θ * a V ^ 2 + 1 / θ * b ^ 2 - 2 * a V * b = (θ * a V - b) ^ 2 / θ := by
            field_simp; ring
          have e2 : θ * a V ^ 2 + 1 / θ * b ^ 2 + 2 * a V * b = (θ * a V + b) ^ 2 / θ := by
            field_simp; ring
          have p1 : 0 ≤ (θ * a V - b) ^ 2 / θ := by positivity
          have p2 : 0 ≤ (θ * a V + b) ^ 2 / θ := by positivity
          exact abs_le.2 ⟨by linarith, by linarith⟩
        rw [h5]
        calc _ ≤ |2 * a V * b| + |b ^ 2| := abs_add_le _ _
          _ ≤ θ * a V ^ 2 + (1 + 1 / θ) * b ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg b)]; linarith
          _ ≤ _ := by gcongr
    have i1 : Integrable (fun V ↦ linkWeights w τ V * (g (V * U) - g U) ^ 2) (haarLinks ν L) :=
      int (hWc.mul (hgc.pow 2))
    have i2 : Integrable (fun V ↦ linkWeights w τ V * a V ^ 2) (haarLinks ν L) :=
      int (hWc.mul (hac.pow 2))
    have i3 : Integrable (fun V ↦ linkWeights w τ V * totalDist V ^ 2) (haarLinks ν L) :=
      int (hWc.mul (hdc.pow 2))
    have i4 : Integrable (fun V ↦ linkWeights w τ V * totalDist V ^ 4) (haarLinks ν L) :=
      int (hWc.mul (hdc.pow 4))
    have h7 : |(∫ V, linkWeights w τ V * (g (V * U) - g U) ^ 2 ∂(haarLinks ν L)) -
        ∫ V, linkWeights w τ V * a V ^ 2 ∂(haarLinks ν L)| ≤
          θ * (τ * Q) + (1 + 1 / θ) * (A ^ 2 * (2 * η ^ 2 * ((1 + M) * τ) +
            2 * C η ^ 2 * (M * τ ^ 2))) := by
      rw [← integral_sub i1 i2]
      refine abs_integral_le_integral_abs.trans ?_
      have j2 : Integrable (fun V ↦ θ * (linkWeights w τ V * a V ^ 2)) (haarLinks ν L) :=
        i2.const_mul _
      have j3 : Integrable (fun V ↦ (1 + 1 / θ) * A ^ 2 * (2 * η ^ 2) *
          (linkWeights w τ V * totalDist V ^ 2)) (haarLinks ν L) := i3.const_mul _
      have j4 : Integrable (fun V ↦ (1 + 1 / θ) * A ^ 2 * (2 * C η ^ 2) *
          (linkWeights w τ V * totalDist V ^ 4)) (haarLinks ν L) := i4.const_mul _
      have j34 : Integrable (fun V ↦ (1 + 1 / θ) * A ^ 2 * (2 * η ^ 2) *
          (linkWeights w τ V * totalDist V ^ 2) + (1 + 1 / θ) * A ^ 2 * (2 * C η ^ 2) *
            (linkWeights w τ V * totalDist V ^ 4)) (haarLinks ν L) := j3.add j4
      calc _ ≤ ∫ V, (θ * (linkWeights w τ V * a V ^ 2) +
            ((1 + 1 / θ) * A ^ 2 * (2 * η ^ 2) * (linkWeights w τ V * totalDist V ^ 2) +
              (1 + 1 / θ) * A ^ 2 * (2 * C η ^ 2) * (linkWeights w τ V * totalDist V ^ 4)))
                ∂(haarLinks ν L) := by
            refine integral_mono (i1.sub i2).abs (j2.add j34) fun V ↦ ?_
            change |linkWeights w τ V * (g (V * U) - g U) ^ 2 - linkWeights w τ V * a V ^ 2| ≤ _
            rw [← mul_sub, abs_mul, abs_of_nonneg (hW0 V)]
            refine (mul_le_mul_of_nonneg_left (hpt V) (hW0 V)).trans_eq ?_
            ring
        _ = θ * (τ * Q) + ((1 + 1 / θ) * A ^ 2 * (2 * η ^ 2) *
              (∫ V, linkWeights w τ V * totalDist V ^ 2 ∂(haarLinks ν L)) +
            (1 + 1 / θ) * A ^ 2 * (2 * C η ^ 2) *
              ∫ V, linkWeights w τ V * totalDist V ^ 4 ∂(haarLinks ν L)) := by
            rw [integral_add j2 j34, integral_add j3 j4, integral_const_mul,
              integral_const_mul, integral_const_mul, hQ, mul_inv_cancel_left₀ hτ.ne']
        _ ≤ θ * (τ * Q) + ((1 + 1 / θ) * A ^ 2 * (2 * η ^ 2) * ((1 + M) * τ) +
            (1 + 1 / θ) * A ^ 2 * (2 * C η ^ 2) * (M * τ ^ 2)) := by gcongr
        _ = _ := by ring
    -- collect
    have h8 : (2 * τ)⁻¹ * (∫ V, linkWeights w τ V * (g (V * U) - g U) ^ 2 ∂(haarLinks ν L)) -
        1 / 2 * sqF (G U) = (2 * τ)⁻¹ *
          ((∫ V, linkWeights w τ V * (g (V * U) - g U) ^ 2 ∂(haarLinks ν L)) -
            ∫ V, linkWeights w τ V * a V ^ 2 ∂(haarLinks ν L)) + 1 / 2 * (Q - sqF (G U)) := by
      rw [hQ]; field_simp; ring
    rw [h8]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < (2 * τ)⁻¹ by positivity),
      abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    have h9 : (2 * τ)⁻¹ * (θ * (τ * Q) + (1 + 1 / θ) * (A ^ 2 * (2 * η ^ 2 * ((1 + M) * τ) +
        2 * C η ^ 2 * (M * τ ^ 2)))) =
          θ * Q / 2 + A ^ 2 * (η ^ 2 * B) + A ^ 2 * ((1 + 1 / θ) * C η ^ 2 * M * τ) := by
      rw [hB]; field_simp; ring
    have h10 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ (2 * τ)⁻¹ by positivity)
    rw [h9] at h10
    have h11 : θ * Q ≤ ω / 4 * (2 * A ^ 2) :=
      (mul_le_mul_of_nonneg_left hQle hθ0.le).trans
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    have h12 := mul_le_mul_of_nonneg_left hηB (sq_nonneg A)
    have h13 := mul_le_mul_of_nonneg_left hsmall.le (sq_nonneg A)
    have h15 : 0 ≤ ω * A ^ 2 := by positivity
    have h14 : |Q - sqF (G U)| ≤ ω / 4 * A ^ 2 := h2U.trans hθω
    linarith
  -- integrate over the configurations
  have hjoint : Continuous fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      linkWeights w τ p.1 * (g (p.1 * p.2) - g p.2) ^ 2 :=
    (hWc.comp continuous_fst).mul (((hg.comp continuous_mul).sub (hg.comp continuous_snd)).pow 2)
  have hji : Integrable (fun p : (L → specialUnitaryGroup n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      linkWeights w τ p.1 * (g (p.1 * p.2) - g p.2) ^ 2)
        ((haarLinks ν L).prod (haarLinks ν L)) :=
    hjoint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e1 : kineticForm ν w τ g = ∫ U, (2 * τ)⁻¹ *
      ∫ V, linkWeights w τ V * (g (V * U) - g U) ^ 2 ∂(haarLinks ν L) ∂(haarLinks ν L) := by
    rw [kineticForm, integral_const_mul]
    congr 1
    simp only [shiftSq, ← integral_const_mul]
    exact integral_integral_swap hji
  have j1 : Integrable (fun U ↦ (2 * τ)⁻¹ *
      ∫ V, linkWeights w τ V * (g (V * U) - g U) ^ 2 ∂(haarLinks ν L)) (haarLinks ν L) :=
    hji.integral_prod_right.const_mul _
  have j2 : Integrable (fun U ↦ 1 / 2 * sqF (G U)) (haarLinks ν L) :=
    int (continuous_const.mul (continuous_sqF.comp hG))
  rw [e1, ← integral_sub j1 j2]
  have h := norm_integral_le_of_norm_le_const (μ := haarLinks ν L) (C := ω * A ^ 2)
    (f := fun U ↦ (2 * τ)⁻¹ * ∫ V, linkWeights w τ V * (g (V * U) - g U) ^ 2 ∂(haarLinks ν L) -
      1 / 2 * sqF (G U)) (Eventually.of_forall hU)
  simpa using h

end LGT.TransferMatrix
