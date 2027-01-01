/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.Diamagnetic

/-!
# The lower bound of the orbifold ground energy

The Kogut–Susskind form of a function `φ` on `SU(N)^L` is the integral of half the squared gradient
along the group plus a potential `S`; `kogutSusskindEnergy` is the infimum of its Rayleigh
quotients. The ground energy of the orbifold form with mass coefficient `t²` and potential `S`
exceeds the ground energy without `S` by at least the Kogut–Susskind energy, up to errors that
vanish as `t → ∞` (`LGT.Orbifold.exists_lower_bound`).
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
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {ψ : (L → Matrix n n ℂ) → ℝ} {S : (L → Matrix n n ℂ) → ℝ}

/-- The links as matrices. -/
def coeLinks (u : L → specialUnitaryGroup n ℂ) : L → Matrix n n ℂ := fun l ↦ u l

theorem continuous_coeLinks : Continuous (coeLinks (n := n) (L := L)) :=
  continuous_pi fun l ↦ continuous_subtypeVal.comp (continuous_apply l)

/-! ### The Kogut–Susskind form -/

/-- The Kogut–Susskind form of a function of special unitary links: the electric energy, half the
squared gradient along the group, and the potential `S`. -/
def ksForm (S φ : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  ∫ u : L → specialUnitaryGroup n ℂ, (1 / 2 * sqF (groupGrad φ (coeLinks u)) +
    S (coeLinks u) * φ (coeLinks u) ^ 2) ∂(Measure.pi fun _ ↦ ν)

/-- The squared norm in `L²(SU(N)^L)`. -/
def ksNorm (φ : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  ∫ u : L → specialUnitaryGroup n ℂ, φ (coeLinks u) ^ 2 ∂(Measure.pi fun _ ↦ ν)

/-- The infimum of the Rayleigh quotients of the Kogut–Susskind form over `C¹` functions. -/
def kogutSusskindEnergy (S : (L → Matrix n n ℂ) → ℝ) : ℝ :=
  sInf {e | ∃ φ, ContDiff ℝ 1 φ ∧ 0 < ksNorm ν φ ∧ e = ksForm ν S φ / ksNorm ν φ}

theorem ksForm_nonneg (hS : ∀ Y, 0 ≤ S Y) (φ : (L → Matrix n n ℂ) → ℝ) : 0 ≤ ksForm ν S φ :=
  integral_nonneg fun _ ↦ add_nonneg (mul_nonneg (by norm_num) (sqF_nonneg _))
    (mul_nonneg (hS _) (sq_nonneg _))

theorem ksNorm_nonneg (φ : (L → Matrix n n ℂ) → ℝ) : 0 ≤ ksNorm ν φ :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem kogutSusskindEnergy_nonneg (hS : ∀ Y, 0 ≤ S Y) : 0 ≤ kogutSusskindEnergy ν S := by
  refine Real.sInf_nonneg ?_
  rintro e ⟨φ, -, hφ, rfl⟩
  exact div_nonneg (ksForm_nonneg ν hS _) hφ.le

theorem kogutSusskindEnergy_mul_le (hS : ∀ Y, 0 ≤ S Y) {φ : (L → Matrix n n ℂ) → ℝ}
    (hφ : ContDiff ℝ 1 φ) : kogutSusskindEnergy ν S * ksNorm ν φ ≤ ksForm ν S φ := by
  rcases (ksNorm_nonneg ν φ).eq_or_lt with h | h
  · rw [← h, mul_zero]; exact ksForm_nonneg ν hS _
  · rw [← le_div_iff₀ h]
    refine csInf_le ⟨0, ?_⟩ ⟨φ, hφ, h, rfl⟩
    rintro e ⟨χ, -, hχ, rfl⟩
    exact div_nonneg (ksForm_nonneg ν hS _) hχ.le

/-! ### Functions along an orbit -/

/-- The function `U ↦ ψ(U Y)`. -/
def alongOrbit (ψ : (L → Matrix n n ℂ) → ℝ) (Y U : L → Matrix n n ℂ) : ℝ :=
  ψ fun l ↦ U l * Y l

theorem contDiff_mul_right (Y : L → Matrix n n ℂ) :
    ContDiff ℝ 1 fun (U : L → Matrix n n ℂ) l ↦ U l * Y l :=
  contDiff_pi.2 fun l ↦ (Laplace.contDiff_factor l).mul contDiff_const

theorem contDiff_alongOrbit (h : ContDiff ℝ 1 ψ) (Y : L → Matrix n n ℂ) :
    ContDiff ℝ 1 (alongOrbit ψ Y) := h.comp (contDiff_mul_right Y)

theorem eq_of_inn_eq {A B : Matrix n n ℂ} (h : ∀ X, inn A X = inn B X) : A = B := by
  have h1 : inn (A + (-1 : ℝ) • B) (A + (-1 : ℝ) • B) = 0 := by
    rw [inn_comm, inn_add_right, inn_smul_right, inn_comm _ A, inn_comm _ B, h]; ring
  rw [inn_self] at h1
  have h2 : A + (-1 : ℝ) • B = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
  have h3 : A + (-1 : ℝ) • B = A - B := by module
  exact sub_eq_zero.1 (h3 ▸ h2)

theorem grad_alongOrbit (h : ContDiff ℝ 1 ψ) (Y U : L → Matrix n n ℂ) (l : L) :
    grad (alongOrbit ψ Y) U l = grad ψ (fun l ↦ U l * Y l) l * (Y l)ᴴ := by
  refine eq_of_inn_eq fun X ↦ ?_
  have h1 : fderiv ℝ (alongOrbit ψ Y) U (Pi.single l X) =
      fderiv ℝ ψ (fun l ↦ U l * Y l) (Pi.single l (X * Y l)) := by
    refine fderiv_eq_of_hasDerivAt (contDiff_alongOrbit h Y) ?_
    let Z : L → Matrix n n ℂ := fun l ↦ U l * Y l
    let e : L → Matrix n n ℂ := Pi.single l (X * Y l)
    have h2 : HasDerivAt (fun s : ℝ ↦ Z + s • e) e 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add Z
      rw [one_smul] at this
      exact this
    have h3 : HasFDerivAt ψ (fderiv ℝ ψ Z) (Z + (0 : ℝ) • e) := by
      rw [zero_smul, add_zero]
      exact (h.differentiable one_ne_zero _).hasFDerivAt
    refine (h3.comp_hasDerivAt (0 : ℝ) h2).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ congrArg ψ (funext fun k ↦ ?_))
    by_cases hk : k = l
    · subst hk
      simp [Z, e, Matrix.add_mul]
    · simp [Z, e, Pi.single_eq_of_ne hk]
  rw [grad, inn_sharp, Laplace.restrictFactor_apply, h1]
  have h4 : inn (grad ψ (fun l ↦ U l * Y l) l * (Y l)ᴴ) X =
      inn (grad ψ (fun l ↦ U l * Y l) l) (X * Y l) := by
    rw [inn, inn, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc]
  rw [h4, grad, inn_sharp, Laplace.restrictFactor_apply]

theorem groupGrad_alongOrbit (h : ContDiff ℝ 1 ψ) (Y : L → Matrix n n ℂ)
    (u : L → specialUnitaryGroup n ℂ) :
    groupGrad (alongOrbit ψ Y) (coeLinks u) = groupGrad ψ (act u Y) := by
  funext l
  have h1 := grad_alongOrbit h Y (coeLinks u) l
  rw [groupGrad, groupGrad, h1, Matrix.mul_assoc, ← conjTranspose_mul]
  rfl

/-! ### Matrices close to the group -/

theorem defect_sq_le_massPotential {κ : ℝ} (hκ : 0 ≤ κ) (Y : L → Matrix n n ℂ) (l : L) :
    ‖defect (Y l)‖ ^ 2 ≤ massPotential κ Y :=
  (defect_sq_le hκ (Y l)).trans
    (Laplace.le_sumPotential (linkPotential_nonneg hκ) Y l)

theorem massPotential_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (Y : L → Matrix n n ℂ) :
    0 ≤ massPotential κ Y := Laplace.sumPotential_nonneg (linkPotential_nonneg hκ) Y

theorem continuous_massPotential (κ : ℝ) : Continuous (massPotential (n := n) (L := L) κ) :=
  continuous_sumPotential κ

theorem massPotential_act (κ : ℝ) (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    massPotential κ (act u Y) = massPotential κ Y :=
  Finset.sum_congr rfl fun l _ ↦ linkPotential_unitary_mul (unitary_right (u l))
    (Or.inr (mem_specialUnitaryGroup_iff.1 (u l).property).2) (Y l)

/-- Links with small mass potential are close to the group, and `S` varies little when they are
replaced by the group elements. -/
theorem exists_near_group [Nonempty n] {κ : ℝ} (hκ : 0 < κ) (hS : Continuous S) {ω : ℝ}
    (hω : 0 < ω) : ∃ δ : ℝ, 0 < δ ∧ ∀ Y : L → Matrix n n ℂ, massPotential κ Y ≤ δ →
      maxDefect Y ≤ ω ∧ ∃ k : L → specialUnitaryGroup n ℂ,
        ∀ u : L → specialUnitaryGroup n ℂ, |S (act u (act k Y)) - S (coeLinks u)| ≤ ω := by
  -- uniformity over the compact group
  have hcont : Continuous fun p : (L → Matrix n n ℂ) × (L → specialUnitaryGroup n ℂ) ↦
      |S (act p.2 p.1) - S (coeLinks p.2)| :=
    ((hS.comp (continuous_act.comp (continuous_snd.prodMk continuous_fst))).sub
      (hS.comp (continuous_coeLinks.comp continuous_snd))).abs
  have hone : ∀ u : L → specialUnitaryGroup n ℂ, act u (fun _ ↦ 1) = coeLinks u := fun u ↦
    funext fun l ↦ Matrix.mul_one _
  have hev : ∀ᶠ Y in 𝓝 (fun _ : L ↦ (1 : Matrix n n ℂ)),
      ∀ u ∈ (Set.univ : Set (L → specialUnitaryGroup n ℂ)),
        |S (act u Y) - S (coeLinks u)| < ω := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ ↦ ?_
    refine hcont.continuousAt.eventually (gt_mem_nhds ?_)
    simp only [hone, sub_self, abs_zero]
    exact hω
  obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨c, -⟩ := exists_certificate_specialUnitary (n := n) hκ
  have hV1 := contDiff_linkPotential (n := n) (m := 1) κ
  let cc := c.pi hV1 (linkPotential_nonneg hκ.le) L
  set q : ℝ := Fintype.card L + 1 with hq
  have hq0 : 0 < q := by positivity
  have hC : 0 < cc.C + 1 := by linarith [cc.C_nonneg]
  refine ⟨min cc.δ (min ((ω / q) ^ 2) ((r / 2) ^ 2 / (cc.C + 1))),
    lt_min cc.δ_pos (lt_min (by positivity) (by positivity)), fun Y hY ↦ ⟨?_, ?_⟩⟩
  · have h1 : ∀ l, ‖defect (Y l)‖ ≤ ω / q := fun l ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      exact (defect_sq_le_massPotential hκ.le Y l).trans
        (hY.trans ((min_le_right _ _).trans (min_le_left _ _)))
    calc maxDefect Y ≤ ∑ _l : L, ω / q := Finset.sum_le_sum fun l _ ↦ h1 l
      _ = Fintype.card L * (ω / q) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ q * (ω / q) := by gcongr; rw [hq]; linarith
      _ = ω := by field_simp
  · obtain ⟨k, hk, hk1, -⟩ := cc.near Y (hY.trans (min_le_left _ _))
    let k' : L → specialUnitaryGroup n ℂ := fun l ↦ ⟨k l, hk l (mem_univ l)⟩
    refine ⟨k'⁻¹, fun u ↦ (hrb ?_ u (mem_univ u)).le⟩
    have h2 : ‖Y - k‖ < r := by
      have h3 : ‖Y - k‖ ^ 2 ≤ (r / 2) ^ 2 := by
        refine hk1.trans ?_
        have h4 : massPotential κ Y ≤ (r / 2) ^ 2 / (cc.C + 1) :=
          hY.trans ((min_le_right _ _).trans (min_le_right _ _))
        have h5 := massPotential_nonneg hκ.le Y
        rw [le_div_iff₀ hC] at h4
        change cc.C * massPotential κ Y ≤ _
        nlinarith
      have := (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 h3
      linarith
    have h6 : act k'⁻¹ k = fun _ ↦ 1 := funext fun l ↦ by
      change (((k' l)⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) * (k' l : Matrix n n ℂ) = 1
      have := congrArg (Subtype.val) (inv_mul_cancel (k' l))
      exact this
    have h7 : act k'⁻¹ Y - (fun _ ↦ 1) = act k'⁻¹ (Y - k) := by
      rw [← h6]
      funext l
      simp only [act, Pi.sub_apply, Matrix.mul_sub]
    rw [dist_eq_norm, h7, norm_act]
    exact h2

/-- **The Kogut–Susskind energy on an orbit close to the group.** -/
theorem orbit_lower_bound [ν.IsHaarMeasure] (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S)
    (h : ContDiff ℝ 1 ψ) {Y : L → Matrix n n ℂ} {ω : ℝ} (hω : 0 < ω) (hd : maxDefect Y ≤ ω)
    {k : L → specialUnitaryGroup n ℂ}
    (hk : ∀ u : L → specialUnitaryGroup n ℂ, |S (act u (act k Y)) - S (coeLinks u)| ≤ ω) :
    (kogutSusskindEnergy ν S / (1 + ω) - ω) * average ν (fun Y ↦ ψ Y ^ 2) Y ≤
      average ν (fun Y ↦ 1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) + S Y * ψ Y ^ 2) Y := by
  set K := kogutSusskindEnergy ν S with hK
  have hcg := continuous_sqF.comp (continuous_groupGrad h)
  have hcd : Continuous fun Y : L → Matrix n n ℂ ↦ sqF (groupGrad ψ Y) / (1 + maxDefect Y) :=
    hcg.div (continuous_const.add continuous_maxDefect) fun Y ↦ by
      have := maxDefect_nonneg Y
      positivity
  rw [← average_act ν (fun Y ↦ ψ Y ^ 2) k Y, ← average_act ν (fun Y ↦ 1 / 2 *
    (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) + S Y * ψ Y ^ 2) k Y]
  set Y' := act k Y with hY'
  have hd' : maxDefect Y' ≤ ω := by rw [hY', maxDefect_act]; exact hd
  have h1 := kogutSusskindEnergy_mul_le ν hS (contDiff_alongOrbit h Y')
  have hN : ksNorm ν (alongOrbit ψ Y') = average ν (fun Y ↦ ψ Y ^ 2) Y' := rfl
  rw [hN] at h1
  have hF : ksForm ν S (alongOrbit ψ Y') = ∫ u : L → specialUnitaryGroup n ℂ,
      (1 / 2 * sqF (groupGrad ψ (act u Y')) + S (coeLinks u) * ψ (act u Y') ^ 2)
        ∂(Measure.pi fun _ ↦ ν) := by
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [groupGrad_alongOrbit h]
    rfl
  rw [hF] at h1
  set A := average ν (fun Y ↦ ψ Y ^ 2) Y' with hA
  have hi2 := integrable_act ν (g := fun Y ↦ ψ Y ^ 2) (h.continuous.pow 2) Y'
  have hi3 := integrable_act ν (g := fun Y ↦ 1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) +
    S Y * ψ Y ^ 2) ((continuous_const.mul hcd).add (hSc.mul (h.continuous.pow 2))) Y'
  have hi1 : Integrable (fun u : L → specialUnitaryGroup n ℂ ↦
      1 / 2 * sqF (groupGrad ψ (act u Y')) + S (coeLinks u) * ψ (act u Y') ^ 2)
      (Measure.pi fun _ ↦ ν) :=
    ((integrable_act ν hcg Y').const_mul _).add
      (((hSc.comp continuous_coeLinks).mul ((h.continuous.pow 2).comp
        (continuous_act_left Y'))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  have h2 : (1 + ω)⁻¹ * (∫ u : L → specialUnitaryGroup n ℂ,
      (1 / 2 * sqF (groupGrad ψ (act u Y')) + S (coeLinks u) * ψ (act u Y') ^ 2)
        ∂(Measure.pi fun _ ↦ ν)) - ω * A ≤
      average ν (fun Y ↦ 1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) + S Y * ψ Y ^ 2) Y' := by
    rw [hA, average, average, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    refine integral_mono ((hi1.const_mul _).sub (hi2.const_mul _)) hi3 fun u ↦ ?_
    have e1 : maxDefect (act u Y') ≤ ω := by rw [maxDefect_act]; exact hd'
    have e0 := maxDefect_nonneg (act u Y')
    have e2 : (1 + ω)⁻¹ * sqF (groupGrad ψ (act u Y')) ≤
        sqF (groupGrad ψ (act u Y')) / (1 + maxDefect (act u Y')) := by
      rw [← div_eq_inv_mul]
      have := sqF_nonneg (groupGrad ψ (act u Y'))
      gcongr
    have e3 := (abs_le.1 (hk u)).1
    have e4 : (1 + ω)⁻¹ * S (coeLinks u) ≤ S (coeLinks u) :=
      mul_le_of_le_one_left (hS _) (inv_le_one_of_one_le₀ (by linarith))
    have e5 : (1 + ω)⁻¹ * S (coeLinks u) - ω ≤ S (act u Y') := by linarith
    have e6 := mul_le_mul_of_nonneg_right e5 (sq_nonneg (ψ (act u Y')))
    simp only
    linarith
  have h3 : (K / (1 + ω) - ω) * A = (1 + ω)⁻¹ * (K * A) - ω * A := by ring
  rw [h3]
  refine le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left h1 (by positivity)) _) h2

/-! ### The lower bound -/

variable {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure]

set_option maxHeartbeats 500000 in
-- The comparison combines the localization, radial and group energy bounds.
theorem lower_bound_approx [Nonempty n] [ν.IsHaarMeasure] {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {ω δ : ℝ} (hω : 0 < ω)
    (hnear : ∀ Y : L → Matrix n n ℂ, massPotential κ Y ≤ δ →
      maxDefect Y ≤ ω ∧ ∃ k : L → specialUnitaryGroup n ℂ,
        ∀ u : L → specialUnitaryGroup n ℂ, |S (act u (act k Y)) - S (coeLinks u)| ≤ ω)
    {τ ε : ℝ} (hτ : 0 ≤ τ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hfar : kogutSusskindEnergy ν S ≤ ε * τ * δ) (hψ : IsTest ψ) {η : ℝ} (hη : 0 < η) :
    (1 - ε) * groundEnergy μ (fun Y ↦ τ * massPotential κ Y) * normSqF μ (radialPart ν η ψ) +
      (kogutSusskindEnergy ν S / (1 + ω) - ω) * normSqF μ ψ ≤
        formOf μ (fun Y ↦ τ * massPotential κ Y + S Y) ψ := by
  set K := kogutSusskindEnergy ν S with hK
  have hK0 : 0 ≤ K := kogutSusskindEnergy_nonneg ν hS
  have hVc := continuous_massPotential (n := n) (L := L) κ
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  have hf := isTest_radialPart ν hη hψ
  have hψc := hψ.contDiff.continuous
  -- the form of the radial part
  have h1 : (1 - ε) * groundEnergy μ (fun Y ↦ τ * massPotential κ Y) *
      normSqF μ (radialPart ν η ψ) ≤
        formOf μ (fun Y ↦ (1 - ε) * (τ * massPotential κ Y)) (radialPart ν η ψ) := by
    refine (mul_le_mul_of_nonneg_right ?_ (normSqF_nonneg _)).trans
      (groundEnergy_mul_le (fun Y ↦ mul_nonneg (by linarith) (mul_nonneg hτ (hV0 Y))) hf)
    by_cases hne : ∃ ψ : (L → Matrix n n ℂ) → ℝ, IsTest ψ ∧ 0 < normSqF μ ψ
    · exact mul_groundEnergy_le hne (fun Y ↦ mul_nonneg hτ (hV0 Y))
        (continuous_const.mul hVc) (by linarith) (by linarith)
    · have he : ∀ W : (L → Matrix n n ℂ) → ℝ, groundEnergy μ W = 0 := fun W ↦ by
        have : {e | ∃ ψ, IsTest ψ ∧ 0 < normSqF μ ψ ∧ e = formOf μ W ψ / normSqF μ ψ} = ∅ :=
          eq_empty_of_forall_notMem fun e ⟨ψ, h1, h2, _⟩ ↦ hne ⟨ψ, h1, h2⟩
        rw [groundEnergy, this, Real.sInf_empty]
      rw [he, he, mul_zero]
  refine (add_le_add h1 le_rfl).trans ?_
  -- both sides as integrals of averages
  have hcd : Continuous fun Y : L → Matrix n n ℂ ↦ sqF (groupGrad ψ Y) / (1 + maxDefect Y) :=
    (continuous_sqF.comp (continuous_groupGrad hψ.contDiff)).div
      (continuous_const.add continuous_maxDefect) fun Y ↦ by
        have := maxDefect_nonneg Y
        positivity
  have hsq := integral_average ν (μ := μ) (g := fun Y ↦ ψ Y ^ 2) (hψc.pow 2)
    (hasCompactSupport_sq hψ.hasCompactSupport)
  have hWc : Continuous fun Y : L → Matrix n n ℂ ↦ τ * massPotential κ Y + S Y :=
    (continuous_const.mul hVc).add hSc
  have hform := integral_average ν (μ := μ)
    (g := fun Y ↦ 1 / 2 * sqF (grad ψ Y) + (τ * massPotential κ Y + S Y) * ψ Y ^ 2)
    ((continuous_const.mul (continuous_sqF_grad hψ.contDiff)).add (hWc.mul (hψc.pow 2)))
    ((hasCompactSupport_sqF_grad hψ.hasCompactSupport).mul_left.add
      (hasCompactSupport_sq hψ.hasCompactSupport).mul_left)
  have hfi := hf.integrable_form (μ := μ) (W := fun Y ↦ (1 - ε) * (τ * massPotential κ Y))
    (continuous_const.mul (continuous_const.mul hVc))
  rw [formOf, formOf, normSqF, ← hform.2, ← hsq.2, ← integral_const_mul,
    ← integral_add hfi (hsq.1.const_mul _)]
  refine integral_mono (hfi.add (hsq.1.const_mul _)) hform.1 fun Y ↦ ?_
  simp only
  set A := average ν (fun Y ↦ ψ Y ^ 2) Y with hA
  have hA0 : 0 ≤ A := average_sq_nonneg ν ψ Y
  have h2 := sqF_grad_radialPart_le ν hη hψ Y
  have h3 := (radialPart_sq_bounds ν hη ψ Y).1
  -- the average of the integrand
  have hi1 := integrable_act ν (continuous_transverse hψ.contDiff) Y
  have hi2 := integrable_act ν (g := fun Y ↦ ψ Y ^ 2) (hψc.pow 2) Y
  have hi3 := integrable_act ν (g := fun Y ↦ 1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) +
    S Y * ψ Y ^ 2) ((continuous_const.mul hcd).add (hSc.mul (hψc.pow 2))) Y
  have h4 : average ν (fun Y ↦ 1 / 2 * sqF (grad ψ Y) +
      (τ * massPotential κ Y + S Y) * ψ Y ^ 2) Y = 1 / 2 * average ν (transverse ψ) Y +
        τ * massPotential κ Y * A + average ν (fun Y ↦
          1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) + S Y * ψ Y ^ 2) Y := by
    have hi12 : Integrable (fun u : L → specialUnitaryGroup n ℂ ↦
        1 / 2 * transverse ψ (act u Y) + τ * massPotential κ Y * ψ (act u Y) ^ 2)
        (Measure.pi fun _ ↦ ν) := (hi1.const_mul _).add (hi2.const_mul _)
    rw [hA, average, average, average, average, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (hi1.const_mul _) (hi2.const_mul _), ← integral_add hi12 hi3]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [massPotential_act, transverse]
    ring
  rw [h4]
  -- the orbit
  have h5 : (K / (1 + ω) - ω) * A ≤ ε * (τ * massPotential κ Y) * A + average ν (fun Y ↦
      1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) + S Y * ψ Y ^ 2) Y := by
    have hn1 : 0 ≤ ε * (τ * massPotential κ Y) * A :=
      mul_nonneg (mul_nonneg hε0 (mul_nonneg hτ (hV0 Y))) hA0
    rcases le_or_gt (massPotential κ Y) δ with h | h
    · obtain ⟨hd, k, hk⟩ := hnear Y h
      have := orbit_lower_bound ν hS hSc hψ.contDiff hω hd hk
      linarith
    · have hn2 : 0 ≤ average ν (fun Y ↦
          1 / 2 * (sqF (groupGrad ψ Y) / (1 + maxDefect Y)) + S Y * ψ Y ^ 2) Y := by
        refine integral_nonneg fun u ↦ ?_
        have e1 := sqF_nonneg (groupGrad ψ (act u Y))
        have e2 := maxDefect_nonneg (act u Y)
        have e3 := hS (act u Y)
        simp only [Pi.zero_apply]
        positivity
      have e4 : K / (1 + ω) ≤ K := div_le_self hK0 (by linarith)
      have e5 : K ≤ ε * (τ * massPotential κ Y) := by
        refine hfar.trans ?_
        rw [mul_assoc]
        gcongr
      have e6 : (K / (1 + ω) - ω) * A ≤ ε * (τ * massPotential κ Y) * A :=
        mul_le_mul_of_nonneg_right (by linarith) hA0
      linarith
  have h6 : (1 - ε) * (τ * massPotential κ Y) * radialPart ν η ψ Y ^ 2 ≤
      (1 - ε) * (τ * massPotential κ Y) * A :=
    mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) (mul_nonneg hτ (hV0 Y)))
  linarith

/-- The norm of the radial part tends to the norm of `ψ`. -/
theorem exists_normSqF_radialPart (hψ : IsTest ψ) : ∃ I : ℝ, 0 ≤ I ∧ ∀ η : ℝ, 0 < η →
    normSqF μ ψ - 2 * η * I ≤ normSqF μ (radialPart ν η ψ) := by
  have hsq := integral_average ν (μ := μ) (g := fun Y ↦ ψ Y ^ 2)
    (hψ.contDiff.continuous.pow 2) (hasCompactSupport_sq hψ.hasCompactSupport)
  have hi : Integrable (fun Y ↦ √(average ν (fun Y ↦ ψ Y ^ 2) Y)) μ :=
    ((contDiff_average_sq ν hψ.contDiff).continuous.sqrt).integrable_of_hasCompactSupport
      ((hasCompactSupport_average ν (hasCompactSupport_sq hψ.hasCompactSupport)).mono
        fun Y hY h' ↦ hY (by simp [h']))
  refine ⟨∫ Y, √(average ν (fun Y ↦ ψ Y ^ 2) Y) ∂μ, integral_nonneg fun _ ↦ Real.sqrt_nonneg _,
    fun η hη ↦ ?_⟩
  rw [normSqF, normSqF, ← hsq.2, ← integral_const_mul, ← integral_sub hsq.1 (hi.const_mul _)]
  exact integral_mono (hsq.1.sub (hi.const_mul _)) (isTest_radialPart ν hη hψ).integrable_sq
    fun Y ↦ (radialPart_sq_bounds ν hη ψ Y).2

/-- **The lower bound of the ground energy**: with the potential `S` it exceeds the ground energy
without `S` by the Kogut–Susskind energy, up to errors controlled by `ω` and `ε`. -/
theorem exists_lower_bound [Nonempty n] [ν.IsHaarMeasure] {κ : ℝ} (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {ω : ℝ} (hω : 0 < ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ τ ε : ℝ, 0 ≤ τ → 0 ≤ ε → ε ≤ 1 →
      kogutSusskindEnergy ν S ≤ ε * τ * δ → ∀ ψ : (L → Matrix n n ℂ) → ℝ, IsTest ψ →
        ((1 - ε) * groundEnergy μ (fun Y ↦ τ * massPotential κ Y) +
          (kogutSusskindEnergy ν S / (1 + ω) - ω)) * normSqF μ ψ ≤
            formOf μ (fun Y ↦ τ * massPotential κ Y + S Y) ψ := by
  obtain ⟨δ, hδ, hnear⟩ := exists_near_group (n := n) (L := L) hκ hSc hω
  refine ⟨δ, hδ, fun τ ε hτ hε0 hε1 hfar ψ hψ ↦ ?_⟩
  obtain ⟨I, hI0, hI⟩ := exists_normSqF_radialPart ν (μ := μ) hψ
  set c := (1 - ε) * groundEnergy μ (fun Y ↦ τ * massPotential κ Y) with hc
  have hc0 : 0 ≤ c := mul_nonneg (by linarith)
    (groundEnergy_nonneg fun Y ↦ mul_nonneg hτ (massPotential_nonneg hκ.le Y))
  set d := kogutSusskindEnergy ν S / (1 + ω) - ω
  have key : ∀ η : ℝ, 0 < η → c * (normSqF μ ψ - 2 * η * I) + d * normSqF μ ψ ≤
      formOf μ (fun Y ↦ τ * massPotential κ Y + S Y) ψ := fun η hη ↦
    (add_le_add (mul_le_mul_of_nonneg_left (hI η hη) hc0) le_rfl).trans
      (lower_bound_approx ν hκ hS hSc hω hnear hτ hε0 hε1 hfar hψ hη)
  have hlim : Tendsto (fun η : ℝ ↦ c * (normSqF μ ψ - 2 * η * I) + d * normSqF μ ψ) (𝓝[>] 0)
      (𝓝 (c * (normSqF μ ψ - 2 * 0 * I) + d * normSqF μ ψ)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  have h := le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη ↦ key η hη)
  refine le_trans (le_of_eq ?_) h
  ring

end LGT.Orbifold
