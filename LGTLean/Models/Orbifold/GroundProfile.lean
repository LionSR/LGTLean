/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GaugeInvariantEnergy
import LGTLean.Models.Orbifold.LinkProfile
import LGTLean.Net.Divergence

/-!
# The approximate ground state of the scalars

Let `V` be the mass potential of finitely many links and `Φ₀` the sum of the profiles of the links.
Near `SU(N)^L` the function `Φ₀` solves `½ |∇Φ₀|² = V` up to third order, and
`e₀ = ½ ΔΦ₀` is constant on `SU(N)^L` (`LGT.Orbifold.zeroPoint`). A truncation `Φ` of
`(1 - ρ) Φ₀` satisfies, for large `t` and everywhere,

  `t² V - ½ t² |∇Φ|² + ½ t ΔΦ ≥ t (e₀ - δ)`

(`LGT.Orbifold.exists_truncatedProfile`). So the ground energy of `-½ Δ + t² V` is at least
`t (e₀ - δ)`, and the excess energy bounds the gradient of `ψ exp (t Φ)`.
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

/-! ### Gradients of functions of a function -/

theorem contDiff_grad {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 2 ψ) :
    ContDiff ℝ 1 (grad ψ) := by
  refine contDiff_pi.2 fun l ↦ ?_
  change ContDiff ℝ 1 fun Y ↦ sharp (Laplace.restrictFactor (Matrix n n ℂ) l (fderiv ℝ ψ Y))
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := h.fderiv_right (by norm_num)
  exact ((sharp (n := n)).contDiff (n := 1)).comp
    ((Laplace.restrictFactor (Matrix n n ℂ) l).contDiff.comp h1)

theorem grad_of_fderiv {f g : (L → Matrix n n ℂ) → ℝ} {Y : L → Matrix n n ℂ} {c : ℝ}
    (h : fderiv ℝ f Y = c • fderiv ℝ g Y) : grad f Y = c • grad g Y := by
  funext l
  simp only [grad, h, map_smul, Pi.smul_apply]

theorem grad_comp {T T' : ℝ → ℝ} (hT : ∀ x, HasDerivAt T (T' x) x)
    {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ) (Y : L → Matrix n n ℂ) :
    grad (fun Y ↦ T (ψ Y)) Y = T' (ψ Y) • grad ψ Y :=
  grad_of_fderiv ((hT (ψ Y)).comp_hasFDerivAt Y
    (h.differentiable one_ne_zero Y).hasFDerivAt).fderiv

/-- The gradient of an invariant function is equivariant. -/
theorem grad_act {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 1 ψ)
    (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, ψ (act u Y) = ψ Y)
    (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    grad ψ (act u Y) = act u (grad ψ Y) := by
  let R := (linkAction L (isUnitaryHom_subtype (n := n)) u).toContinuousLinearEquiv
  have hR : ∀ X, R X = act u X := fun _ ↦ rfl
  have h1 : HasFDerivAt (fun X ↦ ψ (R X)) ((fderiv ℝ ψ (R Y)).comp
      (R : (L → Matrix n n ℂ) →L[ℝ] (L → Matrix n n ℂ))) Y :=
    (h.differentiable one_ne_zero (R Y)).hasFDerivAt.comp Y R.hasFDerivAt
  have h2 : (fun X ↦ ψ (R X)) = ψ := funext fun X ↦ hinv u X
  rw [h2] at h1
  funext l
  refine eq_of_inn_eq fun X ↦ ?_
  -- test against `u X`
  have h3 : X = (u l : Matrix n n ℂ) * ((u l : Matrix n n ℂ)ᴴ * X) := by
    rw [← Matrix.mul_assoc, unitary_right, Matrix.one_mul]
  have h4 : act u (Pi.single l ((u l : Matrix n n ℂ)ᴴ * X)) = Pi.single l X := by
    funext l'
    rcases eq_or_ne l' l with rfl | hne
    · simp only [act, Pi.single_eq_same]; exact h3.symm
    · simp only [act, Pi.single_eq_of_ne hne, Matrix.mul_zero]
  have h5 : fderiv ℝ ψ Y (Pi.single l ((u l : Matrix n n ℂ)ᴴ * X)) =
      fderiv ℝ ψ (act u Y) (Pi.single l X) := by
    rw [h1.fderiv, ← h4]; rfl
  have h6 : inn (act u (grad ψ Y) l) X = inn (grad ψ Y l) ((u l : Matrix n n ℂ)ᴴ * X) := by
    rw [act, inn, inn, conjTranspose_mul, Matrix.mul_assoc]
  rw [h6, grad, grad, inn_sharp, inn_sharp, Laplace.restrictFactor_apply,
    Laplace.restrictFactor_apply, h5]

/-! ### The profile of all links -/

variable {κ α β γ : ℝ}

/-- The sum of the profiles of the links. -/
def profile (α β γ : ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  Laplace.sumPotential L (linkProfile α β γ) Y

theorem contDiff_profile {m : WithTop ℕ∞} : ContDiff ℝ m (profile (n := n) (L := L) α β γ) :=
  Laplace.contDiff_sumPotential contDiff_linkProfile

theorem profile_nonneg (h : IsProfile n κ α β γ) (Y : L → Matrix n n ℂ) : 0 ≤ profile α β γ Y :=
  Laplace.sumPotential_nonneg (linkProfile_nonneg h) Y

theorem profile_act (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    profile α β γ (act u Y) = profile α β γ Y :=
  Finset.sum_congr rfl fun l _ ↦ linkProfile_unitary_mul (unitary_right (u l))
    (mem_specialUnitaryGroup_iff.1 (u l).property).2 (Y l)

theorem profile_biAct (a b : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    profile α β γ (biAct a b Y) = profile α β γ Y := by
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hd : ∀ a : specialUnitaryGroup n ℂ, (a : Matrix n n ℂ).det = 1 := fun a ↦
    (mem_specialUnitaryGroup_iff.1 a.property).2
  change linkProfile α β γ ((a l : Matrix n n ℂ) * Y l * (b l : Matrix n n ℂ)ᴴ) = _
  rw [Matrix.mul_assoc, linkProfile_unitary_mul (unitary_right _) (hd _), linkProfile, linkProfile,
    defect_mul_conjTranspose, det_mul, det_conjTranspose, hd, star_one, mul_one,
    norm_mul_unitary (by rw [conjTranspose_conjTranspose]; exact unitary_left _)]

theorem grad_profile (Y : L → Matrix n n ℂ) (l : L) :
    grad (profile α β γ) Y l = sharp (fderiv ℝ (linkProfile α β γ) (Y l)) := by
  rw [grad]
  congr 1
  ext X
  rw [Laplace.restrictFactor_apply]
  change fderiv ℝ (Laplace.sumPotential L (linkProfile α β γ)) Y (Pi.single l X) = _
  rw [Laplace.fderiv_sumPotential contDiff_linkProfile, Finset.sum_eq_single l]
  · rw [Pi.single_eq_same]
  · intro l' _ hne
    rw [Pi.single_eq_of_ne hne, map_zero]
  · simp

theorem profile_le (hκ : 0 < κ) (h : IsProfile n κ α β γ) (Y : L → Matrix n n ℂ) :
    profile α β γ Y ≤
      (α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹) * massPotential κ Y := by
  rw [profile, massPotential, Laplace.sumPotential, Laplace.sumPotential, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ linkProfile_le hκ h (Y l)

theorem exists_massPotential_le_profile (hκ : 0 < κ) (h : IsProfile n κ α β γ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ Y : L → Matrix n n ℂ, massPotential κ Y ≤ c →
      massPotential κ Y ≤ C * profile α β γ Y := by
  obtain ⟨C, c, hC, hc, hb⟩ := exists_linkPotential_le hκ h
  refine ⟨C, c, hC, hc, fun Y hY ↦ ?_⟩
  rw [profile, massPotential, Laplace.sumPotential, Laplace.sumPotential, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ hb _
    ((Laplace.le_sumPotential (linkPotential_nonneg hκ.le) Y l).trans hY)

/-- The eikonal equation for all links. -/
theorem exists_eikonal_profile [Nonempty n] (hκ : 0 < κ) (h : IsProfile n κ α β γ) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 < c ∧ ∀ Y : L → Matrix n n ℂ, massPotential κ Y ≤ c →
      |1 / 2 * sqF (grad (profile α β γ) Y) - massPotential κ Y| ≤
        C * √(massPotential κ Y) * massPotential κ Y := by
  obtain ⟨C, c, hC, hc, hb⟩ := exists_eikonal hκ h
  refine ⟨C, c, hC, hc, fun Y hY ↦ ?_⟩
  have hle := Laplace.le_sumPotential (linkPotential_nonneg (n := n) hκ.le) Y
  have e1 : 1 / 2 * sqF (grad (profile α β γ) Y) - massPotential κ Y =
      ∑ l, (1 / 2 * ‖sharp (fderiv ℝ (linkProfile α β γ) (Y l))‖ ^ 2 - linkPotential κ (Y l)) := by
    rw [sqF, massPotential, Laplace.sumPotential, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [grad_profile]
  have e2 : C * √(massPotential κ Y) * massPotential κ Y =
      ∑ l, C * √(massPotential κ Y) * linkPotential κ (Y l) := by
    rw [← Finset.mul_sum]; rfl
  rw [e1, e2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have h0 := linkPotential_nonneg hκ.le (Y l)
  refine (hb (Y l) ((hle l).trans hY)).trans ?_
  have h1 : √(linkPotential κ (Y l)) ^ 3 = √(linkPotential κ (Y l)) * linkPotential κ (Y l) := by
    rw [pow_succ, Real.sq_sqrt h0]; ring
  rw [h1, ← mul_assoc]
  gcongr
  exact hle l

theorem exists_sqF_grad_profile_le (h : IsProfile n κ α β γ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ Y : L → Matrix n n ℂ, profile α β γ Y ≤ 1 → ‖Y‖ ≤ C ∧
      sqF (grad (profile α β γ) Y) ≤ C * profile α β γ Y := by
  obtain ⟨C, hC, hb⟩ := exists_norm_grad_sq_le h
  refine ⟨C, hC, fun Y hY ↦ ?_⟩
  have hl : ∀ l, linkProfile α β γ (Y l) ≤ 1 := fun l ↦
    (Laplace.le_sumPotential (linkProfile_nonneg h) Y l).trans hY
  refine ⟨(pi_norm_le_iff_of_nonneg hC).2 fun l ↦ (hb _ (hl l)).1, ?_⟩
  rw [sqF, profile, Laplace.sumPotential, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ by rw [grad_profile]; exact (hb _ (hl l)).2

/-! ### The zero-point energy -/

/-- Half the Laplacian of a function: half the divergence of its gradient. -/
def halfLaplacian (ψ : (L → Matrix n n ℂ) → ℝ) (Y : L → Matrix n n ℂ) : ℝ :=
  1 / 2 * Laplace.divergence (grad ψ) Y

theorem continuous_halfLaplacian {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 2 ψ) :
    Continuous (halfLaplacian ψ) :=
  continuous_const.mul (Laplace.continuous_divergence (contDiff_grad h))

theorem halfLaplacian_act {ψ : (L → Matrix n n ℂ) → ℝ} (h : ContDiff ℝ 2 ψ)
    (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, ψ (act u Y) = ψ Y)
    (u : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    halfLaplacian ψ (act u Y) = halfLaplacian ψ Y := by
  rw [halfLaplacian, halfLaplacian]
  congr 1
  exact Laplace.divergence_apply_equiv (contDiff_grad h)
    (linkAction L (isUnitaryHom_subtype (n := n)) u).toContinuousLinearEquiv
    (fun X ↦ grad_act (h.of_le (by norm_num)) hinv u X) Y

/-- **The zero-point energy** of the scalars in units of the mass: half the Laplacian of the profile
on `SU(N)^L`. -/
def zeroPoint (n L : Type*) [Fintype n] [DecidableEq n] [Fintype L] [DecidableEq L]
    (α β γ : ℝ) : ℝ := halfLaplacian (profile (n := n) (L := L) α β γ) fun _ ↦ 1

/-- Near the group a continuous invariant function is close to its value at the identity. -/
theorem exists_near_one [Nonempty n] (hκ : 0 < κ) {S : (L → Matrix n n ℂ) → ℝ}
    (hS : Continuous S) (hinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, S (act u Y) = S Y)
    {ω : ℝ} (hω : 0 < ω) : ∃ δ : ℝ, 0 < δ ∧ ∀ Y : L → Matrix n n ℂ, massPotential κ Y ≤ δ →
      |S Y - S fun _ ↦ 1| ≤ ω := by
  obtain ⟨δ, hδ, h⟩ := exists_near_group (L := L) hκ hS hω
  refine ⟨δ, hδ, fun Y hY ↦ ?_⟩
  obtain ⟨-, k, hk⟩ := h Y hY
  have h1 := hk 1
  have h2 : coeLinks (1 : L → specialUnitaryGroup n ℂ) = fun _ ↦ 1 := rfl
  rwa [hinv, hinv, h2] at h1

/-! ### The truncated profile -/

/-- The derivative of the truncation: one up to `η`, zero from `2 η` on. -/
def truncDeriv (η x : ℝ) : ℝ := Real.smoothTransition ((2 * η - x) / η)

/-- The truncation, the identity up to `η` and constant from `2 η` on. -/
def trunc (η x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, truncDeriv η y

theorem contDiff_truncDeriv {m : ℕ∞} (η : ℝ) : ContDiff ℝ m (truncDeriv η) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const η)

theorem hasDerivAt_trunc (η x : ℝ) : HasDerivAt (trunc η) (truncDeriv η x) x :=
  (contDiff_truncDeriv (m := 0) η).continuous.integral_hasStrictDerivAt 0 x |>.hasDerivAt

theorem contDiff_trunc (η : ℝ) : ContDiff ℝ 2 (trunc η) := by
  have h : deriv (trunc η) = truncDeriv η := funext fun x ↦ (hasDerivAt_trunc η x).deriv
  have : ContDiff ℝ (1 + 1) (trunc η) := contDiff_succ_iff_deriv.2
    ⟨fun x ↦ (hasDerivAt_trunc η x).differentiableAt, by simp, by
      rw [h]; exact contDiff_truncDeriv (m := 1) η⟩
  exact this.of_le (by norm_num)

theorem truncDeriv_eq_one {η x : ℝ} (hη : 0 < η) (hx : x ≤ η) : truncDeriv η x = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hη).2 (by linarith))

theorem truncDeriv_eq_zero {η x : ℝ} (hη : 0 < η) (hx : 2 * η ≤ x) : truncDeriv η x = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le)

theorem truncDeriv_nonneg (η x : ℝ) : 0 ≤ truncDeriv η x := Real.smoothTransition.nonneg _

theorem truncDeriv_le_one (η x : ℝ) : truncDeriv η x ≤ 1 := Real.smoothTransition.le_one _

theorem trunc_nonneg {η x : ℝ} (hx : 0 ≤ x) : 0 ≤ trunc η x :=
  intervalIntegral.integral_nonneg hx fun y _ ↦ truncDeriv_nonneg η y

theorem trunc_le {η x : ℝ} (hx : 0 ≤ x) : trunc η x ≤ x := by
  have h := intervalIntegral.integral_mono_on (a := 0) (b := x) (μ := volume) hx
    ((contDiff_truncDeriv (m := 0) η).continuous.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable (μ := volume) _ _ :
      IntervalIntegrable (fun _ ↦ (1 : ℝ)) _ _ _)
    fun y _ ↦ truncDeriv_le_one η y
  simpa [trunc] using h

/-- **The truncated profile**: a supersolution of the eikonal equation everywhere, whose half
Laplacian is close to the zero-point energy near the group. -/
theorem exists_truncatedProfile [Nonempty n] (hκ : 0 < κ) (h : IsProfile n κ α β γ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ Φ : (L → Matrix n n ℂ) → ℝ, ContDiff ℝ 2 Φ ∧ (∀ Y, 0 ≤ Φ Y) ∧
      (∀ (u : L → specialUnitaryGroup n ℂ) Y, Φ (act u Y) = Φ Y) ∧
      (∀ (a b : L → specialUnitaryGroup n ℂ) Y, Φ (biAct a b Y) = Φ Y) ∧
      (∀ Y, Φ Y ≤ (α + β * ‖(1 : Matrix n n ℂ)‖ ^ 2 + γ * κ⁻¹) * massPotential κ Y) ∧
      ∃ t₀ : ℝ, ∀ t : ℝ, t₀ ≤ t → ∀ Y, t * (zeroPoint n L α β γ - δ) ≤
        t ^ 2 * massPotential κ Y - 1 / 2 * t ^ 2 * sqF (grad Φ Y) + t * halfLaplacian Φ Y := by
  set Φ₀ : (L → Matrix n n ℂ) → ℝ := profile α β γ with hΦ₀
  set e₀ := zeroPoint n L α β γ with he₀
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  have hΦ0 : ∀ Y, 0 ≤ Φ₀ Y := profile_nonneg h
  have hc2 : ContDiff ℝ 2 Φ₀ := contDiff_profile
  -- the small parameter
  set ρ := min (1 / 2) (δ / (|e₀| + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ2 : ρ * (|e₀| + 1) ≤ δ := by
    rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  have hρe : e₀ - δ ≤ (1 - ρ) * e₀ - ρ := by
    nlinarith [le_abs_self e₀, mul_le_mul_of_nonneg_left (le_abs_self e₀) hρ0.le]
  -- near the group
  obtain ⟨C₁, c₁, hC₁, hc₁, heik⟩ := exists_eikonal_profile (L := L) hκ h
  set c₂ := min c₁ ((ρ / (C₁ + 1)) ^ 2) with hc₂
  have hc₂0 : 0 < c₂ := lt_min hc₁ (by positivity)
  have hnear : ∀ Y, massPotential κ Y ≤ c₂ →
      1 / 2 * sqF (grad Φ₀ Y) ≤ (1 + ρ) * massPotential κ Y := by
    intro Y hY
    have h1 := (abs_le.1 (heik Y (hY.trans (min_le_left _ _)))).2
    have h2 : √(massPotential κ Y) ≤ ρ / (C₁ + 1) :=
      (Real.sqrt_le_sqrt (hY.trans (min_le_right _ _))).trans_eq (Real.sqrt_sq (by positivity))
    have h3 : C₁ * √(massPotential κ Y) ≤ ρ := by
      calc _ ≤ (C₁ + 1) * (ρ / (C₁ + 1)) := by gcongr; linarith
        _ = ρ := by field_simp
    have := mul_le_mul_of_nonneg_right h3 (hV0 Y)
    linarith
  -- away from the group
  obtain ⟨C₂, hC₂, hgrad⟩ := exists_sqF_grad_profile_le (L := L) h
  set η := min (1 / 2) (c₂ / (C₂ + 1)) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : 2 * η ≤ 1 := by linarith [min_le_left (1 / 2) (c₂ / (C₂ + 1))]
  have hη2 : (C₂ + 1) * η ≤ c₂ := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact min_le_right _ _
  let Φ : (L → Matrix n n ℂ) → ℝ := fun Y ↦ (1 - ρ) * trunc η (Φ₀ Y)
  have hΦc : ContDiff ℝ 2 Φ := contDiff_const.mul ((contDiff_trunc η).comp hc2)
  have hgΦ : ∀ Y, grad Φ Y = ((1 - ρ) * truncDeriv η (Φ₀ Y)) • grad Φ₀ Y := fun Y ↦
    grad_comp (T := fun x ↦ (1 - ρ) * trunc η x) (T' := fun x ↦ (1 - ρ) * truncDeriv η x)
      (fun x ↦ (hasDerivAt_trunc η x).const_mul _) (hc2.of_le (by norm_num)) Y
  have hΦinv : ∀ (u : L → specialUnitaryGroup n ℂ) Y, Φ (act u Y) = Φ Y := fun u Y ↦ by
    simp only [Φ, hΦ₀, profile_act]
  -- the eikonal inequality
  have heik' : ∀ Y, 1 / 2 * sqF (grad Φ Y) ≤ (1 - ρ) * massPotential κ Y := by
    intro Y
    rw [hgΦ, sqF_smul]
    have hs0 := sqF_nonneg (grad Φ₀ Y)
    have ht0 := truncDeriv_nonneg η (Φ₀ Y)
    have ht1 := truncDeriv_le_one η (Φ₀ Y)
    have hc : ((1 - ρ) * truncDeriv η (Φ₀ Y)) ^ 2 ≤ (1 - ρ) ^ 2 := by
      have : (1 - ρ) * truncDeriv η (Φ₀ Y) ≤ 1 - ρ := mul_le_of_le_one_right (by linarith) ht1
      have h0 : 0 ≤ (1 - ρ) * truncDeriv η (Φ₀ Y) := mul_nonneg (by linarith) ht0
      gcongr
    rcases le_or_gt (massPotential κ Y) c₂ with hY | hY
    · have h1 := hnear Y hY
      have h2 : ((1 - ρ) * truncDeriv η (Φ₀ Y)) ^ 2 * sqF (grad Φ₀ Y) ≤
          (1 - ρ) ^ 2 * sqF (grad Φ₀ Y) := mul_le_mul_of_nonneg_right hc hs0
      have h3 : (1 - ρ) ^ 2 * (1 / 2 * sqF (grad Φ₀ Y)) ≤
          (1 - ρ) ^ 2 * ((1 + ρ) * massPotential κ Y) := by gcongr
      have h4 : (1 - ρ) ^ 2 * ((1 + ρ) * massPotential κ Y) ≤ (1 - ρ) * massPotential κ Y := by
        have : (1 - ρ) ^ 2 * (1 + ρ) ≤ 1 - ρ := by nlinarith [mul_pos hρ0 hρ0]
        calc _ = (1 - ρ) ^ 2 * (1 + ρ) * massPotential κ Y := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (hV0 Y)
      linarith
    · rcases le_or_gt (2 * η) (Φ₀ Y) with h1 | h1
      · rw [truncDeriv_eq_zero hη0 h1]
        have := hV0 Y
        have : 0 ≤ (1 - ρ) * massPotential κ Y := mul_nonneg (by linarith) (hV0 Y)
        simpa using this
      · have h2 := (hgrad Y (h1.le.trans hη1)).2
        have h3 : sqF (grad Φ₀ Y) ≤ 2 * c₂ := by
          have : C₂ * Φ₀ Y ≤ (C₂ + 1) * (2 * η) := by
            have := hΦ0 Y
            gcongr; linarith
          linarith
        have h4 : (1 - ρ) ^ 2 ≤ 1 - ρ := by nlinarith
        calc _ ≤ 1 / 2 * ((1 - ρ) ^ 2 * (2 * c₂)) := by gcongr
          _ = (1 - ρ) ^ 2 * c₂ := by ring
          _ ≤ (1 - ρ) * massPotential κ Y := by gcongr; linarith
  -- the half Laplacian near the group and its bound
  have hlc := continuous_halfLaplacian hΦc
  obtain ⟨c₃, hc₃, hlap⟩ := exists_near_one hκ hlc (halfLaplacian_act hΦc hΦinv) hρ0
  have hone : halfLaplacian Φ (fun _ ↦ 1) = (1 - ρ) * e₀ := by
    have h1 : Φ₀ (fun _ ↦ 1) < η := by
      have : Φ₀ (fun _ ↦ 1) ≤ _ := profile_le hκ h _
      have hz : massPotential κ (fun _ : L ↦ (1 : Matrix n n ℂ)) = 0 :=
        Finset.sum_eq_zero fun l _ ↦ linkPotential_eq_zero (one_mem _)
      rw [hz, mul_zero] at this
      linarith
    have h2 : grad Φ =ᶠ[𝓝 fun _ ↦ 1] fun Y ↦ (1 - ρ) • grad Φ₀ Y := by
      filter_upwards [(isOpen_lt hc2.continuous continuous_const).mem_nhds h1] with Y hY
      rw [hgΦ, truncDeriv_eq_one hη0 (le_of_lt hY), mul_one]
    rw [halfLaplacian, Laplace.divergence, h2.fderiv_eq]
    have h3 := Laplace.divergence_const_smul (contDiff_grad hc2) (1 - ρ) (fun _ ↦ 1)
    rw [Laplace.divergence] at h3
    rw [h3, he₀, zeroPoint, halfLaplacian]
    ring
  have hsupp : HasCompactSupport (grad Φ) := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : L → Matrix n n ℂ) C₂) fun Y hY ↦ ?_
    have h1 : 2 * η ≤ Φ₀ Y := by
      by_contra hlt
      exact hY (mem_closedBall_zero_iff.2 (hgrad Y ((not_le.1 hlt).le.trans hη1)).1)
    rw [hgΦ, truncDeriv_eq_zero hη0 h1, mul_zero, zero_smul]
  have hls : HasCompactSupport (halfLaplacian Φ) :=
    (hsupp.fderiv ℝ).mono fun Y hY h' ↦ hY (by
      change 1 / 2 * LinearMap.trace ℝ _ _ = 0
      rw [h']; simp)
  obtain ⟨B, hB⟩ := hls.exists_bound_of_continuous hlc
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨Φ, hΦc, fun Y ↦ mul_nonneg (by linarith) (trunc_nonneg (hΦ0 Y)), hΦinv,
    fun a b Y ↦ by simp only [Φ, hΦ₀, profile_biAct],
    fun Y ↦ ?_,
    max 1 ((B + |e₀ - δ|) / (ρ * c₃)), fun t ht Y ↦ ?_⟩
  · refine le_trans ?_ (profile_le hκ h Y)
    have h1 := trunc_le (η := η) (hΦ0 Y)
    have h2 := trunc_nonneg (η := η) (hΦ0 Y)
    change (1 - ρ) * trunc η (Φ₀ Y) ≤ Φ₀ Y
    nlinarith
  · have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht2 : (B + |e₀ - δ|) / (ρ * c₃) ≤ t := (le_max_right _ _).trans ht
    have h1 := heik' Y
    have h2 : t ^ 2 * (ρ * massPotential κ Y) ≤
        t ^ 2 * massPotential κ Y - 1 / 2 * t ^ 2 * sqF (grad Φ Y) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg t)]
    rcases le_or_gt (massPotential κ Y) c₃ with hY | hY
    · have h3 := (abs_le.1 (hlap Y hY)).1
      rw [hone] at h3
      have h4 : t * (e₀ - δ) ≤ t * halfLaplacian Φ Y := by
        gcongr; linarith
      have h5 : 0 ≤ t ^ 2 * (ρ * massPotential κ Y) := by
        have := hV0 Y; positivity
      linarith
    · have h3 : -B ≤ halfLaplacian Φ Y := (abs_le.1 (hB Y)).1
      rw [div_le_iff₀ (by positivity)] at ht2
      have h4 : B + |e₀ - δ| ≤ t * (ρ * massPotential κ Y) := ht2.trans (by gcongr)
      have h5 : t * (B + |e₀ - δ|) ≤ t ^ 2 * (ρ * massPotential κ Y) := by
        calc _ ≤ t * (t * (ρ * massPotential κ Y)) := by gcongr
          _ = _ := by ring
      have h6 : t * (e₀ - δ) ≤ t * |e₀ - δ| := by gcongr; exact le_abs_self _
      have h7 : t * -B ≤ t * halfLaplacian Φ Y := by gcongr
      linarith

end LGT.Orbifold
