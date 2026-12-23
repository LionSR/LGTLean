/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OperatorFlow
import LGTLean.Realization.RepresentativeFunctionsLie
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The electric field generates the translations

Let `T` be a matrix such that `exp(itT)` is a value of the representation `D` of the group for every
real `t`, say `D(γ(t)) = exp(itT)` (`LGT.RepFunctions.IsOneParameter D T γ`). Then on the
representative functions of `D`

* `T` belongs to the Lie algebra `LGT.RepFunctions.lieAlgebra D`
  (`LGT.RepFunctions.IsOneParameter.mem_lieAlgebra`): the derivation `E^L_T` with
  `E^L_T D = -T D` exists, because `i E^L_T` is the derivative of the translations at `t = 0`;
* `d/dt Θᴸ_{γ(t)} f = Θᴸ_{γ(t)} (i E^L_T f)` and `d/dt Θᴿ_{γ(t)} f = Θᴿ_{γ(t)} (i E^R_T f)`
  (`LGT.RepFunctions.IsOneParameter.isFlowGenerator_leftHom`,
  `LGT.RepFunctions.IsOneParameter.isFlowGenerator_rightHom`), that is `Θᴸ = e^{iα·L}` and
  `Θᴿ = e^{iα·R}` of arXiv:1409.3085v2, line 111;
* a wave function without electric field, `E^L_T f = 0`, is invariant under the translations by
  `γ(t)`; if every element of the group lies on such a curve, as for a compact connected group,
  the only wave functions without electric field are the constants
  (`LGT.RepFunctions.IsExponential.exists_eq_algebraMap`).

The derivatives are those of `LGTLean/Net/OperatorFlow.lean`: every orbit lies in a
finite-dimensional space, and no topology on the link space is used.

## Main definitions

* `LGT.RepFunctions.IsOneParameter` — `D(γ(t)) = exp(itT)`.
* `LGT.RepFunctions.IsExponential` — every group element is `γ(1)` for such a curve with `T`
  Hermitian.
-/

open Matrix ManyBody NormedSpace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

variable (D) in
/-- The curve `γ` in the group represents the one-parameter group of the generator `T`:
`D(γ(t)) = exp(itT)` for all real `t`. -/
def IsOneParameter (T : Matrix n n ℂ) (γ : ℝ → G) : Prop :=
  ∀ t : ℝ, D (γ t) = exp ((t * Complex.I : ℂ) • T)

variable (D) in
/-- Every element of the group lies on a one-parameter group with a Hermitian generator. This holds
for the compact connected groups `U(N)` and `SU(N)`
(`LGTLean/Realization/UnitaryLink.lean`). -/
def IsExponential : Prop :=
  ∀ g, ∃ T γ, T.IsHermitian ∧ IsOneParameter D T γ ∧ γ 1 = g

/-- The entries of `exp(itT)` are differentiable, with derivative those of `exp(itT) iT`. -/
theorem hasDerivAt_exp_apply (T : Matrix n n ℂ) (a b : n) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp ((t * Complex.I : ℂ) • T) a b)
      ((exp ((t * Complex.I : ℂ) • T) * (Complex.I • T)) a b) t := by
  open scoped Matrix.Norms.Operator in
  have h : HasDerivAt (fun t : ℝ ↦ exp (t • (Complex.I • T)))
      (exp (t • (Complex.I • T)) * (Complex.I • T)) t := hasDerivAt_exp_smul_const _ t
  have he : ∀ t : ℝ, t • (Complex.I • T) = (t * Complex.I : ℂ) • T := fun t ↦ by
    rw [← smul_assoc, Complex.real_smul]
  simp only [he] at h
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 h a) b

/-- `T` commutes with `exp(itT)`. -/
theorem commute_exp (T : Matrix n n ℂ) (t : ℝ) :
    Commute (Complex.I • T) (exp ((t * Complex.I : ℂ) • T)) := by
  have h : Commute (Complex.I • T) ((t * Complex.I : ℂ) • T) :=
    ((Commute.refl T).smul_right _).smul_left _
  open scoped Matrix.Norms.Operator in
  exact h.exp_right

namespace IsOneParameter

variable {T : Matrix n n ℂ} {γ : ℝ → G}

theorem apply_inv (h : IsOneParameter D T γ) (t : ℝ) :
    D (γ t)⁻¹ = exp ((t * Complex.I : ℂ) • -T) := by
  have h1 : D (γ t)⁻¹ * D (γ t) = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h2 : D (γ t) * exp ((t * Complex.I : ℂ) • -T) = 1 := by
    rw [h t, ← Matrix.exp_add_of_commute _ _ (by
      rw [smul_neg]
      exact (Commute.refl _).neg_right), smul_neg, add_neg_cancel, exp_zero]
  rw [← Matrix.one_mul (exp ((t * Complex.I : ℂ) • -T)), ← h1, Matrix.mul_assoc, h2,
    Matrix.mul_one]

theorem apply_zero (h : IsOneParameter D T γ) : D (γ 0) = 1 := by
  simp [h 0]

/-- The translation by an element of the kernel of `D` is trivial. -/
theorem leftHom_eq_one {g : G} (hg : D g = 1) : leftHom D g = 1 := by
  have hg' : D g⁻¹ = 1 := by
    have : D g⁻¹ * D g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    rwa [hg, Matrix.mul_one] at this
  have h : leftTranslate (D := D) g = AlgHom.id ℂ _ := algHom_ext
    (fun a b ↦ by simp [leftTranslate_coeff, hg', Matrix.one_apply, ite_smul])
    fun a b ↦ by simp [leftTranslate_coeffInv, hg, Matrix.one_apply, ite_smul]
  exact LinearMap.ext fun f ↦ DFunLike.congr_fun h f

theorem leftHom_zero (h : IsOneParameter D T γ) : leftHom D (γ 0) = 1 :=
  leftHom_eq_one h.apply_zero

/-- The derivative of the translates of the entries of `D(g)`: `d/dt Θᴸ D = Θᴸ (-iT D)`. -/
theorem hasCurveDeriv_coeff (h : IsOneParameter D T γ) (a b : n) :
    HasCurveDeriv (fun t ↦ leftTranslate (γ t) (coeff D a b))
      fun t ↦ leftTranslate (γ t) (-∑ c, (Complex.I • T) a c • coeff D c b) := by
  have key := HasCurveDeriv.sum Finset.univ fun c _ ↦
    HasCurveDeriv.smul_const (hasDerivAt_exp_apply (-T) a c) (coeff D c b)
  convert key using 2 with t t
  · rw [leftTranslate_coeff, h.apply_inv]
  · refine ext fun g ↦ ?_
    rw [map_neg, map_sum, sum_smul_apply, neg_apply, sum_apply]
    simp only [map_smul, smul_apply, leftTranslate_apply, coeff_apply, map_mul]
    rw [← Matrix.mul_apply, ← Matrix.mul_apply, ← Matrix.mul_assoc, h.apply_inv,
      ← (commute_exp (-T) t).eq, smul_neg Complex.I T, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.neg_apply]

/-- The derivative of the translates of the entries of `D(g⁻¹)`: `d/dt Θᴸ D⁻¹ = Θᴸ (D⁻¹ iT)`. -/
theorem hasCurveDeriv_coeffInv (h : IsOneParameter D T γ) (a b : n) :
    HasCurveDeriv (fun t ↦ leftTranslate (γ t) (coeffInv D a b))
      fun t ↦ leftTranslate (γ t) (∑ c, (Complex.I • T) c b • coeffInv D a c) := by
  have key := HasCurveDeriv.sum Finset.univ fun c _ ↦
    HasCurveDeriv.smul_const (hasDerivAt_exp_apply T c b) (coeffInv D a c)
  convert key using 2 with t t
  · rw [leftTranslate_coeffInv, h]
  · refine ext fun g ↦ ?_
    have e : (D g⁻¹ * D (γ t) * (Complex.I • T)) a b =
        (D g⁻¹ * (exp ((t * Complex.I : ℂ) • T) * (Complex.I • T))) a b := by
      rw [Matrix.mul_assoc, h]
    rw [map_sum, sum_smul_apply, sum_apply]
    simp only [map_smul, smul_apply, leftTranslate_apply, coeffInv_apply, _root_.mul_inv_rev,
      inv_inv, map_mul]
    rw [Matrix.mul_apply, Matrix.mul_apply] at e
    simpa only [mul_comm] using e

/-- Every orbit of the translations by the one-parameter group is differentiable. -/
theorem exists_hasCurveDeriv (h : IsOneParameter D T γ) (f : Space D) :
    ∃ f' : Space D, HasCurveDeriv (fun t ↦ leftTranslate (γ t) f)
      fun t ↦ leftTranslate (γ t) f' := by
  induction f using induction with
  | coeff a b => exact ⟨_, h.hasCurveDeriv_coeff a b⟩
  | coeffInv a b => exact ⟨_, h.hasCurveDeriv_coeffInv a b⟩
  | algebraMap r => exact ⟨0, by simpa using HasCurveDeriv.const (algebraMap ℂ (Space D) r)⟩
  | add f₁ f₂ h₁ h₂ =>
    obtain ⟨f₁', h₁⟩ := h₁
    obtain ⟨f₂', h₂⟩ := h₂
    exact ⟨f₁' + f₂', by simpa only [map_add] using h₁.add h₂⟩
  | mul f₁ f₂ h₁ h₂ =>
    obtain ⟨f₁', h₁⟩ := h₁
    obtain ⟨f₂', h₂⟩ := h₂
    exact ⟨f₁' * f₂ + f₁ * f₂', by
      simpa only [map_add, map_mul, LinearMap.mul_apply'] using
        h₁.map₂ h₂ (LinearMap.mul ℂ (Space D))⟩

/-- **The generator of the translations by a one-parameter group is a derivation**, and it is the
left generator of `iT`. -/
theorem exists_isLeftGen (h : IsOneParameter D T γ) :
    ∃ δ : Derivation ℂ (Space D) (Space D), IsLeftGen (Complex.I • T) δ ∧
      ∀ f, HasCurveDeriv (fun t ↦ leftTranslate (γ t) f) fun t ↦ leftTranslate (γ t) (δ f) := by
  choose F hF using h.exists_hasCurveDeriv
  have uniq : ∀ f f', HasCurveDeriv (fun t ↦ leftTranslate (γ t) f)
      (fun t ↦ leftTranslate (γ t) f') → F f = f' := fun f f' hf ↦ by
    have h0 := congrFun ((hF f).unique hf) 0
    have h1 : ∀ f, leftTranslate (γ 0) f = f := fun f ↦ LinearMap.congr_fun h.leftHom_zero f
    simpa only [h1] using h0
  let δ : Derivation ℂ (Space D) (Space D) := Derivation.mk'
    { toFun := F
      map_add' := fun f f' ↦ uniq _ _ (by simpa only [map_add] using (hF f).add (hF f'))
      map_smul' := fun r f ↦ uniq _ _ (by
        simpa only [map_smul, RingHom.id_apply, LinearMap.lsmul_apply] using
          (hF f).map (LinearMap.lsmul ℂ (Space D) r)) }
    fun f f' ↦ uniq _ _ (by
      have := (hF f).map₂ (hF f') (LinearMap.mul ℂ (Space D))
      simp only [LinearMap.mul_apply'] at this
      convert this using 2 with t t
      · exact map_mul _ _ _
      · simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, map_add, map_mul]
        ring)
  exact ⟨δ, ⟨fun a b ↦ uniq _ _ (h.hasCurveDeriv_coeff a b),
    fun a b ↦ uniq _ _ (h.hasCurveDeriv_coeffInv a b)⟩, hF⟩

/-- **The generator of a one-parameter subgroup belongs to the Lie algebra of the group.** -/
theorem mem_lieAlgebra (h : IsOneParameter D T γ) : T ∈ lieAlgebra D := by
  obtain ⟨δ, hδ, -⟩ := h.exists_isLeftGen
  have := (lieAlgebra D).smul_mem (-Complex.I) (⟨δ, hδ⟩ : Complex.I • T ∈ lieAlgebra D)
  rwa [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at this

/-- **The left electric field generates the left translations**:
`d/dt Θᴸ_{γ(t)} f = Θᴸ_{γ(t)} (i E^L_T f)`, that is `Θᴸ = e^{iα·L}`.
Source: arXiv:1409.3085v2, line 111. -/
theorem isFlowGenerator_leftHom (h : IsOneParameter D T γ) (hT : T ∈ lieAlgebra D) :
    IsFlowGenerator (fun t ↦ leftHom D (γ t)) (Complex.I • leftGen D ⟨T, hT⟩) := by
  obtain ⟨δ, hδ, hF⟩ := h.exists_isLeftGen
  have : δ = leftDer D (Complex.I • ⟨T, hT⟩) :=
    hδ.unique (isLeftGen_leftDer (Complex.I • (⟨T, hT⟩ : lieAlgebra D)))
  intro f
  rw [this] at hF
  rw [← leftGen_smul]
  exact hF f

theorem rightHom_eq (g : G) (f : Space D) :
    rightHom D g f = inversion D (leftHom D g (inversion D f)) := by
  rw [leftHom_apply, inversion_leftTranslate, inversion_inversion, rightHom_apply]

theorem rightHom_zero (h : IsOneParameter D T γ) : rightHom D (γ 0) = 1 :=
  LinearMap.ext fun f ↦ by simp [rightHom_eq, h.leftHom_zero, -leftHom_apply, -rightHom_apply]

/-- **The right electric field generates the right translations**:
`d/dt Θᴿ_{γ(t)} f = Θᴿ_{γ(t)} (i E^R_T f)`, that is `Θᴿ = e^{iα·R}`.
Source: arXiv:1409.3085v2, line 111. -/
theorem isFlowGenerator_rightHom (h : IsOneParameter D T γ) (hT : T ∈ lieAlgebra D) :
    IsFlowGenerator (fun t ↦ rightHom D (γ t)) (Complex.I • rightGen D ⟨T, hT⟩) := by
  intro f
  have := (h.isFlowGenerator_leftHom hT (inversion D f)).map (inversion D).toLinearMap
  simp only [rightHom_eq, LinearMap.smul_apply, rightGen_apply, map_smul, inversion_inversion]
  simpa only [LinearMap.smul_apply, map_smul, AlgHom.toLinearMap_apply] using this

/-- A wave function on which the left electric field `E^L_T` vanishes is invariant under the left
translations by the one-parameter group of `T`. -/
theorem leftHom_apply_eq_self (h : IsOneParameter D T γ) (hT : T ∈ lieAlgebra D) {f : Space D}
    (hf : leftGen D ⟨T, hT⟩ f = 0) (t : ℝ) : leftHom D (γ t) f = f :=
  ((h.isFlowGenerator_leftHom hT).forall_apply_eq_iff h.leftHom_zero f).2 (by simp [hf]) t

end IsOneParameter

/-- **Only the state without flux has no electric field**: if every group element lies on a
one-parameter group, a representative function annihilated by the left electric field is
constant. -/
theorem IsExponential.exists_eq_algebraMap (hD : IsExponential D) {f : Space D}
    (hf : ∀ X, leftGen D X f = 0) : ∃ c, f = algebraMap ℂ (Space D) c := by
  refine ⟨f.1 1, ext fun g ↦ ?_⟩
  obtain ⟨T, γ, -, h, hg⟩ := hD g⁻¹
  have h1 := h.leftHom_apply_eq_self h.mem_lieAlgebra (hf _) 1
  have h2 := congrArg (fun f : Space D ↦ f.1 1) h1
  rw [hg] at h2
  simpa using h2

end RepFunctions

end LGT

end
