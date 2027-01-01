/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The time-dependent variational principle

Let `H` be a symmetric operator with a domain on a complex inner product space
(`H.IsFormalAdjoint H`), and `u(t)` a curve
of nonzero vectors in its domain, not necessarily normalized. The variational energy is
`E(u) = ⟨u, H u⟩ / ⟨u, u⟩`, and `ℙ_u w = w - (⟨u, w⟩ / ⟨u, u⟩) u` is the projection onto the
orthogonal complement of `u`.

The curve follows the variational principle in real time for the tangent spaces `T` if `u'(t) ∈ T`
and `⟨ℙ w, u' + i H u⟩ = 0` for all `w ∈ T`, that is, if `ℙ u'` is the orthogonal projection of
`-i H u` onto `ℙ T` (`ManyBody.isRealTimeVelocity_iff`). It follows the principle in imaginary time
if `Re ⟨ℙ w, u' + H u⟩ = 0` for all `w ∈ T`, where `T` need only be a real subspace.

* In real time the energy is conserved (`ManyBody.IsRealTimeVelocity.hasDerivAt_energy`). The
  tangent spaces have to be complex subspaces.
* In imaginary time `dE/dt = -2 ‖ℙ u'‖² / ‖u‖² ≤ 0`
  (`ManyBody.IsImaginaryTimeVelocity.hasDerivAt_energy`).

Let `ψ(z)` be a family of vectors with complex parameters `z_k`, `k ∈ ι`, and `v_k = ∂ψ/∂z_k`. With
the Gram matrix `G_{kl} = ⟨ℙ v_k, ℙ v_l⟩ / ⟨ψ, ψ⟩`:

* `∂E/∂Re z_k + i ∂E/∂Im z_k = 2 ⟨ℙ v_k, H ψ⟩ / ⟨ψ, ψ⟩`
  (`ManyBody.hasDerivAt_energy_add_smul`);
* the velocity `Σ_k ċ_k v_k` satisfies the real-time principle for the span of the `v_k` if and only
  if `i G ċ = ½ (∂E/∂Re z + i ∂E/∂Im z)` (`ManyBody.isRealTimeVelocity_sum_iff`), and
  `i ċ = ½ G⁻¹ (∂E/∂Re z + i ∂E/∂Im z)` when the `ℙ v_k` are linearly independent
  (`ManyBody.isRealTimeVelocity_sum_iff_inv`).

The operator may be unbounded: the curve has to be differentiable in the norm of the space, and
`H u(t)` has to be continuous.

The file states no gauge theory and belongs in QICLean.

Source: Bender, Emonts, Zohar and Cirac, arXiv:2006.10038v2, lines 489–500, where the equations of
motion are used in this form; the general case of Kähler manifolds is cited there from Hackl,
Guaita, Shi, Haegeman, Demler and Cirac (2020).

## Main definitions

* `ManyBody.energy`, `ManyBody.orthPart`, `ManyBody.tangentGram`.
* `ManyBody.IsRealTimeVelocity`, `ManyBody.IsImaginaryTimeVelocity`.
-/

open Filter Topology Asymptotics Complex Matrix
open scoped InnerProductSpace ComplexConjugate ComplexOrder

noncomputable section

namespace ManyBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-! ### The energy along a curve -/

/-- A self-adjoint operator is symmetric. -/
theorem isFormalAdjoint_self [CompleteSpace E] {H : E →ₗ.[ℂ] E} (hH : IsSelfAdjoint H) :
    H.IsFormalAdjoint H := by
  have h := H.adjoint_isFormalAdjoint hH.dense_domain
  rw [LinearPMap.isSelfAdjoint_def.mp hH] at h
  exact h

/-- **The variational energy** `⟨x, H x⟩ / ⟨x, x⟩`. -/
def energy (H : E →ₗ.[ℂ] E) (x : H.domain) : ℝ :=
  (⟪(x : E), H x⟫_ℂ).re / ‖(x : E)‖ ^ 2

/-- The projection `ℙ_u` onto the orthogonal complement of `u`. -/
def orthPart (u : E) : E →ₗ[ℂ] E :=
  LinearMap.id - ((((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) • (innerSL ℂ u).toLinearMap).smulRight u

theorem orthPart_apply (u w : E) :
    orthPart u w = w - ((((‖u‖ ^ 2)⁻¹ : ℝ) : ℂ) * ⟪u, w⟫_ℂ) • u := by
  simp [orthPart]

variable {u : E}

theorem inner_self_orthPart (hu : u ≠ 0) (w : E) : ⟪u, orthPart u w⟫_ℂ = 0 := by
  have h : ((‖u‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  rw [orthPart_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
  simp only [coe_algebraMap]
  push_cast
  field_simp
  ring

theorem orthPart_self (hu : u ≠ 0) : orthPart u u = 0 := by
  have h : ((‖u‖ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
  rw [orthPart_apply, inner_self_eq_norm_sq_to_K]
  simp only [coe_algebraMap]
  push_cast
  rw [inv_mul_cancel₀ (pow_ne_zero 2 h), one_smul, sub_self]

/-- The component along `u` of the right factor does not contribute. -/
theorem inner_orthPart_orthPart (hu : u ≠ 0) (w x : E) :
    ⟪orthPart u w, orthPart u x⟫_ℂ = ⟪orthPart u w, x⟫_ℂ := by
  conv_lhs => rw [orthPart_apply u x, inner_sub_right, inner_smul_right]
  rw [← inner_conj_symm _ u, inner_self_orthPart hu, map_zero, mul_zero, sub_zero]

variable {H : E →ₗ.[ℂ] E}

theorem im_inner_eq_zero (hH : H.IsFormalAdjoint H) (x : H.domain) :
    (⟪(x : E), H x⟫_ℂ).im = 0 := by
  have h := congrArg im (hH x x)
  rw [← inner_conj_symm (H x), conj_im] at h
  linarith

/-- **The derivative of the expectation value** `⟨u, H u⟩`, for a curve that is differentiable in
the norm of the space and has a continuous image under `H`. -/
theorem hasDerivAt_expectation (hH : H.IsFormalAdjoint H) {u : ℝ → H.domain} {v : E} {t : ℝ}
    (hu : HasDerivAt (fun s ↦ (u s : E)) v t) (hc : ContinuousAt (fun s ↦ H (u s)) t) :
    HasDerivAt (fun s ↦ (⟪(u s : E), H (u s)⟫_ℂ).re) (2 * (⟪v, H (u t)⟫_ℂ).re) t := by
  have h1 : HasDerivAt (fun s ↦ (⟪(u s : E) - u t, H (u s) - H (u t)⟫_ℂ).re) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    simp only [sub_self, inner_zero_left, zero_re, sub_zero, smul_zero]
    have h2 : (fun s ↦ (u s : E) - u t) =O[𝓝 t] fun s ↦ s - t := hu.isBigO_sub
    have h3 : (fun s ↦ H (u s) - H (u t)) =o[𝓝 t] fun _ ↦ (1 : ℝ) := by
      rw [isLittleO_one_iff]
      simpa using hc.tendsto.sub_const (H (u t))
    refine IsBigO.trans_isLittleO (g := fun s ↦ ‖(u s : E) - u t‖ * ‖H (u s) - H (u t)‖) ?_ ?_
    · refine IsBigO.of_bound 1 (.of_forall fun s ↦ ?_)
      rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact (abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    · simpa using h2.norm_left.mul_isLittleO h3.norm_left
  have h2 : HasDerivAt (fun s ↦ (⟪H (u t), (u s : E)⟫_ℂ).re) (⟪v, H (u t)⟫_ℂ).re t := by
    have h3 := reCLM.hasFDerivAt.comp_hasDerivAt t
      (((innerSL ℂ (H (u t))).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hu)
    refine h3.congr_deriv ?_
    simp only [reCLM_apply, ContinuousLinearMap.coe_restrictScalars', innerSL_apply_apply]
    rw [← inner_conj_symm, conj_re]
  have h3 := ((h2.const_mul 2).sub_const (⟪(u t : E), H (u t)⟫_ℂ).re).add h1
  rw [add_zero] at h3
  refine h3.congr_of_eventuallyEq (.of_forall fun s ↦ ?_)
  simp only [Pi.add_apply, inner_sub_left, inner_sub_right, sub_re, hH (u t) (u s)]
  have h4 : (⟪(u s : E), H (u t)⟫_ℂ).re = (⟪(u t : E), H (u s)⟫_ℂ).re := by
    rw [← hH, ← inner_conj_symm, conj_re]
  rw [h4]
  ring

/-- **The derivative of the energy**: `dE/dt = 2 Re ⟨ℙ u', H u⟩ / ‖u‖²`. -/
theorem hasDerivAt_energy (hH : H.IsFormalAdjoint H) {u : ℝ → H.domain} {v : E} {t : ℝ}
    (hu : HasDerivAt (fun s ↦ (u s : E)) v t) (hc : ContinuousAt (fun s ↦ H (u s)) t)
    (h0 : (u t : E) ≠ 0) :
    HasDerivAt (fun s ↦ energy H (u s))
      (2 * (⟪orthPart (u t : E) v, H (u t)⟫_ℂ).re / ‖(u t : E)‖ ^ 2) t := by
  have hn : ‖(u t : E)‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h1 : HasDerivAt (fun s ↦ ‖(u s : E)‖ ^ 2) (2 * (⟪(u t : E), v⟫_ℂ).re) t := by
    let _ : InnerProductSpace ℝ E := InnerProductSpace.rclikeToReal ℂ E
    simpa [real_inner_eq_re_inner ℂ] using hu.norm_sq
  refine ((hasDerivAt_expectation hH hu hc).div h1 (pow_ne_zero 2 hn)).congr_deriv ?_
  have h2 := im_inner_eq_zero hH (u t)
  rw [orthPart_apply, inner_sub_left, inner_smul_left, sub_re, map_mul, conj_ofReal,
    mul_assoc (ofReal _), re_ofReal_mul, mul_re, conj_re, h2, mul_zero, sub_zero]
  field_simp

/-! ### The variational principle -/

/-- **The real-time variational principle**: the velocity `v` lies in the tangent space `T`, and
`⟨ℙ w, v + i H x⟩ = 0` for all `w ∈ T`. -/
def IsRealTimeVelocity (H : E →ₗ.[ℂ] E) (T : Submodule ℂ E) (x : H.domain) (v : E) : Prop :=
  v ∈ T ∧ ∀ w ∈ T, ⟪orthPart (x : E) w, v + I • H x⟫_ℂ = 0

/-- **The imaginary-time variational principle**: the velocity `v` lies in the tangent space `T`,
a real subspace, and `Re ⟨ℙ w, v + H x⟩ = 0` for all `w ∈ T`. -/
def IsImaginaryTimeVelocity (H : E →ₗ.[ℂ] E) (T : Submodule ℝ E) (x : H.domain) (v : E) : Prop :=
  v ∈ T ∧ ∀ w ∈ T, (⟪orthPart (x : E) w, v + H x⟫_ℂ).re = 0

/-- The principle says that `ℙ v` is the orthogonal projection of `-i H x` onto `ℙ T`. -/
theorem isRealTimeVelocity_iff {T : Submodule ℂ E} {x : H.domain} (hx : (x : E) ≠ 0) {v : E}
    [(T.map (orthPart (x : E))).HasOrthogonalProjection] (hv : v ∈ T) :
    IsRealTimeVelocity H T x v ↔
      (T.map (orthPart (x : E))).starProjection (-(I • H x)) = orthPart (x : E) v := by
  have key : ∀ w, ⟪orthPart (x : E) w, v + I • H x⟫_ℂ = 0 ↔
      ⟪-(I • H x) - orthPart (x : E) v, orthPart (x : E) w⟫_ℂ = 0 := fun w ↦ by
    rw [← inner_conj_symm, map_eq_zero, inner_sub_left, inner_neg_left, inner_add_left,
      ← inner_conj_symm (orthPart (x : E) v), inner_orthPart_orthPart hx, inner_conj_symm]
    constructor <;> intro h <;> linear_combination -h
  constructor
  · rintro ⟨-, h⟩
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.mem_map_of_mem hv) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (key w).mp (h w hw)
  · refine fun h ↦ ⟨hv, fun w hw ↦ (key w).mpr ?_⟩
    rw [← h]
    exact Submodule.starProjection_inner_eq_zero _ _ (Submodule.mem_map_of_mem hw)

/-- A velocity in the tangent space that differs from `-i H x` by a multiple of `x` satisfies the
principle: a manifold that contains the exact evolution up to normalization and phase reproduces
it. -/
theorem isRealTimeVelocity_of_eq {T : Submodule ℂ E} {x : H.domain} (hx : (x : E) ≠ 0) {c : ℂ}
    (h : -(I • H x) + c • (x : E) ∈ T) : IsRealTimeVelocity H T x (-(I • H x) + c • (x : E)) := by
  refine ⟨h, fun w _ ↦ ?_⟩
  rw [show -(I • H x) + c • (x : E) + I • H x = c • (x : E) by abel, inner_smul_right,
    ← inner_conj_symm, inner_self_orthPart hx, map_zero, mul_zero]

theorem IsRealTimeVelocity.re_inner_eq_zero {T : Submodule ℂ E} {x : H.domain} (hx : (x : E) ≠ 0)
    {v : E} (h : IsRealTimeVelocity H T x v) : (⟪orthPart (x : E) v, H x⟫_ℂ).re = 0 := by
  have h1 := h.2 v h.1
  rw [inner_add_right, inner_smul_right, ← inner_orthPart_orthPart hx,
    inner_self_eq_norm_sq_to_K] at h1
  have h2 := congrArg im h1
  simpa [← ofReal_pow] using h2

/-- **Energy conservation in real time.** -/
theorem IsRealTimeVelocity.hasDerivAt_energy (hH : H.IsFormalAdjoint H) {T : Submodule ℂ E}
    {u : ℝ → H.domain} {v : E} {t : ℝ} (hu : HasDerivAt (fun s ↦ (u s : E)) v t)
    (hc : ContinuousAt (fun s ↦ H (u s)) t) (h0 : (u t : E) ≠ 0)
    (h : IsRealTimeVelocity H T (u t) v) : HasDerivAt (fun s ↦ energy H (u s)) 0 t :=
  (ManyBody.hasDerivAt_energy hH hu hc h0).congr_deriv (by
    rw [h.re_inner_eq_zero h0, mul_zero, zero_div])

/-- **The energy is constant along a solution of the real-time variational principle.** -/
theorem energy_eq_of_isRealTimeVelocity (hH : H.IsFormalAdjoint H) {T : ℝ → Submodule ℂ E}
    {u : ℝ → H.domain} {v : ℝ → E} (hu : ∀ t, HasDerivAt (fun s ↦ (u s : E)) (v t) t)
    (hc : Continuous fun s ↦ H (u s)) (h0 : ∀ t, (u t : E) ≠ 0)
    (h : ∀ t, IsRealTimeVelocity H (T t) (u t) (v t)) (s t : ℝ) :
    energy H (u s) = energy H (u t) :=
  is_const_of_deriv_eq_zero
    (fun t ↦ ((h t).hasDerivAt_energy hH (hu t) hc.continuousAt (h0 t)).differentiableAt)
    (fun t ↦ ((h t).hasDerivAt_energy hH (hu t) hc.continuousAt (h0 t)).deriv) s t

/-- **The decrease of the energy in imaginary time**: `dE/dt = -2 ‖ℙ u'‖² / ‖u‖²`. -/
theorem IsImaginaryTimeVelocity.hasDerivAt_energy (hH : H.IsFormalAdjoint H) {T : Submodule ℝ E}
    {u : ℝ → H.domain} {v : E} {t : ℝ} (hu : HasDerivAt (fun s ↦ (u s : E)) v t)
    (hc : ContinuousAt (fun s ↦ H (u s)) t) (h0 : (u t : E) ≠ 0)
    (h : IsImaginaryTimeVelocity H T (u t) v) :
    HasDerivAt (fun s ↦ energy H (u s))
      (-(2 * ‖orthPart (u t : E) v‖ ^ 2 / ‖(u t : E)‖ ^ 2)) t := by
  refine (ManyBody.hasDerivAt_energy hH hu hc h0).congr_deriv ?_
  have h1 := h.2 v h.1
  rw [inner_add_right, ← inner_orthPart_orthPart h0, add_re] at h1
  have h2 : (⟪orthPart (u t : E) v, orthPart (u t : E) v⟫_ℂ).re = ‖orthPart (u t : E) v‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  rw [h2] at h1
  rw [← neg_div, eq_neg_of_add_eq_zero_right h1]
  ring

/-- **The energy does not increase along a solution of the imaginary-time variational
principle.** -/
theorem antitone_energy_of_isImaginaryTimeVelocity (hH : H.IsFormalAdjoint H)
    {T : ℝ → Submodule ℝ E} {u : ℝ → H.domain} {v : ℝ → E}
    (hu : ∀ t, HasDerivAt (fun s ↦ (u s : E)) (v t) t) (hc : Continuous fun s ↦ H (u s))
    (h0 : ∀ t, (u t : E) ≠ 0) (h : ∀ t, IsImaginaryTimeVelocity H (T t) (u t) (v t)) :
    Antitone fun s ↦ energy H (u s) :=
  antitone_of_deriv_nonpos
    (fun t ↦ ((h t).hasDerivAt_energy hH (hu t) hc.continuousAt (h0 t)).differentiableAt)
    fun t ↦ by
      rw [((h t).hasDerivAt_energy hH (hu t) hc.continuousAt (h0 t)).deriv]
      exact neg_nonpos.mpr (by positivity)

/-! ### Families with complex parameters -/

variable {ι : Type*}

/-- **The Gram matrix** `⟨ℙ v_k, ℙ v_l⟩ / ⟨x, x⟩` of tangent vectors `v_k` at `x`. -/
def tangentGram (x : E) (v : ι → E) : Matrix ι ι ℂ :=
  of fun k l ↦ ⟪orthPart x (v k), orthPart x (v l)⟫_ℂ / ((‖x‖ ^ 2 : ℝ) : ℂ)

/-- The complex gradient `⟨ℙ v_k, H x⟩ / ⟨x, x⟩ = ½ (∂E/∂Re z_k + i ∂E/∂Im z_k)`. -/
def energyGradient (H : E →ₗ.[ℂ] E) (x : H.domain) (v : ι → E) (k : ι) : ℂ :=
  ⟪orthPart (x : E) (v k), H x⟫_ℂ / ((‖(x : E)‖ ^ 2 : ℝ) : ℂ)

/-- **The gradient of the energy** along `ψ(z + s a)`, `s` real: it is `2 Re (conj a · g_k)` with
`g_k` the complex gradient. For `a = 1` this is `∂E/∂Re z_k = 2 Re g_k`, and for `a = i` it is
`∂E/∂Im z_k = 2 Im g_k`. -/
theorem hasDerivAt_energy_add_smul (hH : H.IsFormalAdjoint H) {ψ : ℝ → H.domain} {v : ι → E} {k : ι}
    {a : ℂ} (hψ : HasDerivAt (fun s ↦ (ψ s : E)) (a • v k) 0)
    (hc : ContinuousAt (fun s ↦ H (ψ s)) 0) (h0 : (ψ 0 : E) ≠ 0) :
    HasDerivAt (fun s ↦ energy H (ψ s)) (2 * (conj a * energyGradient H (ψ 0) v k).re) 0 := by
  refine (hasDerivAt_energy hH hψ hc h0).congr_deriv ?_
  rw [energyGradient, map_smul, inner_smul_left, mul_div_assoc', div_ofReal_re, mul_div_assoc]

/-- The Gram matrix is positive definite if the projected tangent vectors are linearly
independent. -/
theorem posDef_tangentGram {x : E} (hx : x ≠ 0) {v : ι → E}
    (hv : LinearIndependent ℂ fun k ↦ orthPart x (v k)) : (tangentGram x v).PosDef := by
  have h : tangentGram x v = ((‖x‖ ^ 2)⁻¹ : ℝ) • gram ℂ fun k ↦ orthPart x (v k) := by
    ext k l
    rw [tangentGram, of_apply, Matrix.smul_apply, gram_apply, real_smul, div_eq_inv_mul, ofReal_inv]
  rw [h]
  exact (posDef_gram_of_linearIndependent hv).smul
    (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hx) 2))

variable [Fintype ι]

/-- **The equations of motion** `i G ċ = ½ (∂E/∂Re z + i ∂E/∂Im z)` are the variational principle
for the velocity `Σ_k ċ_k v_k` and the span of the tangent vectors. -/
theorem isRealTimeVelocity_sum_iff {x : H.domain} (hx : (x : E) ≠ 0) (v : ι → E) (c : ι → ℂ) :
    IsRealTimeVelocity H (Submodule.span ℂ (Set.range v)) x (∑ k, c k • v k) ↔
      I • tangentGram (x : E) v *ᵥ c = energyGradient H x v := by
  have hn : ((‖(x : E)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  have h1 : IsRealTimeVelocity H (Submodule.span ℂ (Set.range v)) x (∑ k, c k • v k) ↔
      ∀ k, ⟪orthPart (x : E) (v k), ∑ l, c l • v l + I • H x⟫_ℂ = 0 := by
    refine ⟨fun h k ↦ h.2 _ (Submodule.subset_span ⟨k, rfl⟩), fun h ↦
      ⟨sum_mem fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩), fun w hw ↦ ?_⟩⟩
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨k, rfl⟩ := hw; exact h k
    | zero => rw [map_zero, inner_zero_left]
    | add w w' _ _ h1 h2 => rw [map_add, inner_add_left, h1, h2, add_zero]
    | smul a w _ h1 => rw [map_smul, inner_smul_left, h1, mul_zero]
  rw [h1, funext_iff]
  refine forall_congr' fun k ↦ ?_
  have h2 : (tangentGram (x : E) v *ᵥ c) k =
      ⟪orthPart (x : E) (v k), ∑ l, c l • v l⟫_ℂ / ((‖(x : E)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mulVec, dotProduct, tangentGram, of_apply, inner_orthPart_orthPart hx, inner_sum,
      inner_smul_right, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [Pi.smul_apply, h2, energyGradient, smul_eq_mul, mul_div_assoc', div_left_inj₀ hn,
    inner_add_right, inner_smul_right]
  constructor <;> intro h
  · linear_combination I * h - ⟪orthPart (x : E) (v k), H x⟫_ℂ * I_mul_I
  · linear_combination -I * h + ⟪orthPart (x : E) (v k), ∑ l, c l • v l⟫_ℂ * I_mul_I

/-- **The equations of motion solved for the velocity**,
`i ċ = ½ G⁻¹ (∂E/∂Re z + i ∂E/∂Im z)`. -/
theorem isRealTimeVelocity_sum_iff_inv [DecidableEq ι] {x : H.domain} (hx : (x : E) ≠ 0)
    {v : ι → E} (hv : LinearIndependent ℂ fun k ↦ orthPart (x : E) (v k)) (c : ι → ℂ) :
    IsRealTimeVelocity H (Submodule.span ℂ (Set.range v)) x (∑ k, c k • v k) ↔
      I • c = (tangentGram (x : E) v)⁻¹ *ᵥ energyGradient H x v := by
  have hG : IsUnit (tangentGram (x : E) v).det :=
    (isUnit_iff_isUnit_det _).mp (posDef_tangentGram hx hv).isUnit
  rw [isRealTimeVelocity_sum_iff hx]
  constructor <;> intro h
  · rw [← h, ← mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ hG, one_mulVec]
  · rw [← mulVec_smul, h, mulVec_mulVec, mul_nonsing_inv _ hG, one_mulVec]

end ManyBody

end
