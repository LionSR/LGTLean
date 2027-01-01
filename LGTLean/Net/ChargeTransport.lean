/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.RelativeFlow

/-!
# The transport of a charge

Let `V t = e^{-itH₀}` be a strongly continuous unitary group with a self-adjoint `H₀` that may be
unbounded, `W` a bounded self-adjoint operator, `U t = e^{-it(H₀ + W)}`, and let `C` be a bounded
operator that commutes with all `V t`: a charge that the unbounded part of the Hamiltonian
conserves. Its change under the evolution is the time integral of the current `J = i (W C - C W)`.

* `ManyBody.UnitaryFlow.hasDerivAt_inner_conj`: the derivative of `U(-t) C U(t)` is `U(-t) J U(t)`,
  in the weak sense.
* `ManyBody.UnitaryFlow.commute_conj_sub`: an operator that commutes with the evolved currents
  commutes with the change of the charge. So this change is local if the current is.
* `ManyBody.UnitaryFlow.norm_conj_sub_add_le`: if the current consists of two parts and each is
  evolved with a Hamiltonian of its own, the change of the charge is nearly the sum of the
  changes for these two Hamiltonians.
* `ManyBody.UnitaryFlow.relative_perturb_add`: `e^{itC} e^{-it(C + K₁ + K₂)}` **is the product of
  the operators for `K₁` and for `K₂`**, if the evolved operators commute.
* `ManyBody.UnitaryFlow.intertwine_perturb`: an operator that intertwines two Hamiltonians
  intertwines their evolutions.

They are used for a theorem of Lieb–Schultz–Mattis type.

The file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (V V' : UnitaryFlow E) {W W' : E →L[ℂ] E} (hW : (W : E →ₗ[ℂ] E).IsSymmetric)
  (hW' : (W' : E →ₗ[ℂ] E).IsSymmetric)

/-! ### Operators that intertwine two Hamiltonians -/

/-- An operator that intertwines the evolved perturbations intertwines the relative evolutions. -/
theorem intertwine_relative {A : E →L[ℂ] E} (hA : ∀ t x, A (V.conj t W x) = V'.conj t W' (A x))
    (t : ℝ) (x : E) :
    A (V.relative (V.perturb W hW) t x) = V'.relative (V'.perturb W' hW') t (A x) := by
  have h1 := norm_le_mul_exp_of_hasDerivAt (T := |t|) (norm_nonneg W') le_rfl
    (y := fun s ↦ A (V.relative (V.perturb W hW) s x) - V'.relative (V'.perturb W' hW') s (A x))
    (by rw [relative_zero, relative_zero, sub_self])
    (fun s ↦ ((A.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (V.hasDerivAt_relative hW x s)).fun_sub (V'.hasDerivAt_relative hW' (A x) s))
    (fun s _ ↦ ?_) (le_refl |t|)
  · rw [zero_mul, zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  · change ‖A (-Complex.I • _) - -Complex.I • _‖ ≤ _
    rw [map_smul, hA, ← smul_sub, ← map_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, add_zero]
    exact V'.norm_conj_apply_le _ _

/-- **An operator that intertwines two Hamiltonians intertwines their evolutions.** -/
theorem intertwine_perturb {A : E →L[ℂ] E} (hV : ∀ t x, A (V t x) = V' t (A x))
    (hAW : ∀ x, A (W x) = W' (A x)) (t : ℝ) (x : E) :
    A (V.perturb W hW t x) = V'.perturb W' hW' t (A x) := by
  have h1 := V.intertwine_relative V' hW hW' (A := A) (fun t x ↦ by
    rw [conj_apply, conj_apply, hV, hAW, hV]) t x
  rw [relative_apply, relative_apply, hV] at h1
  exact (V' (-t)).injective h1

/-! ### The change of a charge -/

/-- The current of the charge `C` for the perturbation `W`. -/
def current (W C : E →L[ℂ] E) : E →L[ℂ] E := Complex.I • (W * C - C * W)

theorem current_add_left (W₁ W₂ C : E →L[ℂ] E) :
    current (W₁ + W₂) C = current W₁ C + current W₂ C := by
  rw [current, current, current, ← smul_add]
  congr 1
  noncomm_ring

theorem current_eq_zero {C : E →L[ℂ] E} (h : Commute W C) : current W C = 0 := by
  rw [current, h.eq, sub_self, smul_zero]

theorem conj_smul_sub (t : ℝ) (z : ℂ) (A B : E →L[ℂ] E) :
    V.conj t (z • (A - B)) = z • (V.conj t A - V.conj t B) := by
  simp only [conj, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul]

/-- **The change of the charge is the integral of the current.** -/
theorem hasDerivAt_inner_conj {C : E →L[ℂ] E} (hC : ∀ t x, C (V t x) = V t (C x)) (x y : E)
    (t : ℝ) : HasDerivAt (fun t ↦ ⟪y, (V.perturb W hW).conj t C x⟫_ℂ)
      ⟪y, (V.perturb W hW).conj t (current W C) x⟫_ℂ t := by
  set U := V.perturb W hW with hU
  have h1 : ∀ s, ⟪y, U.conj s C x⟫_ℂ = ⟪V.relative U s y, C (V.relative U s x)⟫_ℂ := fun s ↦ by
    rw [conj_apply, ← U.inner_apply_left, relative_apply, relative_apply, hC,
      (V (-s)).inner_map_map]
  rw [funext h1]
  have h2 := (V.hasDerivAt_relative hW y t).inner ℂ
    ((C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (V.hasDerivAt_relative hW x t))
  refine h2.congr_deriv ?_
  rw [← hU]
  change ⟪V.relative U t y, C (-Complex.I • V.conj t W (V.relative U t x))⟫_ℂ +
    ⟪-Complex.I • V.conj t W (V.relative U t y), C (V.relative U t x)⟫_ℂ = _
  have h3 : ∀ z, V.conj t W (V.relative U t z) = V (-t) (W (U t z)) := fun z ↦ by
    rw [conj_apply, relative_apply, V.apply_neg_apply]
  have h4 : ⟪W (U t y), C (U t x)⟫_ℂ = ⟪U t y, W (C (U t x))⟫_ℂ := hW _ _
  rw [h3, h3, map_smul, hC, relative_apply, relative_apply, hC, inner_smul_right,
    inner_smul_left, (V (-t)).inner_map_map, (V (-t)).inner_map_map, h4, conj_apply,
    ← U.inner_apply_left, current, smul_apply, sub_apply, inner_smul_right, inner_sub_right]
  simp only [map_neg, Complex.conj_I, neg_neg, mul_apply_eq_comp]
  ring

/-- An operator that commutes with the evolved currents commutes with the change of the charge. -/
theorem commute_conj_sub {C A : E →L[ℂ] E} (hC : ∀ t x, C (V t x) = V t (C x))
    (hA : ∀ t, Commute A ((V.perturb W hW).conj t (current W C))) (t : ℝ) :
    Commute A ((V.perturb W hW).conj t C - C) := by
  set U := V.perturb W hW with hU
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  have hd : ∀ s, HasDerivAt (fun s ↦ ⟪star A y, U.conj s C x⟫_ℂ - ⟪y, U.conj s C (A x)⟫_ℂ) 0 s :=
    fun s ↦ by
      refine ((V.hasDerivAt_inner_conj hW hC x (star A y) s).fun_sub
        (V.hasDerivAt_inner_conj hW hC (A x) y s)).congr_deriv ?_
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, ← hU]
      have h1 := congrArg (fun B : E →L[ℂ] E ↦ B x) (hA s).eq
      change A (U.conj s (current W C) x) = U.conj s (current W C) (A x) at h1
      rw [h1, sub_self]
  have h1 := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0
  have h2 : U.conj 0 C = C := ContinuousLinearMap.ext fun x ↦ by
    rw [conj_apply, neg_zero, U.map_zero, U.map_zero]
  simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, h2] at h1
  change ⟪y, A ((U.conj t C - C) x)⟫_ℂ = ⟪y, (U.conj t C - C) (A x)⟫_ℂ
  rw [sub_apply, sub_apply, map_sub, inner_sub_right, inner_sub_right]
  linear_combination h1

/-- **Two ends**: let the current of `W` be `J₁ + J₂`, with the currents `J_i` of `W_i`, and let the
evolutions of `J_i` with `W` and with `W_i` differ by at most `δ_i` up to the time `t`. Then the
change of the charge for `W` differs from the sum of the changes for `W₁` and `W₂` by at most
`(δ₁ + δ₂) |t|`. -/
theorem norm_conj_sub_add_le {W₁ W₂ C : E →L[ℂ] E} (h₁ : (W₁ : E →ₗ[ℂ] E).IsSymmetric)
    (h₂ : (W₂ : E →ₗ[ℂ] E).IsSymmetric) (hC : ∀ t x, C (V t x) = V t (C x))
    (hJ : current W C = current W₁ C + current W₂ C) {δ₁ δ₂ t : ℝ}
    (hδ₁ : ∀ s, |s| ≤ |t| → ‖(V.perturb W hW).conj s (current W₁ C) -
      (V.perturb W₁ h₁).conj s (current W₁ C)‖ ≤ δ₁)
    (hδ₂ : ∀ s, |s| ≤ |t| → ‖(V.perturb W hW).conj s (current W₂ C) -
      (V.perturb W₂ h₂).conj s (current W₂ C)‖ ≤ δ₂) :
    ‖(V.perturb W hW).conj t C - C - (((V.perturb W₁ h₁).conj t C - C) +
      ((V.perturb W₂ h₂).conj t C - C))‖ ≤ (δ₁ + δ₂) * |t| := by
  set U := V.perturb W hW with hU
  set U₁ := V.perturb W₁ h₁ with hU₁
  set U₂ := V.perturb W₂ h₂ with hU₂
  have h01 : 0 ≤ δ₁ := (norm_nonneg _).trans (hδ₁ 0 (by rw [abs_zero]; exact abs_nonneg t))
  have h02 : 0 ≤ δ₂ := (norm_nonneg _).trans (hδ₂ 0 (by rw [abs_zero]; exact abs_nonneg t))
  have hz : ∀ (U : UnitaryFlow E), U.conj 0 C = C := fun U ↦ ContinuousLinearMap.ext fun x ↦ by
    rw [conj_apply, neg_zero, U.map_zero, U.map_zero]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  set z := (U.conj t C - C - ((U₁.conj t C - C) + (U₂.conj t C - C))) x with hzdef
  -- the mean value theorem for the matrix elements
  have key : ∀ y : E, ‖⟪y, z⟫_ℂ‖ ≤ (δ₁ + δ₂) * ‖y‖ * ‖x‖ * |t| := fun y ↦ by
    let g : ℝ → ℂ := fun s ↦ ⟪y, U.conj s C x⟫_ℂ - (⟪y, U₁.conj s C x⟫_ℂ + ⟪y, U₂.conj s C x⟫_ℂ)
    have hd := fun s ↦ (V.hasDerivAt_inner_conj hW hC x y s).fun_sub
      ((V.hasDerivAt_inner_conj h₁ hC x y s).fun_add (V.hasDerivAt_inner_conj h₂ hC x y s))
    have h1 := (convex_Icc (-|t|) |t|).norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
      (C := (δ₁ + δ₂) * ‖y‖ * ‖x‖) (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s hs ↦ ?_)
      (x := 0) (y := t) ⟨neg_nonpos.2 (abs_nonneg t), abs_nonneg t⟩ (abs_le.1 le_rfl)
    · rw [sub_zero, Real.norm_eq_abs] at h1
      refine le_of_eq_of_le (congrArg norm ?_) h1
      simp only [g, hz, hzdef, sub_apply, add_apply, inner_sub_right, inner_add_right]
      ring
    · have hs' := abs_le.2 hs
      have h2 : ⟪y, U.conj s (current W C) x⟫_ℂ - (⟪y, U₁.conj s (current W₁ C) x⟫_ℂ +
          ⟪y, U₂.conj s (current W₂ C) x⟫_ℂ) =
          ⟪y, (U.conj s (current W₁ C) - U₁.conj s (current W₁ C)) x⟫_ℂ +
            ⟪y, (U.conj s (current W₂ C) - U₂.conj s (current W₂ C)) x⟫_ℂ := by
        have h3 : U.conj s (current W C) = U.conj s (current W₁ C) + U.conj s (current W₂ C) := by
          rw [hJ]
          simp only [conj, mul_add, add_mul]
        rw [h3]
        simp only [sub_apply, add_apply, inner_sub_right, inner_add_right]
        ring
      rw [h2]
      have h4 : ∀ {B : E →L[ℂ] E} {δ : ℝ}, ‖B‖ ≤ δ → ‖⟪y, B x⟫_ℂ‖ ≤ ‖y‖ * (δ * ‖x‖) :=
        fun {B δ} hB ↦ (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (B.le_of_opNorm_le hB x) (norm_nonneg y))
      refine (norm_add_le _ _).trans ((add_le_add (h4 (hδ₁ s hs')) (h4 (hδ₂ s hs'))).trans
        (le_of_eq (by ring)))
  have h1 := key z
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases (norm_nonneg z).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ h0
    linarith

/-! ### The product of two ends -/

/-- **The operators of two ends**: `V(-t) e^{-it(H₀ + K₁ + K₂)}` is the product of those for `K₁`
and for `K₂`, if the relative evolution for `K₁` commutes with the evolved `K₂`. -/
theorem relative_perturb_add {K₁ K₂ : E →L[ℂ] E} (h₁ : (K₁ : E →ₗ[ℂ] E).IsSymmetric)
    (h₂ : (K₂ : E →ₗ[ℂ] E).IsSymmetric) (h : ((K₁ + K₂ : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric)
    (hc : ∀ t, Commute (V.relative (V.perturb K₁ h₁) t) (V.conj t K₂)) (t : ℝ) :
    V.relative (V.perturb (K₁ + K₂) h) t =
      V.relative (V.perturb K₁ h₁) t * V.relative (V.perturb K₂ h₂) t := by
  set U₁ := V.perturb K₁ h₁ with hU₁
  have hconj : ∀ s, U₁.conj s K₂ = V.conj s K₂ := fun s ↦ ContinuousLinearMap.ext fun x ↦ by
    have h3 := congrArg (fun B : E →L[ℂ] E ↦ B x) (hc s).eq
    change V.relative U₁ s (V.conj s K₂ x) = V.conj s K₂ (V.relative U₁ s x) at h3
    have h4 : ∀ z, V s (V.relative U₁ s z) = U₁ s z := fun z ↦ by
      rw [relative_apply, V.apply_neg_apply]
    have h5 := congrArg (V s) h3
    rw [h4, conj_apply V s K₂ (V.relative U₁ s x), V.apply_neg_apply, h4] at h5
    rw [conj_apply, ← h5, U₁.neg_apply_apply]
  have h6 : U₁.relative (U₁.perturb K₂ h₂) t = V.relative (V.perturb K₂ h₂) t := by
    have h7 := U₁.norm_relative_sub_le h₂ V (δ := 0) le_rfl t fun s _ ↦ by
      rw [hconj, sub_self, norm_zero]
    rw [zero_mul, zero_mul] at h7
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h7)
  rw [← h6]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change V (-t) (V.perturb (K₁ + K₂) h t x) = V (-t) (U₁ t (U₁ (-t) (U₁.perturb K₂ h₂ t x)))
  rw [U₁.apply_neg_apply, V.perturb_add h₁ h₂ h]

/-- **A nearly invariant vector**: if `x` is in the domain of `H₀`, with `H₀ x = -i v`, and
`(H₀ + K) x` differs from `q x` by at most `ε`, the evolution of `x` differs from the phase by at
most `ε |t|`. -/
theorem norm_perturb_apply_sub_le {K : E →L[ℂ] E} (hK : (K : E →ₗ[ℂ] E).IsSymmetric) {x v : E}
    (hv : HasDerivAt (fun t ↦ V t x) v 0) {q ε : ℝ}
    (h : ‖v - Complex.I • K x + (Complex.I * q) • x‖ ≤ ε) (t : ℝ) :
    ‖V.perturb K hK t x - Complex.exp (-(t * q) * Complex.I) • x‖ ≤ ε * |t| := by
  set U := V.perturb K hK with hU
  have hexp : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp ((t * q) * Complex.I))
      (Complex.exp ((s * q) * Complex.I) * (q * Complex.I)) s := fun s ↦ by
    have h1 := (((Complex.ofRealCLM.hasDerivAt (x := s)).mul_const (q : ℂ)).mul_const
      Complex.I).cexp
    simpa using h1
  have hd : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ Complex.exp ((t * q) * Complex.I) • U t x)
      (Complex.exp ((s * q) * Complex.I) •
        U s (v - Complex.I • K x + (Complex.I * q) • x)) s := fun s ↦ by
    refine ((hexp s).smul (V.hasDerivAt_perturb_apply hK hv s)).congr_deriv ?_
    rw [← hU]
    simp only [map_add, map_smul, map_sub]
    module
  have hph : ∀ s : ℝ, ‖Complex.exp ((s * q) * Complex.I)‖ = 1 := fun s ↦ by
    rw [← Complex.ofReal_mul]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := ε)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (fun s _ ↦ by
      rw [norm_smul, hph, one_mul, (U s).norm_map]
      exact h) convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, U.map_zero, sub_zero,
    Real.norm_eq_abs] at h1
  refine le_of_eq_of_le ?_ h1
  have h2 : Complex.exp ((t * q) * Complex.I) • U t x - x = Complex.exp ((t * q) * Complex.I) •
      (U t x - Complex.exp (-(t * q) * Complex.I) • x) := by
    rw [smul_sub, smul_smul, ← Complex.exp_add]
    simp
  rw [h2, norm_smul, hph, one_mul]

end ManyBody.UnitaryFlow

end
