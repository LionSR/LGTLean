/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FilteredFlow
import Mathlib.Analysis.ODE.Gronwall

/-!
# The relative evolution of two Hamiltonians

Let `V t = e^{-itH}` be a strongly continuous unitary group on a Hilbert space, with a self-adjoint
`H` that may be unbounded, let `W` be bounded and self-adjoint, and let `U t = e^{-it(H + W)}`
(`ManyBody.UnitaryFlow.perturb`). The *relative evolution* is `e^{itH} e^{-it(H + W)}`
(`ManyBody.UnitaryFlow.relative`). It solves `y' = -i W(t) y` with `W(t) = e^{itH} W e^{-itH}`.

* `ManyBody.UnitaryFlow.commute_relative`: an operator that commutes with all `W(t)` commutes with
  the relative evolution. So the relative evolution is local if the `W(t)` are.
* `ManyBody.UnitaryFlow.norm_relative_sub_le`: if the operators `W(s)`, `|s| ≤ |t|`, for two
  Hamiltonians `H₁`, `H₂` differ by at most `δ`, the relative evolutions at the time `t` differ by
  at most `δ |t| e^{‖W‖ |t|}`.
* `ManyBody.UnitaryFlow.relativeFilter`: the operator
  `K = ∫ f(t) e^{itc} e^{itH} e^{-it(H + W)} dt`.
* `ManyBody.UnitaryFlow.relativeFilter_apply_of_mem_graph`: **`K` maps an eigenvector `w` of `H + W`
  with the energy `E₁` to the filtered vector `∫ f(t) e^{it(H - E₀)} w dt`**, for `c = E₁ - E₀`. If
  `H` has a gap above a space of low states, this is a low state of `H`
  (`ManyBody.UnitaryFlow.filterVec_mem_of_gap`).

For matrices these are in `LGTLean/Net/FilteredIntertwiner.lean`. The file mentions no gauge theory
and belongs in QICLean.
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ManyBody.UnitaryFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- **Grönwall's inequality** for a curve that starts at zero, in both directions of time. -/
theorem norm_le_mul_exp_of_hasDerivAt {y y' : ℝ → E} {k ε T : ℝ} (hk : 0 ≤ k) (hε : 0 ≤ ε)
    (h0 : y 0 = 0) (hd : ∀ t, HasDerivAt y (y' t) t)
    (hb : ∀ t, |t| ≤ T → ‖y' t‖ ≤ k * ‖y t‖ + ε) {t : ℝ} (ht : |t| ≤ T) :
    ‖y t‖ ≤ ε * |t| * Real.exp (k * |t|) := by
  have hg : ∀ t, 0 ≤ t → gronwallBound 0 k ε t ≤ ε * t * Real.exp (k * t) := fun t ht ↦ by
    rcases hk.eq_or_lt with rfl | hk
    · simp [gronwallBound_K0]
    · rw [gronwallBound_of_K_ne_0 hk.ne']
      beta_reduce
      rw [zero_mul, zero_add]
      have h1 : Real.exp (k * t) - 1 ≤ k * t * Real.exp (k * t) := by
        have h2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(k * t)))
          (Real.exp_pos (k * t)).le
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
        linarith
      calc ε / k * (Real.exp (k * t) - 1) ≤ ε / k * (k * t * Real.exp (k * t)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = _ := by field_simp
  have key : ∀ {z z' : ℝ → E}, z 0 = 0 → (∀ t, HasDerivAt z (z' t) t) →
      (∀ t, |t| ≤ T → ‖z' t‖ ≤ k * ‖z t‖ + ε) → ∀ t, 0 ≤ t → t ≤ T →
        ‖z t‖ ≤ ε * t * Real.exp (k * t) := fun {z z'} h0 hd hb t ht htT ↦ by
    have h1 := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := z') (δ := 0) (K := k)
      (ε := ε) (a := 0) (b := T) (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd s).hasDerivWithinAt) (by rw [h0, norm_zero])
      (fun s hs ↦ hb s (by rw [abs_of_nonneg hs.1]; exact hs.2.le)) t ⟨ht, htT⟩
    rw [sub_zero] at h1
    exact h1.trans (hg t ht)
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact key h0 hd hb t h ht
  · rw [abs_of_nonpos h] at ht ⊢
    have h1 := key (z := fun s ↦ y (-s)) (z' := fun s ↦ -y' (-s)) (by simpa using h0)
      (fun s ↦ by simpa [Function.comp_def] using (hd (-s)).scomp s (hasDerivAt_neg s))
      (fun s hs ↦ by rw [norm_neg]; exact hb (-s) (by rwa [abs_neg])) (-t) (by linarith) ht
    simpa using h1

variable (V U : UnitaryFlow E)

/-- **The relative evolution** `V(-t) U(t)`. -/
def relative (t : ℝ) : E →L[ℂ] E := V.toCLM (-t) * U.toCLM t

theorem relative_apply (t : ℝ) (x : E) : V.relative U t x = V (-t) (U t x) := rfl

theorem norm_relative_apply (t : ℝ) (x : E) : ‖V.relative U t x‖ = ‖x‖ := by
  rw [relative_apply, (V (-t)).norm_map, (U t).norm_map]

theorem norm_relative_le (t : ℝ) : ‖V.relative U t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [norm_relative_apply, one_mul]

theorem relative_zero (x : E) : V.relative U 0 x = x := by
  rw [relative_apply, neg_zero, V.map_zero, U.map_zero]

theorem continuous_relative (x : E) : Continuous fun t ↦ V.relative U t x :=
  V.continuous_comp continuous_neg (U.continuous x)

/-! ### A bounded perturbation -/

section Perturb

variable {W : E →L[ℂ] E} (hW : (W : E →ₗ[ℂ] E).IsSymmetric)

/-- The relative evolution solves `y' = -i W(t) y`. -/
theorem hasDerivAt_relative (x : E) (t : ℝ) :
    HasDerivAt (fun t ↦ V.relative (V.perturb W hW) t x)
      (-Complex.I • V.conj t W (V.relative (V.perturb W hW) t x)) t :=
  (V.hasDerivAt_perturb hW x t).congr_deriv (V.interaction_apply _ _ _)

theorem norm_conj_apply_le (t : ℝ) (x : E) : ‖V.conj t W x‖ ≤ ‖W‖ * ‖x‖ := by
  rw [conj_apply, (V (-t)).norm_map]
  exact (W.le_opNorm _).trans_eq (by rw [(V t).norm_map])

/-- **An operator that commutes with the evolved perturbation commutes with the relative
evolution.** -/
theorem commute_relative {C : E →L[ℂ] E} (hC : ∀ t, Commute C (V.conj t W)) (t : ℝ) :
    Commute C (V.relative (V.perturb W hW) t) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change C (V.relative _ t x) = V.relative _ t (C x)
  have h1 := norm_le_mul_exp_of_hasDerivAt (T := |t|) (norm_nonneg W) le_rfl
    (y := fun s ↦ C (V.relative (V.perturb W hW) s x) - V.relative (V.perturb W hW) s (C x))
    (by rw [relative_zero, relative_zero, sub_self])
    (fun s ↦ ((C.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (V.hasDerivAt_relative hW x s)).fun_sub (V.hasDerivAt_relative hW (C x) s))
    (fun s _ ↦ ?_) (le_refl |t|)
  · rw [zero_mul, zero_mul] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  · have h2 : C (V.conj s W (V.relative (V.perturb W hW) s x)) =
        V.conj s W (C (V.relative (V.perturb W hW) s x)) :=
      congrArg (fun A : E →L[ℂ] E ↦ A (V.relative (V.perturb W hW) s x)) (hC s).eq
    change ‖C (-Complex.I • _) - -Complex.I • _‖ ≤ _
    rw [map_smul, h2, ← smul_sub, ← map_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, add_zero]
    exact V.norm_conj_apply_le _ _

/-- **The relative evolutions of two Hamiltonians** with the same perturbation are close if the
evolved perturbations are. -/
theorem norm_relative_sub_le (V' : UnitaryFlow E) {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ)
    (h : ∀ s, |s| ≤ |t| → ‖V.conj s W - V'.conj s W‖ ≤ δ) :
    ‖V.relative (V.perturb W hW) t - V'.relative (V'.perturb W hW) t‖ ≤
      δ * |t| * Real.exp (‖W‖ * |t|) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  have h1 := norm_le_mul_exp_of_hasDerivAt (T := |t|) (norm_nonneg W)
    (mul_nonneg hδ (norm_nonneg x))
    (y := fun s ↦ V.relative (V.perturb W hW) s x - V'.relative (V'.perturb W hW) s x)
    (by rw [relative_zero, relative_zero, sub_self])
    (fun s ↦ (V.hasDerivAt_relative hW x s).fun_sub (V'.hasDerivAt_relative hW x s))
    (fun s hs ↦ ?_) (le_refl |t|)
  · exact h1.trans (le_of_eq (by ring))
  · have h2 : V.conj s W (V.relative (V.perturb W hW) s x) -
        V'.conj s W (V'.relative (V'.perturb W hW) s x) =
        V.conj s W (V.relative (V.perturb W hW) s x - V'.relative (V'.perturb W hW) s x) +
          (V.conj s W - V'.conj s W) (V'.relative (V'.perturb W hW) s x) := by
      rw [map_sub, sub_apply]
      abel
    rw [← smul_sub, norm_smul, norm_neg, Complex.norm_I, one_mul, h2]
    refine (norm_add_le _ _).trans (add_le_add (V.norm_conj_apply_le _ _) ?_)
    refine ((V.conj s W - V'.conj s W).le_of_opNorm_le (h s hs) _).trans_eq ?_
    rw [norm_relative_apply]

end Perturb

/-! ### The filtered relative evolution -/

variable {f : ℝ → ℝ}

theorem norm_phase_mul (t c a : ℝ) : ‖(a : ℂ) * Complex.exp (t * c * Complex.I)‖ = |a| := by
  rw [norm_mul, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

theorem integrable_relative (hf : Integrable f) (c : ℝ) (x : E) :
    Integrable fun t : ℝ ↦ ((f t : ℂ) * Complex.exp (t * c * Complex.I)) • V.relative U t x := by
  refine (hf.abs.mul_const ‖x‖).mono' ?_ (.of_forall fun t ↦ ?_)
  · exact ((Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))).smul
        (V.continuous_relative U x).aestronglyMeasurable
  · rw [norm_smul, norm_phase_mul, norm_relative_apply]

/-- **The filtered relative evolution** `∫ f(t) e^{itc} V(-t) U(t) dt`, a strong integral. -/
def relativeFilter (hf : Integrable f) (c : ℝ) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ∫ t : ℝ, ((f t : ℂ) * Complex.exp (t * c * Complex.I)) • V.relative U t x
      map_add' := fun x y ↦ by
        simp only [map_add, smul_add]
        exact integral_add (V.integrable_relative U hf c x) (V.integrable_relative U hf c y)
      map_smul' := fun a x ↦ by
        simp only [map_smul, RingHom.id_apply, smul_comm _ a]
        exact integral_smul a _ } (∫ t, |f t|) fun x ↦ by
    refine (norm_integral_le_of_norm_le (hf.abs.mul_const ‖x‖) (.of_forall fun t ↦ ?_)).trans
      (le_of_eq (integral_mul_const _ _))
    rw [norm_smul, norm_phase_mul, norm_relative_apply]

variable (hf : Integrable f) (c : ℝ)

theorem relativeFilter_apply (x : E) : V.relativeFilter U hf c x =
    ∫ t : ℝ, ((f t : ℂ) * Complex.exp (t * c * Complex.I)) • V.relative U t x := rfl

theorem norm_relativeFilter_le : ‖V.relativeFilter U hf c‖ ≤ ∫ t, |f t| :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ abs_nonneg _) _

/-- An operator that commutes with the relative evolution commutes with the filtered one. -/
theorem commute_relativeFilter {C : E →L[ℂ] E} (hC : ∀ t, Commute C (V.relative U t)) :
    Commute C (V.relativeFilter U hf c) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  change C (V.relativeFilter U hf c x) = V.relativeFilter U hf c (C x)
  rw [relativeFilter_apply, ← C.integral_comp_comm (V.integrable_relative U hf c x),
    relativeFilter_apply]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  have h1 := DFunLike.congr_fun (hC t).eq x
  change C (V.relative U t x) = V.relative U t (C x) at h1
  simp only [map_smul, h1]

/-- The difference of two filtered relative evolutions. -/
theorem relativeFilter_sub_apply (V' U' : UnitaryFlow E) (x : E) :
    (V.relativeFilter U hf c - V'.relativeFilter U' hf c) x = ∫ t : ℝ, (f t : ℂ) •
      Complex.exp (t * c * Complex.I) • (V.relative U t x - V'.relative U' t x) := by
  rw [sub_apply, relativeFilter_apply, relativeFilter_apply,
    ← integral_sub (V.integrable_relative U hf c x) (V'.integrable_relative U' hf c x)]
  simp only [smul_smul, smul_sub]

/-- **Two filtered relative evolutions** differ by at most `∫ |f(t)| φ(t) dt`, if the relative
evolutions differ by at most `φ(t)`. -/
theorem norm_relativeFilter_sub_le (V' U' : UnitaryFlow E) {φ : ℝ → ℝ}
    (hφ : ∀ t, ‖V.relative U t - V'.relative U' t‖ ≤ φ t)
    (hint : Integrable fun t ↦ |f t| * φ t) :
    ‖V.relativeFilter U hf c - V'.relativeFilter U' hf c‖ ≤ ∫ t, |f t| * φ t := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun t ↦
    mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans (hφ t))) fun x ↦ ?_
  rw [relativeFilter_sub_apply, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hint.mul_const _) (.of_forall fun t ↦ ?_)
  rw [smul_smul, norm_smul, norm_phase_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((V.relative U t - V'.relative U' t).le_of_opNorm_le (hφ t) x) (abs_nonneg _)

/-- **The filtered relative evolution of an eigenvector** `w` of the second Hamiltonian, with the
energy `E₁`, is the filtered vector of the first one at the energy `E₀ = E₁ - c`. -/
theorem relativeFilter_apply_of_mem_graph {w : E} {E₁ : ℝ}
    (hw : (w, (E₁ : ℂ) • w) ∈ U.generator.graph) (E₀ : ℝ) :
    V.relativeFilter U hf (E₁ - E₀) w = V.filterVec f E₀ w := by
  rw [relativeFilter_apply, filterVec]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [relative_apply, U.apply_of_mem_graph hw, map_smul, smul_smul]
  congr 1
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

end ManyBody.UnitaryFlow

end
