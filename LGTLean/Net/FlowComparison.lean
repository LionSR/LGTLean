/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DrivenEvolution
import LGTLean.Net.PeriodicAverage

/-!
# Duhamel's formula for the evolution of an observable

In a C*-algebra let `τ_t(B) = e^{itD} B e^{-itD}` for a self-adjoint `D`, and let `U` be the
evolution of a bounded self-adjoint time-dependent generator `K`, that is
`U(t) = 1 - i ∫₀ᵗ K U` (`ManyBody.IsEvolution`). Then
```
U(t)* B U(t) - τ_t(B) = i ∫₀ᵗ U(s)* [K(s) - D, τ_{t-s}(B)] U(s) ds ,
```
so that `‖U(t)* B U(t) - τ_t(B)‖ ≤ |t| sup_s ‖[K(s) - D, τ_s(B)]‖`: only the commutator with the
evolved observable enters, not the norm of `K - D`.

This file mentions no gauge theory and belongs in QICLean.

Source: arXiv:1509.05386, `eq: start lr`, line 1188. There the integrand is printed as
`W(s)* [V̂(s), τ_s(O)] W(s)` with `W(s) = U(s)⁻¹ U(t)`; the times are to be read as above. This
does not change the bound.

## Main results

* `ManyBody.hasDerivAt_flow_comp` — the derivative of `τ_{r(s)}(X(s))`.
* `ManyBody.isEvolution_exp` — `e^{-itG}` is the evolution of the constant generator `G`.
* `ManyBody.IsEvolution.norm_conj_sub_flow_le` — the comparison with a time-dependent generator.
* `ManyBody.norm_flow_sub_flow_le` — the comparison of two time-independent generators.
-/

open NormedSpace MeasureTheory LGT.PeriodicAverage

namespace ManyBody

variable {A : Type*} [CStarAlgebra A]

/-! ### The evolution of a time-independent generator -/

section Flow

variable {N : A}

theorem norm_flow_eq (hN : IsSelfAdjoint N) (t : ℝ) (X : A) : ‖flow N t X‖ = ‖X‖ := by
  rw [flow, CStarRing.norm_mul_mem_unitary _ (exp_smul_I_smul_mem_unitary hN (-t)),
    CStarRing.norm_mem_unitary_mul _ (exp_smul_I_smul_mem_unitary hN t)]

theorem flow_neg_apply (N : A) (t : ℝ) (X : A) : flow N t (-X) = -flow N t X := by
  rw [← neg_one_smul ℂ, flow_smul, neg_one_smul]

theorem flow_sub (N : A) (t : ℝ) (X Y : A) : flow N t (X - Y) = flow N t X - flow N t Y := by
  rw [sub_eq_add_neg, flow_add, flow_neg_apply, sub_eq_add_neg]

/-- `τ_t` of the generator `-N` is `τ_{-t}` of `N`. -/
theorem flow_neg_generator (N : A) (t : ℝ) (X : A) : flow (-N) t X = flow N (-t) X := by
  simp only [flow, smul_neg, neg_smul, neg_neg]

theorem flow_add_time (N : A) (s t : ℝ) (X : A) : flow N (s + t) X = flow N s (flow N t X) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h : ∀ a b : ℝ, NormedSpace.exp ((a + b) • (Complex.I • N)) =
      NormedSpace.exp (a • (Complex.I • N)) * NormedSpace.exp (b • (Complex.I • N)) := fun a b ↦ by
    rw [add_smul, NormedSpace.exp_add_of_commute]
    exact ((Commute.refl _).smul_left _).smul_right _
  simp only [flow]
  rw [h s t, neg_add_rev, h (-t) (-s)]
  simp only [mul_assoc]

/-- The commutator with a multiple of the generator commutes with the evolution. -/
theorem lie_smul_flow (N : A) (c : ℂ) (t : ℝ) (X : A) :
    ⁅c • N, flow N t X⁆ = flow N t ⁅c • N, X⁆ := by
  have h : Commute (c • N) N := (Commute.refl N).smul_left c
  rw [Ring.lie_def, Ring.lie_def, flow_sub, flow_mul_left N X t h, flow_mul_right N X t h]

/-- The derivative of the evolution of a moving element:
`d/ds τ_{r(s)}(X(s)) = r'(s) i [N, τ_{r(s)}(X(s))] + τ_{r(s)}(X'(s))`. -/
theorem hasDerivAt_flow_comp (N : A) {r : ℝ → ℝ} {r' : ℝ} {X : ℝ → A} {X' : A} {s : ℝ}
    (hr : HasDerivAt r r' s) (hX : HasDerivAt X X' s) :
    HasDerivAt (fun s ↦ flow N (r s) (X s))
      (r' • ⁅Complex.I • N, flow N (r s) (X s)⁆ + flow N (r s) X') s := by
  set K := Complex.I • N
  have h1 : HasDerivAt (fun s ↦ exp (r s • K)) (r' • (K * exp (r s • K))) s :=
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) K (r s)).scomp s hr
  have h2 : HasDerivAt (fun s ↦ exp ((-r s) • K)) ((-r') • (exp ((-r s) • K) * K)) s :=
    (hasDerivAt_exp_smul_const (𝕂 := ℝ) K (-r s)).scomp (h := fun s ↦ -r s) s hr.fun_neg
  refine ((h1.fun_mul hX).fun_mul h2).congr_deriv ?_
  simp only [flow, Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm, neg_smul, add_mul,
    mul_assoc, mul_neg, K]
  abel

theorem locallyLipschitz_flow (N X : A) : LocallyLipschitz fun t : ℝ ↦ flow N t X := by
  have h : ∀ c : ℝ, LocallyLipschitz fun t : ℝ ↦ exp ((c * t) • (Complex.I • N)) := fun c ↦
    locallyLipschitz_exp.comp (LipschitzWith.locallyLipschitz (K := ‖c‖₊ * ‖Complex.I • N‖₊)
      (LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← sub_smul, ← mul_sub, norm_smul, norm_mul]
        push_cast
        exact le_of_eq (by ring)))
  have h1 := ((h 1).mul_of_normedRing (LocallyLipschitz.const X)).mul_of_normedRing (h (-1))
  simpa only [flow, one_mul, neg_one_mul] using h1

end Flow

/-! ### Duhamel's formula -/

/-- `e^{-itG}` is the evolution of the constant generator `G`. -/
theorem isEvolution_exp (G : A) :
    IsEvolution (fun _ ↦ G) (fun t : ℝ ↦ exp ((-t) • (Complex.I • G))) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ exp ((-t) • (Complex.I • G)))
      (-(Complex.I • (G * exp ((-t) • (Complex.I • G))))) t := fun t ↦ by
    have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • G) (-t)).scomp t (hasDerivAt_neg t)
    rwa [neg_one_smul, smul_mul_assoc] at h
  refine isEvolution_of_ae_hasDerivAt (M := ‖G‖) aestronglyMeasurable_const (fun _ ↦ le_rfl) ?_
    (by simp) (.of_forall hd)
  refine locallyLipschitz_exp.comp (LipschitzWith.locallyLipschitz (K := ‖Complex.I • G‖₊)
    (LipschitzWith.of_dist_le_mul fun a b ↦ ?_))
  rw [dist_eq_norm, ← sub_smul, norm_smul, coe_nnNorm, mul_comm, dist_comm, Real.dist_eq]
  gcongr
  rw [neg_sub_neg, Real.norm_eq_abs]

/-- **Duhamel's formula for an observable**: for the evolution `U` of a bounded self-adjoint
time-dependent generator `K`, a self-adjoint `D` with the evolution `τ`, and `B` with
`‖[K(s) - D, τ_{t-s}(B)]‖ ≤ C` for `s` between `0` and `t`, `‖U(t)* B U(t) - τ_t(B)‖ ≤ |t| C`.
Source: arXiv:1509.05386, `eq: start lr`, line 1188. -/
theorem IsEvolution.norm_conj_sub_flow_le {K U : ℝ → A} {M : ℝ}
    (hK : AEStronglyMeasurable K volume) (hM : ∀ t, ‖K t‖ ≤ M) (hs : ∀ t, IsSelfAdjoint (K t))
    (hU : IsEvolution K U) {D : A} (hD : IsSelfAdjoint D) (B : A) {t C : ℝ}
    (hC : ∀ s ∈ Set.uIcc 0 t, ‖⁅K s - D, flow D (t - s) B⁆‖ ≤ C) :
    ‖star (U t) * B * U t - flow D t B‖ ≤ |t| * C := by
  set X : ℝ → A := fun s ↦ flow D (t - s) B with hXdef
  have hu := hU.mem_unitary hK hM hs
  have hUl := hU.locallyLipschitz hK hM
  have hXl : LocallyLipschitz X := (locallyLipschitz_flow D B).comp
    (LipschitzWith.locallyLipschitz (K := 1) (LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left,
        abs_sub_comm]))
  have hXd : ∀ s, HasDerivAt X (-⁅Complex.I • D, X s⁆) s := fun s ↦ by
    have h := hasDerivAt_flow_comp D ((hasDerivAt_id s).const_sub t) (hasDerivAt_const s B)
    have h0 : flow D (t - s) (0 : A) = 0 := by simp [flow]
    simpa only [id_eq, h0, add_zero, neg_one_smul] using h
  have hnX : ∀ s, ‖X s‖ = ‖B‖ := fun s ↦ norm_flow_eq hD _ _
  set g : ℝ → A := fun s ↦ Complex.I • (star (U s) * ⁅K s - D, X s⁆ * U s) with hg
  have hgn : ∀ s, ‖g s‖ = ‖⁅K s - D, X s⁆‖ := fun s ↦ by
    rw [hg, norm_smul, Complex.norm_I, one_mul, CStarRing.norm_mul_mem_unitary _ (hu s),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hu s))]
  have hgm : AEStronglyMeasurable g volume := by
    have h1 := hU.continuous.aestronglyMeasurable (μ := (volume : Measure ℝ))
    have h2 := hXl.continuous.aestronglyMeasurable (μ := (volume : Measure ℝ))
    have h3 : AEStronglyMeasurable (fun s ↦ K s - D) volume := hK.sub aestronglyMeasurable_const
    have h4 := ((h1.star.mul ((h3.mul h2).sub (h2.mul h3))).mul h1).const_smul Complex.I
    exact h4
  have hgb : ∀ s, ‖g s‖ ≤ 2 * ((M + ‖D‖) * ‖B‖) := fun s ↦ by
    rw [hgn, ← hnX s, Ring.lie_def]
    have h1 := (norm_sub_le (K s) D).trans (add_le_add (hM s) le_rfl)
    have h2 := norm_mul_le (K s - D) (X s)
    have h3 := norm_mul_le (X s) (K s - D)
    have h4 := norm_sub_le ((K s - D) * X s) (X s * (K s - D))
    nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg (X s))]
  have hF : ∀ᵐ s, HasDerivAt (fun s ↦ star (U s) * X s * U s) (g s) s := by
    filter_upwards [hU.ae_hasDerivAt hK hM] with s h1
    refine ((h1.star.fun_mul (hXd s)).fun_mul h1).congr_deriv ?_
    rw [star_neg, star_smul, star_mul, (hs s).star_eq, Complex.star_def, Complex.conj_I]
    simp only [hg, Ring.lie_def, neg_smul, neg_neg, smul_mul_assoc, mul_smul_comm, smul_sub,
      sub_mul, mul_sub, mul_assoc, add_mul, mul_neg, neg_sub]
    abel
  have h1 := sub_eq_integral_of_ae_hasDerivAt
    (((star_isometry.lipschitzWith.locallyLipschitz.comp hUl).mul_of_normedRing
      hXl).mul_of_normedRing hUl) hgm continuous_const hgb hF 0 t
  have h2 : X t = B := by simp [hXdef]
  have h3 : X 0 = flow D t B := by simp [hXdef]
  simp only [Function.comp_apply, h2, h3, hU.zero, star_one, one_mul, mul_one] at h1
  rw [h1]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun s hs' ↦ ?_).trans_eq
    (by rw [sub_zero, mul_comm])
  rw [hgn]
  exact hC s (Set.uIoc_subset_uIcc hs')

/-- **The comparison of two evolutions of one observable**: if
`‖[G - D, τ^D_s(B)]‖ ≤ C` for `s` between `0` and `t`, then `‖τ^G_t(B) - τ^D_t(B)‖ ≤ |t| C`. -/
theorem norm_flow_sub_flow_le {G D : A} (hG : IsSelfAdjoint G) (hD : IsSelfAdjoint D) (B : A)
    {t C : ℝ} (hC : ∀ s ∈ Set.uIcc 0 t, ‖⁅G - D, flow D s B⁆‖ ≤ C) :
    ‖flow G t B - flow D t B‖ ≤ |t| * C := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h := (isEvolution_exp G).norm_conj_sub_flow_le aestronglyMeasurable_const
    (fun _ ↦ le_rfl) (fun _ ↦ hG) hD B (t := t) (C := C) fun s hs ↦ hC (t - s) (by
      rcases le_total 0 t with ht | ht
      · rw [Set.uIcc_of_le ht] at hs ⊢
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · rw [Set.uIcc_of_ge ht] at hs ⊢
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  rwa [star_exp, star_smul, star_smul, hG.star_eq, star_trivial, Complex.star_def,
    Complex.conj_I, neg_smul Complex.I, smul_neg, neg_smul, neg_neg, ← neg_smul] at h

end ManyBody
