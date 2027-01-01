/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DrivenEvolution
import LGTLean.Net.Leakage.DysonSum
import LGTLean.Net.Leakage.StrongLimit

/-!
# Time-dependent Hamiltonians with an unbounded diagonal part

Let `ω(t)` be a time-dependent real function of the configurations `κ`, bounded in time at every
configuration but in general not bounded on `κ`, for example the electric energy `g(t)² E²`, and let
`B(t)` be bounded operators of `ℓ²(κ, ℂ)`. The Schrödinger equation

`i ψ'(t) = (ω(t) + B(t)) ψ(t)`, `ψ(0) = x`,

is read in every component, as an integral equation (`ManyBody.IsDrivenSolution`). Every initial
state is allowed, whether it belongs to the domains of the `ω(t)` or not, and the coefficients may
have jumps. With the phases `e^{iθ(t)}`, `θ(t) = ∫₀ᵗ ω`, the equation becomes one with a bounded
generator (`ManyBody.IsDrivenSolution.phase_eq`). Consequences:

* a solution keeps its norm (`ManyBody.IsDrivenSolution.norm_eq`) and is unique
  (`ManyBody.IsDrivenSolution.unique`);
* it exists for every `x` if `B` is strongly continuous
  (`ManyBody.exists_isDrivenSolution`): it is the Dyson series of
  `LGTLean.Net.Leakage.DysonSum` in the frame of the phases;
* for a time-independent Hamiltonian it is `U(t) x` with the unitary group `U` of
  `LGTLean.Net.Leakage.Generator` (`ManyBody.IsGeneratedBy.isDrivenSolution`);
* it is the limit of the solutions with bounded diagonal parts, for example clipped ones
  (`ManyBody.IsDrivenSolution.tendsto_evolution`). Estimates for bounded energies that do not
  contain the bounds of the energies therefore hold for unbounded ones.

These statements mention no gauge theory and belong in QICLean. They are not taken from a source.
-/

open Filter Topology MeasureTheory Set LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Curves in a Hilbert space -/

section Curves

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The scalar product of two curves with `⟪f', g⟫ + ⟪f, g'⟫ = 0` almost everywhere is constant. -/
theorem inner_eq_of_ae_hasDerivAt {f g f' g' : ℝ → E} (hf : LocallyLipschitz f)
    (hg : LocallyLipschitz g) (hf' : ∀ᵐ s, HasDerivAt f (f' s) s)
    (hg' : ∀ᵐ s, HasDerivAt g (g' s) s) (h : ∀ s, ⟪f s, g' s⟫_ℂ + ⟪f' s, g s⟫_ℂ = 0) (t : ℝ) :
    ⟪f t, g t⟫_ℂ = ⟪f 0, g 0⟫_ℂ := by
  have h5 : LocallyLipschitz fun t ↦ ⟪f t, g t⟫_ℂ :=
    (contDiff_inner (𝕜 := ℂ) (E := E) (n := 1)).locallyLipschitz.comp (hf.prodMk hg)
  have key := sub_eq_integral_of_ae_hasDerivAt (g := fun _ ↦ (0 : ℂ)) (u := fun _ ↦ 0) h5
    aestronglyMeasurable_const continuous_const (fun _ ↦ by simp) (by
      filter_upwards [hf', hg'] with s h1 h2
      exact (h1.inner ℂ h2).congr_deriv (h s)) 0 t
  rwa [intervalIntegral.integral_zero, sub_eq_zero] at key

/-- **Duhamel's formula for a curve.** Let `U` be the evolution of the bounded self-adjoint
generator `K`, and let `φ` be a curve with `φ(t) = x - i ∫₀ᵗ (K φ + r)`. Then
`‖φ(t) - U(t) x‖ ≤ ∫₀ᵗ ‖r‖`. -/
theorem IsEvolution.norm_sub_apply_le [CompleteSpace E] {K U : ℝ → E →L[ℂ] E} {M : ℝ}
    (hU : IsEvolution K U) (hK : AEStronglyMeasurable K volume) (hM : ∀ s, ‖K s‖ ≤ M)
    (hs : ∀ s, IsSelfAdjoint (K s)) {φ r : ℝ → E} {x : E} (hφ : Continuous φ)
    (hr : AEStronglyMeasurable r volume) {u : ℝ → ℝ} (hu : Continuous u) (hru : ∀ s, ‖r s‖ ≤ u s)
    (h : ∀ t, φ t = x - Complex.I • ∫ s in (0 : ℝ)..t, (K s (φ s) + r s)) (t : ℝ) :
    ‖φ t - U t x‖ ≤ |∫ s in (0 : ℝ)..t, ‖r s‖| := by
  have hunit := hU.mem_unitary hK hM hs
  have hUl := hU.locallyLipschitz hK hM
  have hKφ : AEStronglyMeasurable (fun s ↦ K s (φ s)) volume :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      (hK.prodMk hφ.aestronglyMeasurable)
  have hb : ∀ s, ‖K s (φ s) + r s‖ ≤ M * ‖φ s‖ + u s := fun s ↦
    (norm_add_le _ _).trans (add_le_add ((K s).le_of_opNorm_le (hM s) _) (hru s))
  have hbc : Continuous fun s ↦ M * ‖φ s‖ + u s := by fun_prop
  have e : φ = fun t ↦ x - Complex.I • ∫ s in (0 : ℝ)..t, (K s (φ s) + r s) := funext h
  have hφl : LocallyLipschitz φ := by
    rw [e]
    exact (LocallyLipschitz.const x).sub ((lipschitzWith_smul Complex.I).locallyLipschitz.comp
      (locallyLipschitz_integral (hKφ.add hr) hbc hb 0))
  have hφd : ∀ᵐ s, HasDerivAt φ (-(Complex.I • (K s (φ s) + r s))) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
      (locallyIntegrable_of_norm_le (g := fun s ↦ K s (φ s) + r s) (hKφ.add hr) hbc hb)]
      with s h1
    exact (((h1 0).const_smul Complex.I).const_sub x).congr_of_eventuallyEq (.of_forall h)
  have hap : ContDiff ℝ 1 fun q : (E →L[ℂ] E) × E ↦ q.1 q.2 :=
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).contDiff.restrict_scalars ℝ
  have hstar : ∀ s (z : E), ‖star (U s) z‖ = ‖z‖ := fun s z ↦ by
    exact ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.star_mem (hunit s)) z
  have hsc : Continuous fun s ↦ star (U s) := hU.continuous.star
  have key := sub_eq_integral_of_ae_hasDerivAt (f := fun s ↦ star (U s) (φ s))
    (g := fun s ↦ -(Complex.I • star (U s) (r s))) (u := u)
    (hap.locallyLipschitz.comp
      ((star_isometry.lipschitzWith.locallyLipschitz.comp hUl).prodMk hφl))
    (((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).continuous.comp_aestronglyMeasurable
      (hsc.aestronglyMeasurable.prodMk hr)).const_smul Complex.I).neg hu (fun s ↦ by
        rw [norm_neg, norm_smul, Complex.norm_I, one_mul, hstar]
        exact hru s) ?_ 0 t
  · have h0 : φ 0 = x := by rw [h 0]; simp
    have h1 : φ t - U t x = U t (star (U t) (φ t) - x) := by
      rw [map_sub]
      have h2 := DFunLike.congr_fun (Unitary.mem_iff.mp (hunit t)).2 (φ t)
      exact congrArg (· - U t x) h2.symm
    rw [h0, hU.zero, star_one] at key
    change star (U t) (φ t) - x = _ at key
    have hUn : ∀ z, ‖U t z‖ = ‖z‖ := fun z ↦
      ContinuousLinearMap.norm_map_of_mem_unitary (hunit t) z
    rw [h1, hUn, key]
    refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans_eq ?_
    simp only [norm_neg, norm_smul, Complex.norm_I, one_mul, hstar]
  · filter_upwards [hU.ae_hasDerivAt hK hM, hφd] with s h1 h2
    have h4 := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := E) (F := E)).hasFDerivAt
      (star (U s), φ s)).restrictScalars ℝ
    refine (h4.comp_hasDerivAt s (h1.star.prodMk h2)).congr_deriv ?_
    have h5 : star (-(Complex.I • (K s * U s))) = Complex.I • (star (U s) * K s) := by
      rw [star_neg, star_smul, star_mul, (hs s).star_eq, Complex.star_def, Complex.conj_I]
      simp
    change star (U s) (-(Complex.I • (K s (φ s) + r s))) + star (-(Complex.I • (K s * U s))) (φ s) =
      -(Complex.I • star (U s) (r s))
    rw [h5, smul_apply, map_neg, map_smul, map_add, mul_apply_eq_comp, smul_add]
    abel

end Curves

variable {κ : Type*}

/-! ### Phases that depend on time -/

section Phase

/-- The phases `e^{iθ(t)}`, `θ(t, k) = ∫₀ᵗ ω(s, k) ds`. -/
def drivenPhase (ω : ℝ → κ → ℝ) (t : ℝ) : ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ) :=
  phaseIsometry (fun k ↦ Complex.exp ((∫ s in (0 : ℝ)..t, ω s k : ℝ) * Complex.I))
    fun _ ↦ Complex.norm_exp_ofReal_mul_I _

variable {ω : ℝ → κ → ℝ} {W : κ → ℝ}

theorem drivenPhase_apply (ω : ℝ → κ → ℝ) (t : ℝ) (x : ℓ²(κ, ℂ)) (k : κ) :
    drivenPhase ω t x k = Complex.exp ((∫ s in (0 : ℝ)..t, ω s k : ℝ) * Complex.I) * x k := rfl

@[simp] theorem drivenPhase_neg_apply (ω : ℝ → κ → ℝ) (t : ℝ) (x : ℓ²(κ, ℂ)) :
    drivenPhase (fun s k ↦ -ω s k) t (drivenPhase ω t x) = x := lp.ext (funext fun k ↦ by
  rw [drivenPhase_apply, drivenPhase_apply, ← mul_assoc, ← Complex.exp_add,
    intervalIntegral.integral_neg]
  simp)

@[simp] theorem drivenPhase_apply_neg (ω : ℝ → κ → ℝ) (t : ℝ) (x : ℓ²(κ, ℂ)) :
    drivenPhase ω t (drivenPhase (fun s k ↦ -ω s k) t x) = x := by
  simpa using drivenPhase_neg_apply (fun s k ↦ -ω s k) t x

/-- The phases are unitary. -/
theorem inner_drivenPhase_left (ω : ℝ → κ → ℝ) (t : ℝ) (x y : ℓ²(κ, ℂ)) :
    ⟪drivenPhase ω t x, y⟫_ℂ = ⟪x, drivenPhase (fun s k ↦ -ω s k) t y⟫_ℂ := by
  rw [← (drivenPhase ω t).inner_map_map x, drivenPhase_apply_neg]

variable (hω : ∀ k, AEStronglyMeasurable (fun s ↦ ω s k) volume) (hW : ∀ s k, |ω s k| ≤ W k)
include hω hW

/-- The phases are jointly continuous in the time and the state. -/
theorem continuous_drivenPhase_uncurry :
    Continuous fun q : ℝ × ℓ²(κ, ℂ) ↦ drivenPhase ω q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun q ↦ UnitaryFlow.tendsto_isometry_apply
    (A := drivenPhase ω q.1) (An := fun q : ℝ × ℓ²(κ, ℂ) ↦ drivenPhase ω q.1) (fun x ↦ ?_)
      continuous_snd.continuousAt
  refine tendsto_phaseIsometry _ (fun (q : ℝ × ℓ²(κ, ℂ)) k ↦
    Complex.norm_exp_ofReal_mul_I (∫ s in (0 : ℝ)..q.1, ω s k)) (fun k ↦ ?_) x
  have h1 : Continuous fun t ↦ ∫ s in (0 : ℝ)..t, ω s k :=
    (locallyLipschitz_integral (hω k) continuous_const (fun s ↦ hW s k) 0).continuous
  exact (by fun_prop : Continuous fun q : ℝ × ℓ²(κ, ℂ) ↦
    Complex.exp (((∫ s in (0 : ℝ)..q.1, ω s k : ℝ) : ℂ) * Complex.I)).continuousAt

theorem continuous_drivenPhase_comp {ψ : ℝ → ℓ²(κ, ℂ)} (hψ : Continuous ψ) :
    Continuous fun t ↦ drivenPhase ω t (ψ t) :=
  Continuous.comp (g := fun q : ℝ × ℓ²(κ, ℂ) ↦ drivenPhase ω q.1 q.2) (f := fun t ↦ (t, ψ t))
    (continuous_drivenPhase_uncurry hω hW) (continuous_id.prodMk hψ)

theorem aestronglyMeasurable_drivenPhase_comp {g : ℝ → ℓ²(κ, ℂ)}
    (hg : AEStronglyMeasurable g volume) :
    AEStronglyMeasurable (fun t ↦ drivenPhase ω t (g t)) volume :=
  Continuous.comp_aestronglyMeasurable (g := fun q : ℝ × ℓ²(κ, ℂ) ↦ drivenPhase ω q.1 q.2)
    (f := fun t ↦ (t, g t)) (continuous_drivenPhase_uncurry hω hW)
    (aestronglyMeasurable_id.prodMk hg)

end Phase

/-! ### The equation in every component -/

/-- The component `k` of a square-summable function. -/
theorem aestronglyMeasurable_apply {g : ℝ → ℓ²(κ, ℂ)} (hg : AEStronglyMeasurable g volume) (k : κ) :
    AEStronglyMeasurable (fun t ↦ g t k) volume :=
  (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous.comp_aestronglyMeasurable hg

/-- **The change of the frame.** If `ψ_k(t) = x_k - i ∫₀ᵗ (ω_k ψ_k + g_k)` in every component, then
`χ = e^{iθ'} ψ`, `θ'(t) = ∫₀ᵗ ω'`, satisfies
`χ_k(t) = x_k - i ∫₀ᵗ ((ω_k - ω'_k) χ_k + (e^{iθ'} g)_k)`. -/
theorem drivenPhase_apply_eq {ω ω' : ℝ → κ → ℝ} {W W' : κ → ℝ} {ψ g : ℝ → ℓ²(κ, ℂ)} {u : ℝ → ℝ}
    {x : ℓ²(κ, ℂ)} (hω : ∀ k, AEStronglyMeasurable (fun s ↦ ω s k) volume)
    (hW : ∀ s k, |ω s k| ≤ W k) (hω' : ∀ k, AEStronglyMeasurable (fun s ↦ ω' s k) volume)
    (hW' : ∀ s k, |ω' s k| ≤ W' k) (hψ : Continuous ψ) (hg : AEStronglyMeasurable g volume)
    (hu : Continuous u) (hgu : ∀ t, ‖g t‖ ≤ u t)
    (h : ∀ k t, ψ t k = x k - Complex.I * ∫ s in (0 : ℝ)..t, ((ω s k : ℂ) * ψ s k + g s k))
    (k : κ) (t : ℝ) : drivenPhase ω' t (ψ t) k = x k - Complex.I * ∫ s in (0 : ℝ)..t,
      (((ω s k - ω' s k : ℝ) : ℂ) * drivenPhase ω' s (ψ s) k + drivenPhase ω' s (g s) k) := by
  have hψk : Continuous fun s ↦ ψ s k := (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous.comp hψ
  have hgk := aestronglyMeasurable_apply hg k
  have hap : ∀ y : ℓ²(κ, ℂ), ‖y k‖ ≤ ‖y‖ := fun y ↦ lp.norm_apply_le_norm two_ne_zero y k
  have hof : ∀ {f : ℝ → ℝ}, AEStronglyMeasurable f volume →
      AEStronglyMeasurable (fun s ↦ (f s : ℂ)) volume := fun hf ↦
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf
  -- the integrand of the equation
  set F : ℝ → ℂ := fun s ↦ (ω s k : ℂ) * ψ s k + g s k with hF
  have hFm : AEStronglyMeasurable F volume :=
    ((hof (hω k)).mul hψk.aestronglyMeasurable).add hgk
  have hFb : ∀ s, ‖F s‖ ≤ W k * ‖ψ s k‖ + u s := fun s ↦ by
    refine (norm_add_le _ _).trans (add_le_add ?_ ((hap _).trans (hgu s)))
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_right (hW s k) (norm_nonneg _)
  have hFc : Continuous fun s ↦ W k * ‖ψ s k‖ + u s := by fun_prop
  have h1 : (fun s ↦ ψ s k) = fun t ↦ x k - Complex.I * ∫ s in (0 : ℝ)..t, F s := funext (h k)
  have hψl : LocallyLipschitz fun s ↦ ψ s k := by
    rw [h1]
    exact (LocallyLipschitz.const _).sub ((lipschitzWith_smul Complex.I).locallyLipschitz.comp
      (locallyLipschitz_integral hFm hFc hFb 0))
  have hψd : ∀ᵐ s, HasDerivAt (fun s ↦ ψ s k) (-(Complex.I * F s)) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
      (locallyIntegrable_of_norm_le hFm hFc hFb)] with s hs
    rw [h1]
    exact ((hs 0).const_mul Complex.I).const_sub _
  -- the phase
  set θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ω' s k with hθ
  have hθl : LocallyLipschitz θ :=
    locallyLipschitz_integral (hω' k) continuous_const (fun s ↦ hW' s k) 0
  set c : ℝ → ℂ := fun t ↦ Complex.exp ((θ t : ℂ) * Complex.I) with hc
  have hcl : LocallyLipschitz c := by
    have h2 : ContDiff ℝ 1 fun a : ℝ ↦ Complex.exp ((a : ℂ) * Complex.I) :=
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
    exact h2.locallyLipschitz.comp hθl
  have hcd : ∀ᵐ s, HasDerivAt c (c s * (ω' s k * Complex.I)) s := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
      (locallyIntegrable_of_norm_le (hω' k) continuous_const fun s ↦ hW' s k)] with s hs
    exact ((hs 0).ofReal_comp.mul_const Complex.I).cexp
  have hcn : ∀ s, ‖c s‖ = 1 := fun s ↦ Complex.norm_exp_ofReal_mul_I _
  have hcc : Continuous c := hcl.continuous
  -- the derivative of the product
  set G : ℝ → ℂ := fun s ↦
    ((ω s k - ω' s k : ℝ) : ℂ) * (c s * ψ s k) + c s * g s k with hG
  have key := sub_eq_integral_of_ae_hasDerivAt (f := fun s ↦ c s * ψ s k)
    (g := fun s ↦ -(Complex.I * G s)) (u := fun s ↦ (W k + W' k) * ‖ψ s k‖ + u s)
    (hcl.mul_of_normedRing hψl) ?_ (by fun_prop) (fun s ↦ ?_) ?_ 0 t
  · have h0 : c 0 = 1 := by simp [hc, hθ]
    have h2 : ψ 0 k = x k := by simpa using h k 0
    rw [h0, h2, one_mul, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      sub_eq_iff_eq_add'] at key
    rw [drivenPhase_apply]
    exact key.trans (sub_eq_add_neg _ _).symm
  · exact (((hof ((hω k).sub (hω' k))).mul (hcc.mul hψk).aestronglyMeasurable).add
      (hcc.aestronglyMeasurable.mul hgk)).const_smul Complex.I |>.neg
  · rw [norm_neg, norm_mul, Complex.norm_I, one_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, norm_mul, hcn, one_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hW s k) (hW' s k)))
        (norm_nonneg _)
    · rw [norm_mul, hcn, one_mul]
      exact (hap _).trans (hgu s)
  · filter_upwards [hψd, hcd] with s h2 h3
    refine (h3.fun_mul h2).congr_deriv ?_
    simp only [hG, hF]
    push_cast
    ring

/-! ### Solutions of the Schrödinger equation -/

/-- **The Schrödinger equation with a time-dependent diagonal part**: the curve `ψ` is continuous,
and `ψ_k(t) = x_k - i ∫₀ᵗ (ω_k(s) ψ_k(s) + (B(s) ψ(s))_k) ds` for every configuration `k`. The
states `ψ(t)` need not belong to the domains of the multiplications by `ω(t)`. -/
structure IsDrivenSolution (ω : ℝ → κ → ℝ) (B : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (x : ℓ²(κ, ℂ))
    (ψ : ℝ → ℓ²(κ, ℂ)) : Prop where
  /-- The curve is continuous. -/
  continuous : Continuous ψ
  /-- The equation in the component `k`. -/
  eq : ∀ k t, ψ t k =
    x k - Complex.I * ∫ s in (0 : ℝ)..t, ((ω s k : ℂ) * ψ s k + B s (ψ s) k)

namespace IsDrivenSolution

variable {ω : ℝ → κ → ℝ} {W : κ → ℝ} {B : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {x y : ℓ²(κ, ℂ)}
  {ψ ψ' : ℝ → ℓ²(κ, ℂ)} {β : ℝ}

theorem zero (h : IsDrivenSolution ω B x ψ) : ψ 0 = x :=
  lp.ext (funext fun k ↦ by simpa using h.eq k 0)

variable (hω : ∀ k, AEStronglyMeasurable (fun s ↦ ω s k) volume) (hW : ∀ s k, |ω s k| ≤ W k)
  (hB : ∀ z : ℝ → ℓ²(κ, ℂ), Continuous z → AEStronglyMeasurable (fun s ↦ B s (z s)) volume)
  (hβ : ∀ s, ‖B s‖ ≤ β)
include hω hW hB hβ

/-- **The equation in the frame of the phases** `e^{iθ(t)}`, `θ = ∫₀ᵗ ω`: with `χ = e^{iθ} ψ`,
`χ(t) = x - i ∫₀ᵗ e^{iθ(s)} B(s) ψ(s) ds`, an integral of vectors. -/
theorem phase_eq (h : IsDrivenSolution ω B x ψ) (t : ℝ) :
    drivenPhase ω t (ψ t) =
      x - Complex.I • ∫ s in (0 : ℝ)..t, drivenPhase ω s (B s (ψ s)) := by
  have hu : Continuous fun s ↦ β * ‖ψ s‖ := continuous_const.mul h.continuous.norm
  have hgu : ∀ s, ‖B s (ψ s)‖ ≤ β * ‖ψ s‖ := fun s ↦ (B s).le_of_opNorm_le (hβ s) _
  have hm := hB ψ h.continuous
  have hi : IntervalIntegrable (fun s ↦ drivenPhase ω s (B s (ψ s))) volume 0 t :=
    intervalIntegrable_of_norm_le (aestronglyMeasurable_drivenPhase_comp hω hW hm) hu
      (fun s ↦ ((drivenPhase ω s).norm_map _).trans_le (hgu s)) _ _
  refine lp.ext (funext fun k ↦ ?_)
  rw [drivenPhase_apply_eq hω hW hω hW h.continuous hm hu hgu h.eq]
  have h1 := (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).intervalIntegral_comp_comm hi
  change ∫ s in (0 : ℝ)..t, drivenPhase ω s (B s (ψ s)) k =
    (∫ s in (0 : ℝ)..t, drivenPhase ω s (B s (ψ s))) k at h1
  simp only [sub_self, Complex.ofReal_zero, zero_mul, zero_add]
  rw [h1]
  rfl

/-- In the frame of the phases a solution is differentiable at almost every time. -/
theorem ae_hasDerivAt_phase (h : IsDrivenSolution ω B x ψ) :
    LocallyLipschitz (fun t ↦ drivenPhase ω t (ψ t)) ∧ ∀ᵐ t, HasDerivAt
      (fun t ↦ drivenPhase ω t (ψ t)) (-(Complex.I • drivenPhase ω t (B t (ψ t)))) t := by
  have hu : Continuous fun s ↦ β * ‖ψ s‖ := continuous_const.mul h.continuous.norm
  have hgm := aestronglyMeasurable_drivenPhase_comp hω hW (hB ψ h.continuous)
  have hgu : ∀ s, ‖drivenPhase ω s (B s (ψ s))‖ ≤ β * ‖ψ s‖ := fun s ↦
    ((drivenPhase ω s).norm_map _).trans_le ((B s).le_of_opNorm_le (hβ s) _)
  have e : (fun t ↦ drivenPhase ω t (ψ t)) =
      fun t ↦ x - Complex.I • ∫ s in (0 : ℝ)..t, drivenPhase ω s (B s (ψ s)) :=
    funext (h.phase_eq hω hW hB hβ)
  rw [e]
  refine ⟨(LocallyLipschitz.const x).sub ((lipschitzWith_smul Complex.I).locallyLipschitz.comp
    (locallyLipschitz_integral hgm hu hgu 0)), ?_⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral
    (locallyIntegrable_of_norm_le hgm hu hgu)] with s hs
  exact ((hs 0).const_smul Complex.I).const_sub _

/-- The scalar product of two solutions is constant if the `B(s)` are self-adjoint. -/
theorem inner_eq (hs : ∀ s, IsSelfAdjoint (B s)) (h : IsDrivenSolution ω B x ψ)
    (h' : IsDrivenSolution ω B y ψ') (t : ℝ) : ⟪ψ t, ψ' t⟫_ℂ = ⟪x, y⟫_ℂ := by
  obtain ⟨h1, h2⟩ := h.ae_hasDerivAt_phase hω hW hB hβ
  obtain ⟨h3, h4⟩ := h'.ae_hasDerivAt_phase hω hW hB hβ
  have key := inner_eq_of_ae_hasDerivAt h1 h3 h2 h4 (fun s ↦ ?_) t
  · rwa [LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, h.zero, h'.zero] at key
  · have h9 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hs s)
    have h8 : ⟪B s (ψ s), ψ' s⟫_ℂ = ⟪ψ s, B s (ψ' s)⟫_ℂ := h9 _ _
    rw [inner_neg_left, inner_neg_right, inner_smul_left, inner_smul_right,
      LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, h8, Complex.conj_I]
    ring

/-- **A solution keeps its norm.** -/
theorem norm_eq (hs : ∀ s, IsSelfAdjoint (B s)) (h : IsDrivenSolution ω B x ψ) (t : ℝ) :
    ‖ψ t‖ = ‖x‖ := by
  have h1 := h.inner_eq hω hW hB hβ hs h t
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h1)

/-- **The solution is unique.** -/
theorem unique (hs : ∀ s, IsSelfAdjoint (B s)) (h : IsDrivenSolution ω B x ψ)
    (h' : IsDrivenSolution ω B x ψ') : ψ = ψ' := by
  funext t
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ), inner_sub_left, inner_sub_right,
    inner_sub_right, h.inner_eq hω hW hB hβ hs h, h.inner_eq hω hW hB hβ hs h',
    h'.inner_eq hω hW hB hβ hs h, h'.inner_eq hω hW hB hβ hs h']
  ring

/-- **The limit of bounded diagonal parts.** Let `D_n(t)` be the multiplication by `ω_n(t)`, bounded
and measurable in the operator norm, with `ω_n(t, k) = ω(t, k)` for all `t` as soon as `n` is large
in dependence of `k`, for example clipped energies. Then the evolutions `U_n` of `D_n + B` converge
to the solution: `U_n(t) x → ψ(t)`. -/
theorem tendsto_evolution (hs : ∀ s, IsSelfAdjoint (B s)) (h : IsDrivenSolution ω B x ψ)
    (hBm : AEStronglyMeasurable B volume) {ωn : ℕ → ℝ → κ → ℝ}
    (hωn : ∀ n k, AEStronglyMeasurable (fun s ↦ ωn n s k) volume)
    {Wn : ℕ → κ → ℝ} (hWn : ∀ n s k, |ωn n s k| ≤ Wn n k)
    (hlim : ∀ k, ∀ᶠ n in atTop, ∀ s, ωn n s k = ω s k)
    {D : ℕ → ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {M : ℕ → ℝ}
    (hDm : ∀ n, AEStronglyMeasurable (D n) volume) (hDM : ∀ n s, ‖D n s‖ ≤ M n)
    (hDs : ∀ n s, IsSelfAdjoint (D n s)) (hD : ∀ n s z k, D n s z k = (ωn n s k : ℂ) * z k)
    {U : ℕ → ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hU : ∀ n, IsEvolution (fun s ↦ D n s + B s) (U n)) (t : ℝ) :
    Tendsto (fun n ↦ U n t x) atTop (𝓝 (ψ t)) := by
  -- the phases of the difference of the diagonal parts
  set θ : ℕ → ℝ → κ → ℝ := fun n s k ↦ ω s k - ωn n s k with hθ
  have hθm : ∀ n k, AEStronglyMeasurable (fun s ↦ θ n s k) volume := fun n k ↦
    (hω k).sub (hωn n k)
  have hθb : ∀ n s k, |θ n s k| ≤ W k + Wn n k := fun n s k ↦
    (abs_sub _ _).trans (add_le_add (hW s k) (hWn n s k))
  have hphase : ∀ s z, Tendsto (fun n ↦ drivenPhase (θ n) s z) atTop (𝓝 z) := fun s z ↦ by
    have h1 := tendsto_phaseIsometry (c := fun _ : κ ↦ 1) (fun _ ↦ norm_one)
      (cn := fun n k ↦ Complex.exp ((∫ u in (0 : ℝ)..s, θ n u k : ℝ) * Complex.I))
      (fun _ _ ↦ Complex.norm_exp_ofReal_mul_I _) (l := atTop) (fun k ↦ ?_) z
    · have h2 : phaseIsometry (fun _ : κ ↦ (1 : ℂ)) (fun _ ↦ norm_one) z = z :=
        lp.ext (funext fun k ↦ by rw [phaseIsometry_apply, one_mul])
      rwa [h2] at h1
    · refine tendsto_const_nhds.congr' ((hlim k).mono fun n h3 ↦ ?_)
      simp [hθ, h3]
  have hu : Continuous fun s ↦ β * ‖ψ s‖ := continuous_const.mul h.continuous.norm
  have hgu : ∀ s, ‖B s (ψ s)‖ ≤ β * ‖ψ s‖ := fun s ↦ (B s).le_of_opNorm_le (hβ s) _
  have hgm := hB ψ h.continuous
  -- the curve in the frame of these phases
  set φ : ℕ → ℝ → ℓ²(κ, ℂ) := fun n s ↦ drivenPhase (θ n) s (ψ s) with hφ
  have hφc : ∀ n, Continuous (φ n) := fun n ↦
    continuous_drivenPhase_comp (hθm n) (hθb n) h.continuous
  have hφn : ∀ n s, ‖φ n s‖ = ‖ψ s‖ := fun n s ↦ (drivenPhase (θ n) s).norm_map _
  set r : ℕ → ℝ → ℓ²(κ, ℂ) := fun n s ↦ drivenPhase (θ n) s (B s (ψ s)) - B s (φ n s) with hr
  have hrm : ∀ n, AEStronglyMeasurable (r n) volume := fun n ↦
    (aestronglyMeasurable_drivenPhase_comp (hθm n) (hθb n) hgm).sub (hB _ (hφc n))
  have hrb : ∀ n s, ‖r n s‖ ≤ 2 * (β * ‖ψ s‖) := fun n s ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [two_mul, (drivenPhase (θ n) s).norm_map]
    exact add_le_add (hgu s) (((B s).le_of_opNorm_le (hβ s) _).trans_eq (by rw [hφn]))
  have hDφ : ∀ n, AEStronglyMeasurable (fun s ↦ D n s (φ n s)) volume := fun n ↦
    (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := ℓ²(κ, ℂ))
      (F := ℓ²(κ, ℂ))).continuous.comp_aestronglyMeasurable
        ((hDm n).prodMk (hφc n).aestronglyMeasurable)
  have hφeq : ∀ n t, φ n t = x - Complex.I • ∫ s in (0 : ℝ)..t, ((D n s + B s) (φ n s) + r n s) :=
    fun n t ↦ by
      have e : ∀ s, (D n s + B s) (φ n s) + r n s =
          D n s (φ n s) + drivenPhase (θ n) s (B s (ψ s)) := fun s ↦ by
        simp only [hr, add_apply]
        rw [add_assoc, add_sub_cancel]
      have hi : IntervalIntegrable
          (fun s ↦ D n s (φ n s) + drivenPhase (θ n) s (B s (ψ s))) volume 0 t := by
        refine intervalIntegrable_of_norm_le (u := fun s ↦ M n * ‖ψ s‖ + β * ‖ψ s‖)
          ((hDφ n).add (aestronglyMeasurable_drivenPhase_comp (hθm n) (hθb n) hgm))
          (by have := h.continuous; fun_prop) (fun s ↦ (norm_add_le _ _).trans (add_le_add ?_ ?_))
          _ _
        · exact ((D n s).le_of_opNorm_le (hDM n s) _).trans_eq (by rw [hφn])
        · rw [(drivenPhase (θ n) s).norm_map]
          exact hgu s
      simp only [e]
      refine lp.ext (funext fun k ↦ ?_)
      have h1 := drivenPhase_apply_eq hω hW (hθm n) (hθb n) h.continuous hgm hu hgu h.eq k t
      have h2 := (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).intervalIntegral_comp_comm hi
      change ∫ s in (0 : ℝ)..t, (D n s (φ n s) k + drivenPhase (θ n) s (B s (ψ s)) k) =
        (∫ s in (0 : ℝ)..t, (D n s (φ n s) + drivenPhase (θ n) s (B s (ψ s)))) k at h2
      change _ = x k - Complex.I *
        (∫ s in (0 : ℝ)..t, (D n s (φ n s) + drivenPhase (θ n) s (B s (ψ s)))) k
      rw [← h2]
      refine h1.trans ?_
      congr 2
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [hD, hθ, sub_sub_cancel]
      rfl
  have hest : ∀ n, ‖φ n t - U n t x‖ ≤ |∫ s in (0 : ℝ)..t, ‖r n s‖| := fun n ↦
    (hU n).norm_sub_apply_le (M := M n + β) ((hDm n).add hBm)
      (fun s ↦ (norm_add_le _ _).trans (add_le_add (hDM n s) (hβ s)))
      (fun s ↦ (hDs n s).add (hs s)) (hφc n) (hrm n) (continuous_const.mul hu) (hrb n)
      (hφeq n) t
  have hr0 : ∀ s, Tendsto (fun n ↦ ‖r n s‖) atTop (𝓝 0) := fun s ↦ by
    have h1 := (hphase s (B s (ψ s))).sub (((B s).continuous.tendsto _).comp (hphase s (ψ s)))
    rw [sub_self] at h1
    simpa using h1.norm
  have hint : Tendsto (fun n ↦ |∫ s in (0 : ℝ)..t, ‖r n s‖|) atTop (𝓝 0) := by
    have h1 := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (a := 0) (b := t) (μ := volume) (F := fun n s ↦ ‖r n s‖) (f := fun _ ↦ (0 : ℝ))
      (fun s ↦ 2 * (β * ‖ψ s‖)) (.of_forall fun n ↦ (hrm n).norm.restrict)
      (.of_forall fun n ↦ .of_forall fun s _ ↦ by rw [norm_norm]; exact hrb n s)
      ((continuous_const.mul hu).intervalIntegrable _ _) (.of_forall fun s _ ↦ hr0 s)
    simpa using h1.abs
  have h2 : Tendsto (fun n ↦ φ n t - U n t x) atTop (𝓝 0) := squeeze_zero_norm hest hint
  have h3 := (hphase t (ψ t)).sub h2
  rw [sub_zero] at h3
  exact h3.congr fun n ↦ sub_sub_cancel _ _

end IsDrivenSolution

/-! ### Existence -/

section Existence

variable {ω : ℝ → κ → ℝ} {W : κ → ℝ} {B : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {β : ℝ}

/-- **Existence of the solution** for every initial state, for a strongly continuous bounded part:
the Dyson series in the frame of the phases. -/
theorem exists_isDrivenSolution (hω : ∀ k, AEStronglyMeasurable (fun s ↦ ω s k) volume)
    (hW : ∀ s k, |ω s k| ≤ W k) (hBc : ∀ z, Continuous fun s ↦ B s z) (hβ : ∀ s, ‖B s‖ ≤ β)
    (hs : ∀ s, IsSelfAdjoint (B s)) (x : ℓ²(κ, ℂ)) : ∃ ψ, IsDrivenSolution ω B x ψ := by
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hβ 0)
  have hω' : ∀ k, AEStronglyMeasurable (fun s ↦ -ω s k) volume := fun k ↦ (hω k).neg
  have hW' : ∀ s k, |-ω s k| ≤ W k := fun s k ↦ (abs_neg _).trans_le (hW s k)
  have hBcomp : ∀ {z : ℝ → ℓ²(κ, ℂ)}, Continuous z → Continuous fun s ↦ B s (z s) := fun {z} hz ↦ by
    refine continuous_iff_continuousAt.2 fun s₀ ↦ ?_
    have h1 : Tendsto (fun s ↦ B s (z s - z s₀)) (𝓝 s₀) (𝓝 0) := by
      refine squeeze_zero_norm (fun s ↦ (B s).le_of_opNorm_le (hβ s) _) ?_
      simpa using ((hz.tendsto s₀).sub_const (z s₀)).norm.const_mul β
    have h2 := h1.add ((hBc (z s₀)).tendsto s₀)
    rw [zero_add] at h2
    exact h2.congr fun s ↦ by rw [map_sub, sub_add_cancel]
  -- the generator in the frame of the phases
  set P : ℝ → ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ) := drivenPhase ω with hP
  set Q : ℝ → ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ) := drivenPhase fun s k ↦ -ω s k with hQ
  let G : ℝ → ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ) := fun s ↦
    (-Complex.I) • (P s).toLinearMap ∘ₗ (B s : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) ∘ₗ (Q s).toLinearMap
  have hG : ∀ s z, G s z = -Complex.I • P s (B s (Q s z)) := fun _ _ ↦ rfl
  let F : ℕ → Submodule ℂ ℓ²(κ, ℂ) := fun _ ↦ ⊤
  have hGc : ∀ z, Continuous fun s ↦ G s z := fun z ↦
    (continuous_drivenPhase_comp hω hW
      (hBcomp (continuous_drivenPhase_comp hω' hW' (continuous_const (y := z))))).const_smul _
  have hGn : ∀ s z, ‖G s z‖ ≤ β * ‖z‖ := fun s z ↦ by
    rw [hG, norm_smul, norm_neg, Complex.norm_I, one_mul, (P s).norm_map]
    exact ((B s).le_of_opNorm_le (hβ s) _).trans_eq (by rw [(Q s).norm_map])
  have hstep : Leakage.IsStep F (fun _ ↦ β) G :=
    ⟨fun _ _ _ _ ↦ trivial, fun s _ z _ ↦ hGn s z, fun _ z _ ↦ hGc z⟩
  have hskew : Leakage.IsFormalAdjoint F G fun s z ↦ -G s z := fun s _ _ y z _ _ ↦ by
    have h1 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hs s) (Q s y) (Q s z)
    change ⟪B s (Q s y), Q s z⟫_ℂ = ⟪Q s y, B s (Q s z)⟫_ℂ at h1
    have h2 : ∀ u v, ⟪P s u, v⟫_ℂ = ⟪u, Q s v⟫_ℂ := inner_drivenPhase_left ω s
    have h3 : ⟪y, P s (B s (Q s z))⟫_ℂ = ⟪Q s y, B s (Q s z)⟫_ℂ := by
      rw [← inner_conj_symm, h2, inner_conj_symm]
    change ⟪-G s y, z⟫_ℂ = ⟪y, G s z⟫_ℂ
    rw [hG, hG, inner_neg_left, inner_smul_left, inner_smul_right, h2, h1, h3, map_neg,
      Complex.conj_I]
    ring
  have hsum : ∀ t, Summable (Leakage.stepBound (fun _ : ℕ ↦ β) t) := fun t ↦
    Leakage.summable_stepBound (c := fun _ ↦ β) (fun _ ↦ hβ0)
      (tendsto_const_div_atTop_nhds_zero_nat β |>.comp (tendsto_add_atTop_nat 1) |>.congr
        fun n ↦ by simp) 0 t
  set χ := Leakage.dysonSum G x with hχ
  have hχc : Continuous χ := hstep.continuous_dysonSum (fun _ ↦ hβ0) trivial hsum
  have hsol := hstep.isWeakSolution_dysonSum (x := x) (fun _ ↦ hβ0) trivial hsum hskew
    fun _ z _ ↦ (hGc z).neg
  -- the source term, and the equation in the components
  set g : ℝ → ℓ²(κ, ℂ) := fun s ↦ P s (B s (Q s (χ s))) with hg
  have hQχ : Continuous fun s ↦ Q s (χ s) := continuous_drivenPhase_comp hω' hW' hχc
  have hgc : Continuous g := continuous_drivenPhase_comp hω hW (hBcomp hQχ)
  have hcomp : ∀ k t, χ t k =
      x k - Complex.I * ∫ s in (0 : ℝ)..t, (((0 : ℝ) : ℂ) * χ s k + g s k) := fun k t ↦ by
    classical
    have hsingle : ∀ v : ℓ²(κ, ℂ), ⟪lp.single 2 k (1 : ℂ), v⟫_ℂ = v k := fun v ↦ by
      rw [lp.inner_single_left]; simp
    have h1 := hsol.inner_eq 0 (lp.single 2 k (1 : ℂ)) trivial t
    rw [hsingle, hsingle] at h1
    rw [h1, sub_eq_add_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    change ⟪-G s (lp.single 2 k 1), χ s⟫_ℂ = _
    rw [hskew s 0 0 _ _ trivial trivial, hsingle, hG, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    simp [hg]
  refine ⟨fun t ↦ Q t (χ t), hQχ, fun k t ↦ ?_⟩
  have h2 := drivenPhase_apply_eq (ω := fun _ _ ↦ 0) (W := fun _ ↦ 0)
    (fun _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ by simp) hω' hW' hχc
    hgc.aestronglyMeasurable hgc.norm (fun _ ↦ le_rfl) hcomp k t
  refine h2.trans ?_
  congr 2
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change ((0 - -ω s k : ℝ) : ℂ) * Q s (χ s) k + Q s (P s (B s (Q s (χ s)))) k = _
  rw [zero_sub, neg_neg, hQ, hP, drivenPhase_neg_apply]

variable {M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **Time-independent Hamiltonians.** For the unitary group `U` generated by `D + A`, with `D`
diagonal and `A` bounded and symmetric, the curve `U(t) x` is the solution. -/
theorem IsGeneratedBy.isDrivenSolution {U : UnitaryFlow ℓ²(κ, ℂ)} {H A : Module.End ℂ M}
    {ω : κ → ℝ} {C : ℝ} (hU : IsGeneratedBy b U H)
    (hH : ∀ k, H (b k) = (ω k : ℂ) • b k + A (b k)) (hA : IsL2Bounded b A C)
    (hAs : ∀ x y, basisInner b (A x) y = basisInner b x (A y)) (x : ℓ²(κ, ℂ)) :
    IsDrivenSolution (fun _ ↦ ω) (fun _ ↦ extendL2 b A) x fun t ↦ U t x := by
  classical
  have hAs' := isSymmetric_extendL2 hA hAs
  refine ⟨U.continuous x, fun k t ↦ ?_⟩
  have hsingle : ∀ v : ℓ²(κ, ℂ), ⟪toL2 b (b k), v⟫_ℂ = v k := fun v ↦ by
    have h1 : toL2 b (b k) = lp.single (E := fun _ : κ ↦ ℂ) 2 k (1 : ℂ) := lp.ext (funext fun j ↦ by
      rw [toL2_apply, b.repr_self, lp.single_apply, Finsupp.single_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl)
    rw [h1, lp.inner_single_left]; simp
  -- the derivative of the component
  have hd : ∀ s, HasDerivAt (fun s ↦ U s x k)
      (-Complex.I * ((ω k : ℂ) * U s x k + extendL2 b A (U s x) k)) s := fun s ↦ by
    have h1 := (hasDerivAt_of_isGeneratedBy hU (b k) (-s)).scomp s (hasDerivAt_neg s)
    have h2 := h1.inner ℂ (hasDerivAt_const s x)
    have e : ∀ (s : ℝ) (y z : ℓ²(κ, ℂ)), ⟪U (-s) y, z⟫_ℂ = ⟪y, U s z⟫_ℂ := fun s y z ↦ by
      rw [U.inner_apply_left, neg_neg]
    refine (h2.congr_of_eventuallyEq (.of_forall fun u ↦ ?_)).congr_deriv ?_
    · change U u x k = ⟪U (-u) (toL2 b (b k)), x⟫_ℂ
      rw [e, hsingle]
    · have h3 : ⟪toL2 b (A (b k)), U s x⟫_ℂ = extendL2 b A (U s x) k := by
        rw [← extendL2_toL2 hA]
        exact (hAs' _ _).trans (hsingle _)
      rw [inner_zero_right, zero_add, neg_one_smul, inner_neg_left, e, inner_smul_left, hH, map_add,
        map_smul, inner_add_left, inner_smul_left, hsingle, h3, map_neg, Complex.conj_I,
        Complex.conj_ofReal]
      ring
  have hc : Continuous fun s ↦ -Complex.I * ((ω k : ℂ) * U s x k + extendL2 b A (U s x) k) := by
    have h1 : ∀ {z : ℝ → ℓ²(κ, ℂ)}, Continuous z → Continuous fun s ↦ z s k := fun hz ↦
      (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).continuous.comp hz
    exact continuous_const.mul ((continuous_const.mul (h1 (U.continuous x))).add
      (h1 ((extendL2 b A).continuous.comp (U.continuous x))))
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
    (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul, U.map_zero] at key
  rw [sub_eq_add_neg, ← neg_mul, key]
  ring

end Existence

end ManyBody

end
