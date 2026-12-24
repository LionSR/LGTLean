/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FluxTailDynamics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The unitary group of an unbounded diagonal operator

Let `f : X → ℝ` be a function of the configuration, unbounded in general. Multiplication by `f` is
an unbounded operator on `ℓ²(X)`; `LGT.UniformTrotter.IsMul f ψ φ` says that `ψ` lies in its
domain and `φ = f ψ`. Its unitary group is the multiplication by the phases `e^{-i s f(x)}`
(`LGT.UniformTrotter.phase`), a bounded operator that is exact on a computer with one phase gate
for each configuration.

* `LGT.UniformTrotter.hasDerivAt_phase_apply`: the product rule for `e^{-i s f} y(s)`, for `y(s)`
  in the domain of `f`.
* `LGT.UniformTrotter.IsMul.exp_apply`: if the bounded operator `B` has the bounded commutator
  `[f, B] = J`, and `J` commutes with `B`, then `f e^B = e^B (f + J)` on the domain of `f`. For
  `f` an electric flux and `B` a function of the angles this is the translation of the flux by the
  magnetic evolution, `E ↦ E + τ`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main definitions

* `LGT.UniformTrotter.IsMul` — `φ = f ψ` in `ℓ²(X)`.
* `LGT.UniformTrotter.phase` — the unitary operator `e^{-i s f}`.
-/

open scoped ENNReal ComplexConjugate lp
open Filter Topology

noncomputable section

namespace LGT

namespace UniformTrotter

open FluxTail

variable {X : Type*}

/-! ### Multiplication by an unbounded function -/

/-- **`φ = f ψ`**, for `ψ, φ ∈ ℓ²(X)`: `ψ` lies in the domain of the multiplication by `f`. -/
def IsMul (f : X → ℝ) (ψ φ : ℓ²(X, ℂ)) : Prop :=
  ∀ x, φ x = f x * ψ x

namespace IsMul

variable {f : X → ℝ} {ψ φ ψ' φ' : ℓ²(X, ℂ)}

theorem add (h : IsMul f ψ φ) (h' : IsMul f ψ' φ') : IsMul f (ψ + ψ') (φ + φ') := fun x ↦ by
  rw [lp.coeFn_add, lp.coeFn_add, Pi.add_apply, Pi.add_apply, h x, h' x]
  ring

theorem smul (c : ℂ) (h : IsMul f ψ φ) : IsMul f (c • ψ) (c • φ) := fun x ↦ by
  rw [lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, h x, smul_eq_mul, smul_eq_mul]
  ring

theorem zero (f : X → ℝ) : IsMul f 0 0 := fun x ↦ by simp

theorem sum {ι : Type*} (s : Finset ι) {ψ φ : ι → ℓ²(X, ℂ)} (h : ∀ i ∈ s, IsMul f (ψ i) (φ i)) :
    IsMul f (∑ i ∈ s, ψ i) (∑ i ∈ s, φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero f
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- The product `f ψ` is determined by `ψ`. -/
theorem unique (h : IsMul f ψ φ) (h' : IsMul f ψ φ') : φ = φ' :=
  lp.ext <| funext fun x ↦ (h x).trans (h' x).symm

/-- Multiplication by a constant multiple of `f`. -/
theorem const_mul (c : ℝ) (h : IsMul f ψ φ) : IsMul (fun x ↦ c * f x) ψ ((c : ℂ) • φ) :=
  fun x ↦ by
    rw [lp.coeFn_smul, Pi.smul_apply, h x, smul_eq_mul, Complex.ofReal_mul]
    ring

end IsMul

/-! ### A bounded operator with a central commutator -/

section Exp

variable {f : X → ℝ} {B J : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}

/-- `f Bⁿ = Bⁿ f + n Bⁿ⁻¹ J` for `[f, B] = J` commuting with `B`. -/
private theorem IsMul.pow_apply (hB : ∀ ψ φ, IsMul f ψ φ → IsMul f (B ψ) (B φ + J ψ))
    (hJ : Commute J B) {ψ φ : ℓ²(X, ℂ)} (h : IsMul f ψ φ) (n : ℕ) :
    IsMul f ((B ^ n) ψ) ((B ^ n) φ + (n : ℂ) • (B ^ (n - 1)) (J ψ)) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have h1 := hB _ _ ih
    have e1 : ∀ χ : ℓ²(X, ℂ), (B ^ (n + 1)) χ = B ((B ^ n) χ) := fun χ ↦ by
      rw [pow_succ']
      rfl
    have e2 : J ((B ^ n) ψ) = (B ^ n) (J ψ) :=
      congrArg (fun A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) ↦ A ψ) (hJ.pow_right n).eq
    have e3 : (n : ℂ) • B ((B ^ (n - 1)) (J ψ)) = (n : ℂ) • (B ^ n) (J ψ) := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, pow_succ']
        rfl
    rw [← e1, map_add, map_smul, ← e1, e2, e3, add_assoc] at h1
    rw [Nat.add_sub_cancel, Nat.cast_succ, add_smul, one_smul]
    exact h1

/-- **The translation of a diagonal operator by an exponential.** If `[f, B] = J` is bounded and
commutes with the bounded operator `B`, then `f e^B ψ = e^B (f ψ + J ψ)` for `ψ` in the domain
of `f`. -/
theorem IsMul.exp_apply (hB : ∀ ψ φ, IsMul f ψ φ → IsMul f (B ψ) (B φ + J ψ))
    (hJ : Commute J B) {ψ φ : ℓ²(X, ℂ)} (h : IsMul f ψ φ) :
    IsMul f (NormedSpace.exp B ψ) (NormedSpace.exp B (φ + J ψ)) := by
  intro x
  -- the exponential series at one configuration
  have hs : ∀ χ : ℓ²(X, ℂ),
      HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * ((B ^ n) χ : ℓ²(X, ℂ)) x)
        (NormedSpace.exp B χ x) := by
    intro χ
    have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) B
    have h2 := ((lp.evalCLM (E := fun _ : X ↦ ℂ) (p := 2) ℂ x).comp
      (ContinuousLinearMap.apply ℂ ℓ²(X, ℂ) χ)).hasSum h1
    exact h2
  have h1 := (hs ψ).mul_left (f x : ℂ)
  have h2 : HasSum
      (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹) * ((n : ℂ) * ((B ^ (n - 1)) (J ψ) : ℓ²(X, ℂ)) x))
      (NormedSpace.exp B (J ψ) x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, mul_zero, sub_zero]
    convert hs (J ψ) using 2 with n
    rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
    field_simp
  have h3 := (hs φ).add h2
  rw [map_add, lp.coeFn_add, Pi.add_apply]
  refine h3.unique ?_
  convert h1 using 2 with n
  have h4 := IsMul.pow_apply hB hJ h n x
  rw [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h4
  linear_combination ((n.factorial : ℂ)⁻¹) * h4

end Exp

/-! ### The phases -/

/-- **The unitary group of a diagonal operator**: `(e^{-i s f} ψ)(x) = e^{-i s f(x)} ψ(x)`. -/
def phase (f : X → ℝ) (s : ℝ) : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ) :=
  hopOp (fun x ↦ Complex.exp (((-(s * f x) : ℝ) : ℂ) * Complex.I)) (C := 1)
    (fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le) 1

variable {f : X → ℝ}

theorem phase_apply (f : X → ℝ) (s : ℝ) (ψ : ℓ²(X, ℂ)) (x : X) :
    phase f s ψ x = Complex.exp (((-(s * f x) : ℝ) : ℂ) * Complex.I) * ψ x :=
  rfl

@[simp]
theorem norm_phase_apply_apply (f : X → ℝ) (s : ℝ) (ψ : ℓ²(X, ℂ)) (x : X) :
    ‖phase f s ψ x‖ = ‖ψ x‖ := by
  rw [phase_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The phases preserve the norm. -/
@[simp]
theorem norm_phase_apply (f : X → ℝ) (s : ℝ) (ψ : ℓ²(X, ℂ)) : ‖phase f s ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← tsum_norm_sq, ← tsum_norm_sq]
  simp only [norm_phase_apply_apply]

theorem phase_phase (f : X → ℝ) (s t : ℝ) (ψ : ℓ²(X, ℂ)) :
    phase f s (phase f t ψ) = phase f (s + t) ψ := lp.ext <| funext fun x ↦ by
  rw [phase_apply, phase_apply, phase_apply, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

@[simp]
theorem phase_zero (f : X → ℝ) (ψ : ℓ²(X, ℂ)) : phase f 0 ψ = ψ := lp.ext <| funext fun x ↦ by
  simp [phase_apply]

theorem phase_const_mul (f : X → ℝ) (k s : ℝ) :
    phase (fun x ↦ k * f x) s = phase f (k * s) := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext <| funext fun x ↦ ?_
  rw [phase_apply, phase_apply]
  congr 3
  push_cast
  ring

/-- The phases commute with the multiplication by any function. -/
theorem IsMul.phase_apply {h : X → ℝ} {ψ φ : ℓ²(X, ℂ)} (H : IsMul h ψ φ) (f : X → ℝ) (s : ℝ) :
    IsMul h (phase f s ψ) (phase f s φ) := fun x ↦ by
  rw [UniformTrotter.phase_apply, UniformTrotter.phase_apply, H x]
  ring

/-- **Dominated convergence in `ℓ²(X)`.** -/
theorem tendsto_zero_of_dominated {ι : Type*} {l : Filter ι} {F : ι → ℓ²(X, ℂ)} {b : X → ℝ}
    (hb : Summable fun x ↦ b x ^ 2) (hF : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ b x)
    (hlim : ∀ x, Tendsto (fun i ↦ F i x) l (𝓝 0)) : Tendsto F l (𝓝 0) := by
  have h : Tendsto (fun i ↦ ∑' x, ‖F i x‖ ^ 2) l (𝓝 (∑' _ : X, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hb (fun x ↦ ?_) (hF.mono fun i hi x ↦ ?_)
    · simpa using ((hlim x).norm.pow 2)
    · rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hi x) 2
  rw [tsum_zero] at h
  simp only [tsum_norm_sq] at h
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h2

private theorem norm_phase_sub_le (a s t : ℝ) :
    ‖Complex.exp (((-(s * a) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(t * a) : ℝ) : ℂ) * Complex.I)‖ ≤ |s - t| * |a| := by
  have h : Complex.exp (((-(s * a) : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((-(t * a) : ℝ) : ℂ) * Complex.I) *
        Complex.exp (Complex.I * ((-((s - t) * a) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h, ← mul_sub_one, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, ← abs_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_neg]

/-- The unitary group is strongly continuous. -/
theorem tendsto_phase_apply (f : X → ℝ) (ψ : ℓ²(X, ℂ)) (s₀ : ℝ) :
    Tendsto (fun s ↦ phase f s ψ) (𝓝 s₀) (𝓝 (phase f s₀ ψ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  refine tendsto_zero_of_dominated (b := fun x ↦ 2 * ‖ψ x‖) ?_ (Eventually.of_forall fun s x ↦ ?_)
    fun x ↦ ?_
  · simpa only [mul_pow] using (summable_norm_sq ψ).mul_left (2 ^ 2)
  · rw [lp.coeFn_sub, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_phase_apply_apply, norm_phase_apply_apply, two_mul]
  · have hc : Continuous fun s : ℝ ↦ phase f s ψ x - phase f s₀ ψ x := by
      simp only [phase_apply]
      fun_prop
    simpa using hc.tendsto s₀

/-- **The unitary group is differentiable on the domain**: `d/ds e^{-i s f} ψ = -i e^{-i s f} f ψ`
in `ℓ²(X)`. -/
theorem hasDerivAt_phase {ψ φ : ℓ²(X, ℂ)} (h : IsMul f ψ φ) (s₀ : ℝ) :
    HasDerivAt (fun s ↦ phase f s ψ) (-Complex.I • phase f s₀ φ) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope, ← tendsto_sub_nhds_zero_iff]
  have hval : ∀ s x, (slope (fun s ↦ phase f s ψ) s₀ s - -Complex.I • phase f s₀ φ) x =
      slope (fun s : ℝ ↦ phase f s ψ x) s₀ s - -Complex.I * phase f s₀ φ x := fun s x ↦ by
    simp only [slope, vsub_eq_sub]
    rfl
  refine tendsto_zero_of_dominated (b := fun x ↦ 2 * ‖φ x‖) ?_ ?_ fun x ↦ ?_
  · simpa only [mul_pow] using (summable_norm_sq φ).mul_left (2 ^ 2)
  · refine eventually_nhdsWithin_of_forall fun s hs x ↦ ?_
    have hs' : 0 < |s - s₀| := abs_pos.2 (sub_ne_zero.2 hs)
    rw [hval]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, norm_phase_apply_apply, two_mul]
    refine add_le_add ?_ le_rfl
    rw [slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_le_iff₀ hs', phase_apply,
      phase_apply, ← sub_mul, norm_mul, h x, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (norm_phase_sub_le _ _ _) (norm_nonneg _)
  · simp only [hval]
    have hd : HasDerivAt (fun s : ℝ ↦ phase f s ψ x) (-Complex.I * phase f s₀ φ x) s₀ := by
      simp only [phase_apply]
      have h1 : HasDerivAt (fun s : ℝ ↦ ((-(s * f x) : ℝ) : ℂ) * Complex.I)
          (((-(1 * f x) : ℝ) : ℂ) * Complex.I) s₀ :=
        (((hasDerivAt_id s₀).mul_const (f x)).neg.ofReal_comp).mul_const Complex.I
      refine (h1.cexp.mul_const (ψ x)).congr_deriv ?_
      rw [h x]
      push_cast
      ring
    rw [hasDerivAt_iff_tendsto_slope] at hd
    simpa using hd.sub_const (-Complex.I * phase f s₀ φ x)

/-- **The product rule**: for `y` differentiable with `y(s₀)` in the domain of `f`,
`d/ds (e^{-i k s f} y(s)) = e^{-i k s f} (y' - i k f y)`. -/
theorem hasDerivAt_phase_apply {y : ℝ → ℓ²(X, ℂ)} {y' φ : ℓ²(X, ℂ)} {s₀ : ℝ} (k : ℝ)
    (hy : HasDerivAt y y' s₀) (h : IsMul f (y s₀) φ) :
    HasDerivAt (fun s ↦ phase f (k * s) (y s))
      (phase f (k * s₀) (y' - (Complex.I * k) • φ)) s₀ := by
  have key : ∀ {F : X → ℝ} {φ : ℓ²(X, ℂ)}, IsMul F (y s₀) φ →
      HasDerivAt (fun s ↦ phase F s (y s)) (phase F s₀ (y' - Complex.I • φ)) s₀ := by
    intro F φ h
    have h1 : HasDerivAt (fun s ↦ phase F s (y s - y s₀)) (phase F s₀ y') s₀ := by
      rw [hasDerivAt_iff_tendsto_slope] at hy ⊢
      have hs : slope (fun s ↦ phase F s (y s - y s₀)) s₀ = fun s ↦ phase F s (slope y s₀ s) := by
        funext s
        rw [slope_def_module, slope_def_module, sub_self, map_zero, sub_zero]
        exact ((phase F s).restrictScalars ℝ).map_smul _ _ |>.symm
      rw [hs, tendsto_iff_norm_sub_tendsto_zero]
      have h2 := (tendsto_iff_norm_sub_tendsto_zero.1 hy).add
        (tendsto_iff_norm_sub_tendsto_zero.1
          ((tendsto_phase_apply F y' s₀).mono_left (nhdsWithin_le_nhds (s := {s₀}ᶜ))))
      rw [add_zero] at h2
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) h2
      calc ‖phase F s (slope y s₀ s) - phase F s₀ y'‖
          = ‖phase F s (slope y s₀ s - y') + (phase F s y' - phase F s₀ y')‖ := by
            rw [map_sub]
            congr 1
            abel
        _ ≤ _ := (norm_add_le _ _).trans (by rw [norm_phase_apply])
    refine ((h1.add (hasDerivAt_phase h s₀)).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ ?_)
    · rw [map_sub, map_smul, neg_smul, sub_eq_add_neg]
    · simp only [Pi.add_apply, map_sub, sub_add_cancel]
  have := key (h.const_mul k)
  simp only [phase_const_mul] at this
  rwa [smul_smul] at this

end UniformTrotter

end LGT
