/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AveragedGenerator
import LGTLean.Net.CommutantPropagation
import LGTLean.Net.ProductFormula.InterlacedSteps
import LGTLean.Net.ProductFormula.OnSiteObservable
import LGTLean.Net.ProductFormula.StepObservable

/-!
# Product formulas for time-dependent Hamiltonians

Let `H(s) = ∑_a h_a(s)`, `0 ≤ s ≤ t`, be a finite sum of bounded self-adjoint terms with any
dependence on the time, and let `U` be its evolution. In the step `n < N` of length `τ = t/N` the
quantum computer applies a product formula `𝒮` of order `p ≥ 1` for the constant Hamiltonian
`∑_a Y_{n,a}`. The best choice of `Y_{n,a}` is the mean of `h_a` over the step, but the value at the
beginning or in the middle of the step is allowed as well, and so are errors of the controls: the
bounds contain the distance `δ` of `Y_{n,a}` from the mean. With `S = 𝒮_{N-1}(τ) ⋯ 𝒮_0(τ)`,

* `‖S - U(t)‖ ≤ E(2g) ∑_a c_a` (`ProductFormula.norm_drivenFormula_sub_le`),
* `‖S* O S - U(t)* O U(t)‖ ≤ 2 E(4M/η) ‖O‖ ∑_a e^{η n_a} c_a min(1, e^{2J(t + ‖a‖₁t/N)} w_a)`
  (`ProductFormula.norm_heisenberg_drivenFormula_sub_le`), where the sum is the strength of the
  terms in the light cone of the observable `O` and does not depend on the volume,

where `‖h_a(s)‖ ≤ c_a`, and with one number `E` (`ProductFormula.drivenError`),

`E(A) = γ^{p+1}/(p+1) p! A^p t^{p+1}/N^p + A (ω t²/(6N) + L t³/(12N²)) + δ t`.

**The three terms.** The first is the error of the formula for time-independent terms, with the same
constant. The second is the error of the replacement of `h_a` by its mean. It contains only
commutators of terms, by `ManyBody.norm_evolution_sub_le_of_primitive`, and the change of a term
within one step, `‖h_a(s) - h_a(s')‖ ≤ c_a (ω + L|s - s'|)`:

* for terms with Lipschitz constant `L c_a`, `ω = 0`, it is of the second order in `1/N`;
* for terms that are only measurable, with jumps at any times, `ω = 2` and `L = 0`: first order;
* for terms that are constant in the interior of every step `ω = L = 0`, and with these values as
  `Y_{n,a}` also `δ = 0`: this case contains the time-independent Hamiltonians, and nothing is added
  to their error.

The third is zero for the means. For the values at the beginning, in the middle, and in the middle
of terms with a Lipschitz derivative it is `L t²/(2N)`, `L t²/(4N)` and `L' t³/(24N²)`, by
`ManyBody.norm_sub_stepMean_le`, `ManyBody.norm_midpoint_sub_stepMean_le` and
`ManyBody.norm_midpoint_sub_stepMean_le_of_deriv`.

**Limits.** For `p ≥ 3` the second term limits the order of the bound to `2`: a constant generator
in every step takes no account of the commutators of the terms at different times. The Hamiltonian
is averaged over a whole step also for the second-order formula, whose two half steps use the same
mean. The third term contains the norms of the terms. For terms that are not bounded, such as the
electric energy `g(s)² E²`, the mean of the coefficient avoids it, and any other value of the
coefficient would need moments of the energy.

`U` is the solution of the integral equation for a bounded measurable generator
(`ManyBody.IsEvolution`), which exists and is unique. Only the values of the terms on `[0, t]`
matter, so that terms defined there can be extended by any constants; negative times are treated by
reversing the terms.

These statements mention no gauge theory and belong in QICLean. They are not taken from a source.
-/

open MeasureTheory NormedSpace Set Finset ManyBody AffineMap
open scoped Nat

namespace ProductFormula

/-! ### The formula and the error -/

/-- The product formula of the list `l` for the Hamiltonians `∑_k H_{n,k}`, applied in the steps
`n < N` of length `τ`: `𝒮_{N-1}(τ) ⋯ 𝒮_0(τ)`. -/
noncomputable def drivenFormula {𝔸 κ : Type*} [CStarAlgebra 𝔸] (H : ℕ → κ → 𝔸) (l : List (ℝ × κ))
    (τ : ℝ) (N : ℕ) : 𝔸 :=
  stepProd (fun n ↦ productFormula (fun k ↦ (-Complex.I) • H n k) l τ) N

theorem drivenFormula_const {𝔸 κ : Type*} [CStarAlgebra 𝔸] (H : κ → 𝔸) (l : List (ℝ × κ)) (τ : ℝ)
    (N : ℕ) : drivenFormula (fun _ ↦ H) l τ N =
      productFormula (fun k ↦ (-Complex.I) • H k) l τ ^ N := stepProd_const _ N

/-- The error, per unit of the strength of the terms, of `N` steps of a formula of order `p` with
the weight `γ` for a time-dependent Hamiltonian:
`γ^{p+1}/(p+1) p! A^p t^{p+1}/N^p + A (ω t²/(6N) + L t³/(12N²)) + δ t`. -/
noncomputable def drivenError (γ : ℝ) (p : ℕ) (A ω L δ t : ℝ) (N : ℕ) : ℝ :=
  γ ^ (p + 1) / (p + 1) * p ! * A ^ p * (t ^ (p + 1) / N ^ p) +
    A * (ω * t ^ 2 / (6 * N) + L * t ^ 3 / (12 * N ^ 2)) + δ * t

/-- The error of a time-independent Hamiltonian. -/
theorem drivenError_const (γ : ℝ) (p : ℕ) (A t : ℝ) (N : ℕ) :
    drivenError γ p A 0 0 0 t N = γ ^ (p + 1) / (p + 1) * p ! * A ^ p * (t ^ (p + 1) / N ^ p) := by
  simp [drivenError]

theorem drivenError_nonneg {γ A ω L δ t : ℝ} (hγ : 0 ≤ γ) (hA : 0 ≤ A) (hω : 0 ≤ ω) (hL : 0 ≤ L)
    (hδ : 0 ≤ δ) (ht : 0 ≤ t) (p N : ℕ) : 0 ≤ drivenError γ p A ω L δ t N := by
  rw [drivenError]
  positivity

private theorem mul_drivenError_one (γ : ℝ) (p : ℕ) (A ω L δ t : ℝ) {N : ℕ} (hN : 0 < N) :
    N * drivenError γ p A ω L δ (t / N) 1 = drivenError γ p A ω L δ t N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  simp only [drivenError, div_pow, pow_succ (N : ℝ), Nat.cast_one, one_pow]
  field_simp

private theorem norm_productFormula_le_one {𝔸 κ : Type*} [CStarAlgebra 𝔸] {H : κ → 𝔸}
    (hH : ∀ k, IsSelfAdjoint (H k)) (l : List (ℝ × κ)) (τ : ℝ) :
    ‖productFormula (fun k ↦ (-Complex.I) • H k) l τ‖ ≤ 1 := by
  have h1 := norm_expProd_le (expGrowth_neg_I_smul (IsSelfAdjoint.zero 𝔸)).norm_one_le
    (expGrowth_exponents (fun k ↦ expGrowth_neg_I_smul (hH k)) l) τ
  simp only [List.map_const', List.sum_replicate, smul_zero, mul_zero, Real.exp_zero] at h1
  exact h1

/-- The order does not change if the time is reversed. -/
private theorem isOrder_neg {𝔸 κ : Type*} [CStarAlgebra 𝔸] {A : κ → 𝔸} {l : List (ℝ × κ)} {H : 𝔸}
    {p : ℕ} (h : IsOrder (productFormula A l) H p) :
    IsOrder (productFormula (fun k ↦ -A k) l) (-H) p := by
  have h1 := h.comp_tendsto (show Filter.Tendsto (fun s : ℝ ↦ -s) (nhds 0) (nhds 0) by
    simpa using (continuous_neg (G := ℝ)).tendsto 0)
  refine (h1.trans (Asymptotics.IsBigO.of_bound 1 (.of_forall fun s ↦ ?_))).congr_left fun s ↦ ?_
  · simp
  · simp only [Function.comp_apply, productFormula_neg_time, neg_smul, smul_neg]

/-! ### The terms -/

section Terms

variable {𝔸 T : Type*} [CStarAlgebra 𝔸]

/-- **Time-dependent terms and their approximation in the steps.** The terms `h_a(s)` and the terms
`Y_{n,a}` of the constant Hamiltonian in the step `n` are self-adjoint with the norm at most `c_a`;
`h_a` is measurable and changes at most by `c_a (ω + L|s - s'|)` in the interior of a step of length
`τ`; and
`Y_{n,a}` differs from the mean of `h_a` over the step at most by `c_a δ`. -/
structure SampledTerms (c : T → ℝ) (h : T → ℝ → 𝔸) (Y : ℕ → T → 𝔸) (τ ω L δ : ℝ) (N : ℕ) :
    Prop where
  nonneg_osc : 0 ≤ ω
  nonneg_lip : 0 ≤ L
  nonneg_step : 0 ≤ δ
  measurable : ∀ a, AEStronglyMeasurable (h a) volume
  isSelfAdjoint : ∀ a s, IsSelfAdjoint (h a s)
  norm_le : ∀ a s, ‖h a s‖ ≤ c a
  isSelfAdjoint_step : ∀ n a, IsSelfAdjoint (Y n a)
  norm_step_le : ∀ n a, ‖Y n a‖ ≤ c a
  norm_sub_le : ∀ n < N, ∀ a, ∀ s ∈ Ioo 0 τ, ∀ s' ∈ Ioo 0 τ,
    ‖h a (n * τ + s) - h a (n * τ + s')‖ ≤ c a * (ω + L * |s - s'|)
  norm_sub_mean_le : ∀ n < N, ∀ a, ‖Y n a - stepMean (h a) τ n‖ ≤ c a * δ

namespace SampledTerms

variable {c : T → ℝ} {h : T → ℝ → 𝔸} {Y : ℕ → T → 𝔸} {τ ω L δ : ℝ} {N : ℕ}

/-- Time-independent terms. -/
theorem const {h : T → 𝔸} (hh : ∀ a, IsSelfAdjoint (h a)) (hc : ∀ a, ‖h a‖ ≤ c a) (hτ : τ ≠ 0)
    (N : ℕ) : SampledTerms c (fun a _ ↦ h a) (fun _ ↦ h) τ 0 0 0 N where
  nonneg_osc := le_rfl
  nonneg_lip := le_rfl
  nonneg_step := le_rfl
  measurable _ := aestronglyMeasurable_const
  isSelfAdjoint a _ := hh a
  norm_le a _ := hc a
  isSelfAdjoint_step _ := hh
  norm_step_le _ := hc
  norm_sub_le _ _ _ _ _ _ _ := by simp
  norm_sub_mean_le _ _ _ := by simp [stepMean_const _ hτ]

/-- The terms with their means over the steps. -/
theorem stepMean {h : T → ℝ → 𝔸} (hω : 0 ≤ ω) (hL0 : 0 ≤ L)
    (hm : ∀ a, AEStronglyMeasurable (h a) volume)
    (hs : ∀ a s, IsSelfAdjoint (h a s)) (hc : ∀ a s, ‖h a s‖ ≤ c a) (hτ : 0 < τ)
    (hL : ∀ n < N, ∀ a, ∀ s ∈ Ioo 0 τ, ∀ s' ∈ Ioo 0 τ,
      ‖h a (n * τ + s) - h a (n * τ + s')‖ ≤ c a * (ω + L * |s - s'|)) :
    SampledTerms c h (fun n a ↦ ManyBody.stepMean (h a) τ n) τ ω L 0 N := by
  have hW : ∀ n a, ManyBody.stepMean (h a) τ n ∈ {X : 𝔸 | IsSelfAdjoint X} ∩ {X | ‖X‖ ≤ c a} :=
    fun n a ↦ by
      have h1 : Convex ℝ {X : 𝔸 | IsSelfAdjoint X} := fun X hX X' hX' u v _ _ _ ↦
        ((IsSelfAdjoint.all u).smul hX).add ((IsSelfAdjoint.all v).smul hX')
      have h2 : Convex ℝ {X : 𝔸 | ‖X‖ ≤ c a} := by
        simpa [Metric.closedBall, dist_eq_norm] using convex_closedBall (0 : 𝔸) (c a)
      exact stepMean_mem (h1.inter h2)
        ((isClosed_eq continuous_star continuous_id).inter (isClosed_le continuous_norm
          continuous_const)) (intervalIntegrable_of_norm_le (hm a) continuous_const (hc a))
        (fun s ↦ ⟨hs a s, hc a s⟩) hτ n
  exact ⟨hω, hL0, le_rfl, hm, hs, hc, fun n a ↦ (hW n a).1, fun n a ↦ (hW n a).2, hL,
    fun _ _ _ ↦ by simp⟩

variable (hY : SampledTerms c h Y τ ω L δ N)
include hY

theorem nonneg (a : T) : 0 ≤ c a := (norm_nonneg _).trans (hY.norm_le a 0)

theorem intervalIntegrable (a : T) (x y : ℝ) : IntervalIntegrable (h a) volume x y :=
  intervalIntegrable_of_norm_le (hY.measurable a) continuous_const (hY.norm_le a) x y

/-- The means, and the time-dependent terms, belong to a closed convex set. -/
private theorem stepMean_mem' (hτ : 0 < τ) {W : Submodule ℂ 𝔸} (hW : IsClosed (W : Set 𝔸)) {a : T}
    (hh : ∀ s, h a s ∈ W) (n : ℕ) :
    IsSelfAdjoint (ManyBody.stepMean (h a) τ n) ∧ ‖ManyBody.stepMean (h a) τ n‖ ≤ c a ∧
      ManyBody.stepMean (h a) τ n ∈ W := by
  have h1 : SampledTerms c h (fun n a ↦ ManyBody.stepMean (h a) τ n) τ 2 0 0 0 :=
    .stepMean zero_le_two le_rfl hY.measurable hY.isSelfAdjoint hY.norm_le hτ fun n hn ↦
      absurd hn (Nat.not_lt_zero n)
  refine ⟨h1.isSelfAdjoint_step n a, h1.norm_step_le n a, stepMean_mem (W := (W : Set 𝔸))
    (W.restrictScalars ℝ).convex hW (hY.intervalIntegrable a) hh hτ n⟩

omit hY in
/-- **The values at the beginning of the steps**, `Y_{n,a} = h_a(nτ)`, with `δ = ω + Lτ/2`. -/
theorem start {h : T → ℝ → 𝔸} (hω : 0 ≤ ω) (hL0 : 0 ≤ L)
    (hm : ∀ a, AEStronglyMeasurable (h a) volume) (hs : ∀ a s, IsSelfAdjoint (h a s))
    (hc : ∀ a s, ‖h a s‖ ≤ c a) (hτ : 0 < τ)
    (hL : ∀ n < N, ∀ a, ∀ s ∈ Ico 0 τ, ∀ s' ∈ Ico 0 τ,
      ‖h a (n * τ + s) - h a (n * τ + s')‖ ≤ c a * (ω + L * |s - s'|)) :
    SampledTerms c h (fun n a ↦ h a (n * τ)) τ ω L (ω + L * τ / 2) N where
  __ := SampledTerms.stepMean hω hL0 hm hs hc hτ fun n hn a s hs s' hs' ↦
    hL n hn a s ⟨hs.1.le, hs.2⟩ s' ⟨hs'.1.le, hs'.2⟩
  nonneg_step := by positivity
  isSelfAdjoint_step n a := hs a _
  norm_step_le n a := hc a _
  norm_sub_mean_le n hn a := by
    refine (norm_sub_stepMean_le (ω := c a * ω) (L := c a * L)
      (intervalIntegrable_of_norm_le (hm a) continuous_const (hc a)) hτ n fun s hs ↦ ?_).trans_eq
        (by ring)
    have h1 := hL n hn a 0 ⟨le_rfl, hτ⟩ s ⟨hs.1.le, hs.2⟩
    rw [add_zero, zero_sub, abs_neg, abs_of_pos hs.1] at h1
    exact h1.trans_eq (by ring)

omit hY in
/-- **The values in the middle of the steps**, `Y_{n,a} = h_a(nτ + τ/2)`, with `δ = ω + Lτ/4`. -/
theorem midpoint {h : T → ℝ → 𝔸} (hω : 0 ≤ ω) (hL0 : 0 ≤ L)
    (hm : ∀ a, AEStronglyMeasurable (h a) volume) (hs : ∀ a s, IsSelfAdjoint (h a s))
    (hc : ∀ a s, ‖h a s‖ ≤ c a) (hτ : 0 < τ)
    (hL : ∀ n < N, ∀ a, ∀ s ∈ Ioo 0 τ, ∀ s' ∈ Ioo 0 τ,
      ‖h a (n * τ + s) - h a (n * τ + s')‖ ≤ c a * (ω + L * |s - s'|)) :
    SampledTerms c h (fun n a ↦ h a (n * τ + τ / 2)) τ ω L (ω + L * τ / 4) N where
  __ := SampledTerms.stepMean hω hL0 hm hs hc hτ hL
  nonneg_step := by positivity
  isSelfAdjoint_step n a := hs a _
  norm_step_le n a := hc a _
  norm_sub_mean_le n hn a := by
    refine (norm_midpoint_sub_stepMean_le (ω := c a * ω) (L := c a * L)
      (intervalIntegrable_of_norm_le (hm a) continuous_const (hc a)) hτ n fun s hs ↦ ?_).trans_eq
        (by ring)
    have h1 := hL n hn a (τ / 2) ⟨by positivity, by linarith⟩ s hs
    rw [abs_sub_comm] at h1
    exact h1.trans_eq (by ring)

/-- Some of the terms. -/
theorem comp {T' : Type*} (e : T' → T) :
    SampledTerms (fun a ↦ c (e a)) (fun a ↦ h (e a)) (fun n a ↦ Y n (e a)) τ ω L δ N where
  nonneg_osc := hY.nonneg_osc
  nonneg_lip := hY.nonneg_lip
  nonneg_step := hY.nonneg_step
  measurable a := hY.measurable (e a)
  isSelfAdjoint a := hY.isSelfAdjoint (e a)
  norm_le a := hY.norm_le (e a)
  isSelfAdjoint_step n a := hY.isSelfAdjoint_step n (e a)
  norm_step_le n a := hY.norm_step_le n (e a)
  norm_sub_le n hn a := hY.norm_sub_le n hn (e a)
  norm_sub_mean_le n hn a := hY.norm_sub_mean_le n hn (e a)

/-- The reversed terms `-h_a(Nτ - s)`, which generate the backward evolution. -/
theorem reverse :
    SampledTerms c (fun a s ↦ -h a (N * τ - s)) (fun n a ↦ -Y (N - 1 - n) a) τ ω L δ N where
  nonneg_osc := hY.nonneg_osc
  nonneg_lip := hY.nonneg_lip
  nonneg_step := hY.nonneg_step
  measurable a := by
    have h1 := aestronglyMeasurable_comp_affine (hY.measurable a) (N * τ) (-1)
    simp only [neg_one_mul, ← sub_eq_add_neg] at h1
    exact h1.neg
  isSelfAdjoint a s := (hY.isSelfAdjoint a _).neg
  norm_le a s := (norm_neg _).trans_le (hY.norm_le a _)
  isSelfAdjoint_step n a := (hY.isSelfAdjoint_step _ a).neg
  norm_step_le n a := (norm_neg _).trans_le (hY.norm_step_le _ a)
  norm_sub_le n hn a s hs s' hs' := by
    have h1 := hY.norm_sub_le (N - 1 - n) (by omega) a (τ - s) ⟨by linarith [hs.2],
      by linarith [hs.1]⟩ (τ - s') ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
    have h2 : ((N - 1 - n : ℕ) : ℝ) = N - 1 - n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    rw [h2, sub_sub_sub_cancel_left, abs_sub_comm] at h1
    rw [neg_sub_neg, norm_sub_rev]
    convert h1 using 4 <;> ring
  norm_sub_mean_le n hn a := by
    have h1 := hY.norm_sub_mean_le (N - 1 - n) (by omega) a
    have h2 : ((N - 1 - n : ℕ) : ℝ) = N - 1 - n := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have h3 : ManyBody.stepMean (fun s ↦ -h a (N * τ - s)) τ n =
        -ManyBody.stepMean (h a) τ (N - 1 - n) := by
      rw [ManyBody.stepMean, ManyBody.stepMean, intervalIntegral.integral_neg, smul_neg, h2]
      have h4 := intervalIntegral.integral_comp_sub_left (a := 0) (b := τ)
        (fun s ↦ h a ((N - 1 - n) * τ + s)) τ
      rw [sub_self, sub_zero] at h4
      rw [← h4]
      refine congrArg _ (congrArg _ (intervalIntegral.integral_congr fun s _ ↦ congrArg (h a) ?_))
      ring
    rw [h3, neg_sub_neg, norm_sub_rev]
    exact h1

end SampledTerms

end Terms

/-! ### One step -/

section Step

variable {𝔸 T κ : Type*} [CStarAlgebra 𝔸] [Fintype T] {c : T → ℝ} {h : T → ℝ → 𝔸}
  {Y : ℕ → T → 𝔸} {τ ω L δ : ℝ} {N : ℕ} {W : T → Submodule ℂ 𝔸} {r : T → T → Prop} [DecidableRel r]

/-- The integral of the bound of the primitive over a step. -/
private theorem integral_primitive_bound (hτ : 0 < τ) :
    ∫ s in (0 : ℝ)..τ, (ω / τ + L / 2) * (s * (τ - s)) = ω * τ ^ 2 / 6 + L * τ ^ 3 / 12 := by
  have h1 : ∀ s, HasDerivAt (fun s : ℝ ↦ (ω / τ + L / 2) * (τ * s ^ 2 / 2 - s ^ 3 / 3))
      ((ω / τ + L / 2) * (s * (τ - s))) s := fun s ↦ by
    refine ((((hasDerivAt_pow 2 s).const_mul τ).div_const 2).sub
      ((hasDerivAt_pow 3 s).div_const 3)).const_mul _ |>.congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ h1 s)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  field_simp
  ring

/-- The terms related to a term, with a symmetric relation: `∑_{a, b : r a b} c_b x_a ≤ …`, once
with the roles exchanged. -/
private theorem sum_related_mul_add_le {x y g : T → ℝ} (hr : ∀ a b, r a b → r b a)
    (hy : ∀ a, 0 ≤ y a) (hg : ∀ a, ∑ b with r a b, x b ≤ g a) :
    ∑ a, ∑ b with r a b, (x b * y a + y b * x a) ≤ 2 * ∑ a, g a * y a := by
  have h1 : ∑ a, ∑ b with r a b, x b * y a ≤ ∑ a, g a * y a := sum_le_sum fun a _ ↦ by
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hg a) (hy a)
  have h2 : ∑ a, ∑ b with r a b, y b * x a = ∑ a, ∑ b with r a b, x b * y a := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    by_cases hab : r a b
    · rw [ite_eq_left hab, ite_eq_left (hr a b hab), mul_comm]
    · rw [ite_eq_right hab, ite_eq_right fun h ↦ hab (hr b a h)]
  simp only [sum_add_distrib]
  rw [h2]
  linarith

/-- The commutator of two sums is the sum over the related pairs. -/
private theorem lie_sum_sum_eq (hcomm : ∀ a b, ¬r a b → ∀ X ∈ W a, ∀ X' ∈ W b, Commute X X')
    {K G : T → 𝔸} (hK : ∀ a, K a ∈ W a) (hG : ∀ a, G a ∈ W a) :
    ⁅∑ a, K a, ∑ b, G b⁆ = ∑ a, ∑ b with r a b, ⁅K a, G b⁆ := by
  have h1 : ⁅∑ a, K a, ∑ b, G b⁆ = ∑ a, ∑ b, ⁅K a, G b⁆ := by
    simp only [Ring.lie_def, sum_mul, mul_sum, sum_sub_distrib]
    congr 1
    exact sum_comm
  rw [h1]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_filter]
  refine sum_congr rfl fun b _ ↦ ?_
  split_ifs with hab
  · rfl
  · exact (hcomm a b hab _ (hK a) _ (hG b)).lie_eq

/-- The data of one step: the means of the terms, the shifted terms, and the primitive of their
difference. -/
private structure StepData (c : T → ℝ) (h : T → ℝ → 𝔸) (W : T → Submodule ℂ 𝔸) (τ ω L : ℝ)
    (n : ℕ) : Prop where
  mem_mean : ∀ a, ManyBody.stepMean (h a) τ n ∈ W a
  sa_mean : ∀ a, IsSelfAdjoint (ManyBody.stepMean (h a) τ n)
  norm_mean : ∀ a, ‖ManyBody.stepMean (h a) τ n‖ ≤ c a
  meas : ∀ a, AEStronglyMeasurable (fun s ↦ h a (n * τ + s)) volume
  mem_primitive : ∀ a s, (∫ u in (0 : ℝ)..s,
    (h a (n * τ + u) - ManyBody.stepMean (h a) τ n)) ∈ W a
  norm_primitive : ∀ a, ∀ s ∈ Ioc 0 τ, ‖∫ u in (0 : ℝ)..s,
    (h a (n * τ + u) - ManyBody.stepMean (h a) τ n)‖ ≤ c a * ((ω / τ + L / 2) * (s * (τ - s)))
  sum_primitive : ∀ s, ∫ u in (0 : ℝ)..s, (∑ a, h a (n * τ + u) -
    ∑ a, ManyBody.stepMean (h a) τ n) = ∑ a, ∫ u in (0 : ℝ)..s,
      (h a (n * τ + u) - ManyBody.stepMean (h a) τ n)
  primitive_eq_zero : ∫ u in (0 : ℝ)..τ, (∑ a, h a (n * τ + u) -
    ∑ a, ManyBody.stepMean (h a) τ n) = 0

private theorem SampledTerms.stepData (hY : SampledTerms c h Y τ ω L δ N) (hτ : 0 < τ)
    (hW : ∀ a, IsClosed (W a : Set 𝔸)) (hh : ∀ a s, h a s ∈ W a) {n : ℕ} (hn : n < N) :
    StepData c h W τ ω L n := by
  have h1 := fun a ↦ hY.stepMean_mem' hτ (hW a) (hh a) n
  have hi : ∀ a x y, IntervalIntegrable (fun s ↦ h a (n * τ + s)) volume x y := fun a x y ↦ by
    simpa using (hY.intervalIntegrable a (n * τ + x) (n * τ + y)).comp_add_left (n * τ)
  have hi' : ∀ a x y, IntervalIntegrable
      (fun s ↦ h a (n * τ + s) - ManyBody.stepMean (h a) τ n) volume x y := fun a x y ↦
    (hi a x y).sub intervalIntegrable_const
  have hs : ∀ s, ∫ u in (0 : ℝ)..s, (∑ a, h a (n * τ + u) -
      ∑ a, ManyBody.stepMean (h a) τ n) = ∑ a, ∫ u in (0 : ℝ)..s,
        (h a (n * τ + u) - ManyBody.stepMean (h a) τ n) := fun s ↦ by
    simp only [← sum_sub_distrib]
    exact intervalIntegral.integral_finsetSum fun a _ ↦ hi' a 0 s
  refine ⟨fun a ↦ (h1 a).2.2, fun a ↦ (h1 a).1, fun a ↦ (h1 a).2.1, fun a ↦ ?_, fun a s ↦
    intervalIntegral_mem (hW a) (fun u ↦ sub_mem (hh a _) (h1 a).2.2) 0 s, fun a s hs' ↦ ?_, hs, ?_⟩
  · simpa using aestronglyMeasurable_comp_affine (hY.measurable a) (n * τ) 1
  · refine (norm_integral_sub_mean_le (hi a) (ω := c a * ω) (L := c a * L) hτ (fun s hs s' hs' ↦
      (hY.norm_sub_le n hn a s hs s' hs').trans_eq (by ring)) ⟨hs'.1.le, hs'.2⟩).trans_eq ?_
    ring
  · rw [hs]
    refine sum_eq_zero fun a _ ↦ ?_
    rw [intervalIntegral.integral_sub (hi a _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, ManyBody.stepMean, sub_zero, smul_smul,
      mul_inv_cancel₀ hτ.ne', one_smul, sub_self]

private theorem lineMap_sum (f g : T → 𝔸) (x : ℝ) :
    lineMap (∑ a, f a) (∑ a, g a) x = ∑ a, lineMap (f a) (g a) x := by
  simp only [lineMap_apply_module, smul_sum, sum_add_distrib]

private theorem lineMap_mem {W : Submodule ℂ 𝔸} {X X' : 𝔸} (hX : X ∈ W) (hX' : X' ∈ W) (x : ℝ) :
    lineMap X X' x ∈ W := by
  rw [lineMap_apply_module]
  exact add_mem (W.smul_of_tower_mem _ hX) (W.smul_of_tower_mem _ hX')

private theorem norm_lineMap_le {X X' : 𝔸} {C : ℝ} (hX : ‖X‖ ≤ C) (hX' : ‖X'‖ ≤ C) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : ‖lineMap X X' x‖ ≤ C := by
  rw [lineMap_apply_module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hx.1, Real.norm_of_nonneg (sub_nonneg.mpr hx.2)]
  have h1 := mul_le_mul_of_nonneg_left hX (sub_nonneg.mpr hx.2)
  have h2 := mul_le_mul_of_nonneg_left hX' hx.1
  linarith

private theorem isSelfAdjoint_lineMap {X X' : 𝔸} (hX : IsSelfAdjoint X) (hX' : IsSelfAdjoint X')
    (x : ℝ) : IsSelfAdjoint (lineMap X X' x) := by
  rw [lineMap_apply_module]
  exact ((IsSelfAdjoint.all _).smul hX).add ((IsSelfAdjoint.all _).smul hX')

end Step

/-! ### The error in the norm -/

section Norm

variable {𝔸 T κ : Type*} [CStarAlgebra 𝔸] [Fintype T] [Finite κ] [DecidableEq κ] {c : T → ℝ}
  {h : T → ℝ → 𝔸} {Y : ℕ → T → 𝔸} {ω L δ : ℝ} {W : T → Submodule ℂ 𝔸} {grp : T → κ}
  {r : T → T → Prop} [DecidableRel r]

/-- **The error of a product formula for a time-dependent Hamiltonian, in the norm.** Let
`H(s) = ∑_a h_a(s)` have the evolution `U`, and let `Y_{n,a}` be the terms in the step `n < N` of
length `t/N` (`ProductFormula.SampledTerms`), with bounds `c_a`. Let the values of the term `a`
belong to a closed subspace `W_a`, such as the operators of a region or the multiples of one
operator, where `W_a` and `W_b` commute unless `r a b`, and let `∑_{b : r a b} c_b ≤ g`. For a
formula of order `p ≥ 1` for the parts `∑_{grp a = k} Y_{n,a}`, with `∑_{j : k_j = k} |a_j| ≤ γ`,

`‖𝒮_{N-1}(t/N) ⋯ 𝒮_0(t/N) - U(t)‖ ≤ E ∑_a c_a`,
`E = γ^{p+1}/(p+1) p! (2g)^p t^{p+1}/N^p + 2g (ω t²/(6N) + L t³/(12N²)) + δ t`.

For time-independent terms this is `ProductFormula.norm_productFormula_pow_sub_exp_le_of_local`,
with the same constant. -/
theorem norm_drivenFormula_sub_le {t : ℝ} {N : ℕ} (hY : SampledTerms c h Y (t / N) ω L δ N)
    (ht : 0 < t) (hN : 0 < N) (hW : ∀ a, IsClosed (W a : Set 𝔸)) (hh : ∀ a s, h a s ∈ W a)
    (hYW : ∀ n a, Y n a ∈ W a)
    (hcomm : ∀ a b, ¬r a b → ∀ X ∈ W a, ∀ X' ∈ W b, Commute X X') {g : ℝ}
    (hg : ∀ a, ∑ b with r a b, c b ≤ g) {l : List (ℝ × κ)} {γ : ℝ} (hγ : 0 ≤ γ)
    (hl : ∀ k, weight l k ≤ γ) {p : ℕ} (hp : 1 ≤ p)
    (hS : ∀ n, IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, Y n a) l)
      ((-Complex.I) • ∑ a, Y n a) p) {U : ℝ → 𝔸} (hU : IsEvolution (fun s ↦ ∑ a, h a s) U) :
    ‖drivenFormula (fun n k ↦ ∑ a with grp a = k, Y n a) l (t / N) N - U t‖ ≤
      drivenError γ p (2 * g) ω L δ t N * ∑ a, c a := by
  have := Fintype.ofFinite κ
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ := t / N with hτdef
  have hτ : 0 < τ := div_pos ht hN'
  have hc0 := hY.nonneg
  have hKm : AEStronglyMeasurable (fun s ↦ ∑ a, h a s) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ hY.measurable a
  have hKn : ∀ s, ‖∑ a, h a s‖ ≤ ∑ a, c a := fun s ↦ norm_sum_le_of_le _ fun a _ ↦ hY.norm_le a s
  have hKs : ∀ s, IsSelfAdjoint (∑ a, h a s) := fun s ↦
    isSelfAdjoint_sum _ fun a _ ↦ hY.isSelfAdjoint a s
  have hu := hU.mem_unitary hKm hKn hKs
  have hYs : ∀ n, IsSelfAdjoint (∑ a, Y n a) := fun n ↦
    isSelfAdjoint_sum _ fun a _ ↦ hY.isSelfAdjoint_step n a
  -- one step
  set R : ℕ → 𝔸 := fun n ↦
    productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, Y n a) l τ with hR
  have hstep : ∀ n < N, ‖R n - U (n * τ + τ) * star (U (n * τ))‖ ≤
      drivenError γ p (2 * g) ω L δ τ 1 * ∑ a, c a := by
    intro n hn
    have hd := hY.stepData hτ hW hh hn
    -- the evolution in the step
    have hVe := hU.comp_affine hKm hKn hKs (n * τ) 1
    simp only [one_mul, one_smul] at hVe
    have hVm : AEStronglyMeasurable (fun s ↦ ∑ a, h a (n * τ + s)) volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ hd.meas a
    have hMn : ‖∑ a, ManyBody.stepMean (h a) τ n‖ ≤ ∑ a, c a :=
      norm_sum_le_of_le _ fun a _ ↦ hd.norm_mean a
    have hMs : IsSelfAdjoint (∑ a, ManyBody.stepMean (h a) τ n) :=
      isSelfAdjoint_sum _ fun a _ ↦ hd.sa_mean a
    -- the formula
    have h1 : ‖R n - exp ((-τ) • (Complex.I • ∑ a, Y n a))‖ ≤ γ ^ (p + 1) / (p + 1) * τ ^ (p + 1) *
        (p ! * (2 * g) ^ p * ∑ a, c a) := by
      have h2 := norm_productFormula_sub_exp_le (ω := fun _ ↦ 0) (fun k ↦ expGrowth_neg_I_smul
        (isSelfAdjoint_sum _ fun a (_ : a ∈ univ.filter (grp · = k)) ↦ hY.isSelfAdjoint_step n a))
        hl hp (hS n) τ
      simp only [mul_zero, sum_const_zero, Real.exp_zero, mul_one] at h2
      rw [show τ • (-Complex.I) • ∑ a, Y n a = (-τ) • (Complex.I • ∑ a, Y n a) by
        rw [neg_smul, smul_neg, neg_smul], abs_of_pos hτ] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [commutatorSum_smul, norm_neg, Complex.norm_I, one_pow, one_mul]
      refine (commutatorSum_parts_le (Y n) grp p).trans ((commutatorSum_le_of_local (r := r)
        (fun a b hab ↦ hcomm a b hab _ (hYW n a) _ (hYW n b)) (g := g) (fun a ↦
          (sum_le_sum fun b _ ↦ hY.norm_step_le n b).trans (hg a)) p).trans ?_)
      rcases isEmpty_or_nonempty T with hT | ⟨⟨a₀⟩⟩
      · simp
      have hg0 : 0 ≤ g := (sum_nonneg fun b _ ↦ hc0 b).trans (hg a₀)
      exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ hY.norm_step_le n a) (by positivity)
    -- the replacement of the terms by the means
    have h2 : ‖exp ((-τ) • (Complex.I • ∑ a, Y n a)) -
        exp ((-τ) • (Complex.I • ∑ a, ManyBody.stepMean (h a) τ n))‖ ≤ (∑ a, c a * δ) * τ := by
      have h3 := norm_evolution_sub_le (δ := ∑ a, c a * δ) aestronglyMeasurable_const
        (fun _ ↦ hMn) (fun _ ↦ hMs) aestronglyMeasurable_const (fun _ ↦ le_rfl) (fun _ ↦ hYs n)
        (isEvolution_exp _) (isEvolution_exp _) (fun _ ↦ by
          rw [← sum_sub_distrib]
          exact norm_sum_le_of_le _ fun a _ ↦ hY.norm_sub_mean_le n hn a) τ
      rwa [abs_of_pos hτ] at h3
    -- the means and the exact evolution
    have h3 := norm_evolution_sub_le_of_primitive (M := ∑ a, c a) aestronglyMeasurable_const hVm
      (fun _ ↦ hMn) (fun _ ↦ hKn _) (fun _ ↦ hMs) (fun _ ↦ hKs _) (isEvolution_exp _) hVe hτ.le
      hd.primitive_eq_zero
      (b := fun s ↦ 2 * g * (∑ a, c a) * ((ω / τ + L / 2) * (s * (τ - s))))
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun x hx s hs ↦ by
        rw [lineMap_sum, hd.sum_primitive, lie_sum_sum_eq hcomm
          (fun a ↦ lineMap_mem (hd.mem_mean a) (hh a _) x) fun a ↦ hd.mem_primitive a s]
        have hb0 : 0 ≤ (ω / τ + L / 2) * (s * (τ - s)) := by
          have := hY.nonneg_osc
          have := hY.nonneg_lip
          have := hs.1
          have := sub_nonneg.mpr hs.2
          positivity
        set b₀ := (ω / τ + L / 2) * (s * (τ - s))
        calc _ ≤ ∑ a, ∑ b with r a b, 2 * c a * (c b * b₀) :=
              norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ norm_lie_le_of_le
                (norm_lineMap_le (hd.norm_mean a) (hY.norm_le a _) hx) (hd.norm_primitive b s hs)
          _ = ∑ a, 2 * c a * b₀ * ∑ b with r a b, c b := sum_congr rfl fun a _ ↦ by
              rw [mul_sum]
              exact sum_congr rfl fun b _ ↦ by ring
          _ ≤ ∑ a, 2 * c a * b₀ * g := sum_le_sum fun a _ ↦ by
              have := hc0 a
              exact mul_le_mul_of_nonneg_left (hg a) (by positivity)
          _ = _ := by rw [mul_sum, sum_mul]; exact sum_congr rfl fun a _ ↦ by ring
    rw [intervalIntegral.integral_const_mul, integral_primitive_bound hτ, norm_sub_rev] at h3
    have h4 := norm_sub_le_norm_sub_add_norm_sub (R n) (exp ((-τ) • (Complex.I • ∑ a, Y n a)))
      (U (n * τ + τ) * star (U (n * τ)))
    have h5 := norm_sub_le_norm_sub_add_norm_sub (exp ((-τ) • (Complex.I • ∑ a, Y n a)))
      (exp ((-τ) • (Complex.I • ∑ a, ManyBody.stepMean (h a) τ n)))
      (U (n * τ + τ) * star (U (n * τ)))
    refine (h4.trans (add_le_add h1 (h5.trans (add_le_add h2 h3)))).trans_eq ?_
    rw [← sum_mul, drivenError]
    push_cast
    ring
  -- the sum over the steps
  have h1 := norm_conj_sub_le_of_steps (S := R) (S' := fun _ ↦ 1) (P := stepProd R)
    (P' := fun _ ↦ 1) (E := fun n ↦ U (n * τ))
    (ε := drivenError γ p (2 * g) ω L δ τ 1 * ∑ a, c a) (stepProd_zero R) rfl (stepProd_succ R)
    (fun _ ↦ (mul_one _).symm) (fun n X ↦ ?_) N fun n hn ↦ ?_
  · have h2 : U (N * τ) = U t := by rw [hτdef, mul_div_cancel₀ t hN'.ne']
    simp only [Nat.cast_zero, zero_mul, hU.zero, mul_one, h2] at h1
    refine h1.trans_eq ?_
    rw [← mul_assoc, mul_drivenError_one _ _ _ _ _ _ _ hN]
  · rw [mul_one]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (norm_productFormula_le_one (fun k ↦ isSelfAdjoint_sum _ fun a _ ↦
        hY.isSelfAdjoint_step n a) l τ))
  · refine le_trans (le_of_eq ?_) (hstep n hn)
    rw [← CStarRing.norm_mul_mem_unitary (R n - _) (hu (n * τ)), sub_mul, mul_assoc (U _),
      (Unitary.mem_iff.mp (hu _)).1, mul_one, mul_one]
    push_cast
    rw [add_one_mul]

end Norm

/-! ### The error of a local observable -/

section Observable

variable {𝔸 T κ : Type*} [CStarAlgebra 𝔸] [Fintype T] [Finite κ] [DecidableEq κ] {c : T → ℝ}
  {h : T → ℝ → 𝔸} {Y : ℕ → T → 𝔸} {ω L δ : ℝ} {W : T → Submodule ℂ 𝔸} {grp : T → κ}
  {r : T → T → Prop} [DecidableRel r] {n : T → ℝ} {η M : ℝ} {S : T → Set 𝔸} {rel : T → Finset T}
  {w : T → ℝ} {J : ℝ} {l : List (ℝ × κ)} {γ : ℝ} {p : ℕ}

private theorem sum_lie_eq {ι : Type*} (s : Finset ι) (f : ι → 𝔸) (z : 𝔸) :
    ⁅∑ i ∈ s, f i, z⁆ = ∑ i ∈ s, ⁅f i, z⁆ := by
  simp only [Ring.lie_def, sum_sub_distrib]
  rw [sum_mul, mul_sum]

omit [Finite κ] [DecidableEq κ] in
/-- The double commutators of the averaging error, for terms of any size. -/
private theorem norm_lie_lie_related_le
    (hcomm : ∀ a b, ¬r a b → ∀ X ∈ W a, ∀ X' ∈ W b, Commute X X')
    (hr : ∀ a b, r a b → r b a) (hc0 : ∀ a, 0 ≤ c a) (hn : ∀ a, 0 ≤ n a) (hM0 : 0 ≤ M)
    (hη : 0 < η) (hM : ∀ a, ∑ b with r a b, Real.exp (η * n b) * c b ≤ n a * M) {K G : T → 𝔸}
    (hK : ∀ a, K a ∈ W a) (hG : ∀ a, G a ∈ W a) {x : ℝ} {m : T → ℝ} (hx : 0 ≤ x)
    (hKn : ∀ a, ‖K a‖ ≤ c a) (hGn : ∀ a, ‖G a‖ ≤ c a * x) (hm : ∀ a, 0 ≤ m a) {z : 𝔸}
    (hz : ∀ a, ∀ X ∈ W a, ‖⁅X, z⁆‖ ≤ 2 * ‖X‖ * m a) :
    ‖⁅⁅∑ a, K a, ∑ a, G a⁆, z⁆‖ ≤ 8 * M / η * (∑ a, Real.exp (η * n a) * c a * m a) * x := by
  have hg : ∀ a, ∑ b with r a b, c b ≤ n a * M := fun a ↦ (sum_le_sum fun b _ ↦
    le_mul_of_one_le_left (hc0 b) (Real.one_le_exp (mul_nonneg hη.le (hn b)))).trans (hM a)
  have hne : ∀ a, n a ≤ Real.exp (η * n a) / η := fun a ↦ by
    rw [le_div_iff₀ hη]
    linarith [Real.add_one_le_exp (η * n a)]
  have hpair : ∀ a b, ‖⁅⁅K a, G b⁆, z⁆‖ ≤ 4 * x * (c b * (c a * m a) + (c b * m b) * c a) :=
    fun a b ↦ by
      have h1 : ⁅⁅K a, G b⁆, z⁆ = ⁅K a, ⁅G b, z⁆⁆ - ⁅G b, ⁅K a, z⁆⁆ := by
        simp only [Ring.lie_def]
        noncomm_ring
      have := hc0 a
      have := hc0 b
      have := hm a
      have := hm b
      have h2 : ‖⁅K a, z⁆‖ ≤ 2 * c a * m a := (hz a _ (hK a)).trans (by gcongr; exact hKn a)
      have h3 : ‖⁅G b, z⁆‖ ≤ 2 * (c b * x) * m b := (hz b _ (hG b)).trans (by gcongr; exact hGn b)
      rw [h1]
      refine (norm_sub_le _ _).trans ((add_le_add (norm_lie_le_of_le (hKn a) h3)
        (norm_lie_le_of_le (hGn b) h2)).trans_eq (by ring))
  rw [lie_sum_sum_eq hcomm hK hG]
  have h1 : ⁅∑ a, ∑ b with r a b, ⁅K a, G b⁆, z⁆ = ∑ a, ∑ b with r a b, ⁅⁅K a, G b⁆, z⁆ := by
    simp only [sum_lie_eq]
  have h2 := sum_related_mul_add_le (x := c) (y := fun a ↦ c a * m a) (g := fun a ↦ n a * M) hr
    (fun a ↦ mul_nonneg (hc0 a) (hm a)) hg
  calc _ ≤ ∑ a, ∑ b with r a b, 4 * x * (c b * (c a * m a) + (c b * m b) * c a) := by
        rw [h1]
        exact norm_sum_le_of_le _ fun a _ ↦ norm_sum_le_of_le _ fun b _ ↦ hpair a b
    _ = 4 * x * ∑ a, ∑ b with r a b, (c b * (c a * m a) + (c b * m b) * c a) := by
        simp only [mul_sum]
    _ ≤ 4 * x * (2 * ∑ a, n a * M * (c a * m a)) := by gcongr
    _ ≤ 4 * x * (2 * ∑ a, Real.exp (η * n a) / η * M * (c a * m a)) := by
        gcongr with a
        · exact mul_nonneg (hc0 a) (hm a)
        · exact hne a
    _ = _ := by
        have h3 : ∑ a, Real.exp (η * n a) / η * M * (c a * m a) =
            M / η * ∑ a, Real.exp (η * n a) * c a * m a := by
          rw [mul_sum]
          exact sum_congr rfl fun a _ ↦ by ring
        rw [h3]
        ring

private theorem exp_conj_eq {X : 𝔸} (hX : IsSelfAdjoint X) (u : ℝ) (z : 𝔸) :
    exp (u • (-Complex.I) • X) * z * exp ((-u) • (-Complex.I) • X) =
      exp ((-u) • (Complex.I • X)) * z * star (exp ((-u) • (Complex.I • X))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  rw [NormedSpace.star_exp, star_smul, star_smul, hX.star_eq, star_trivial, Complex.star_def,
    Complex.conj_I]
  simp only [neg_smul, smul_neg, neg_neg]

/-- **The error of a product formula for a time-dependent Hamiltonian on one element.** The terms
are those of `ProductFormula.norm_drivenFormula_sub_le`, with sizes `n_a ≥ 0` and
`∑_{b : r a b} e^{η n_b} c_b ≤ n_a M`. Let `S_a` be sets such that `W_a` commutes with the commutant
of `S_a`, as for the algebra of the region of the term `a`, and let the commutators with `W_b`
preserve the commutant of `S_a` for `b ∉ rel a`. Let `w_a ≥ 0` satisfy
`∑_{b ∈ rel a} c_b w_b ≤ J w_a`, and let the distance of `O` to the commutant of `S_a` be at most
`‖O‖ w_a`. Then `S = 𝒮_{N-1}(t/N) ⋯ 𝒮_0(t/N)` satisfies

`‖S O S* - U(t) O U(t)*‖ ≤ 2 E ‖O‖ ∑_a e^{η n_a} c_a min(1, e^{2J(t + (t/N) ∑_j |a_j|)} w_a)`,

with the error `E` (`ProductFormula.drivenError`) for `A = 4M/η`. This is the evolution of a density
operator; for the evolution of an observable see
`ProductFormula.norm_heisenberg_drivenFormula_sub_le`. -/
theorem norm_conj_drivenFormula_sub_le {t : ℝ} {N : ℕ} (hY : SampledTerms c h Y (t / N) ω L δ N)
    (ht : 0 < t) (hN : 0 < N) (hW : ∀ a, IsClosed (W a : Set 𝔸)) (hh : ∀ a s, h a s ∈ W a)
    (hYW : ∀ n a, Y n a ∈ W a)
    (hcomm : ∀ a b, ¬r a b → ∀ X ∈ W a, ∀ X' ∈ W b, Commute X X') (hr : ∀ a b, r a b → r b a)
    (hn : ∀ a, 0 ≤ n a) (hM0 : 0 ≤ M) (hη : 0 < η)
    (hM : ∀ a, ∑ b with r a b, Real.exp (η * n b) * c b ≤ n a * M)
    (hWS : ∀ a, ∀ X ∈ W a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute X C)
    (hrel : ∀ a, ∀ b ∉ rel a, ∀ X ∈ W b, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
      ⁅X, C⁆ ∈ Subalgebra.centralizer ℂ (S a)) (hw : ∀ a, 0 ≤ w a) (hJ0 : 0 ≤ J)
    (hJ : ∀ a, ∑ b ∈ rel a, c b * w b ≤ J * w a) {O : 𝔸}
    (hO : ∀ a, commutantDist (S a) O ≤ ‖O‖ * w a) (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ)
    (hp : 1 ≤ p)
    (hS : ∀ n, IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, Y n a) l)
      ((-Complex.I) • ∑ a, Y n a) p) {U : ℝ → 𝔸} (hU : IsEvolution (fun s ↦ ∑ a, h a s) U) :
    ‖drivenFormula (fun n k ↦ ∑ a with grp a = k, Y n a) l (t / N) N * O *
          star (drivenFormula (fun n k ↦ ∑ a with grp a = k, Y n a) l (t / N) N) -
        U t * O * star (U t)‖ ≤
      2 * drivenError γ p (4 * M / η) ω L δ t N * (‖O‖ * ∑ a, Real.exp (η * n a) * c a *
        min 1 (Real.exp (2 * J * (t + t / N * (l.map fun x ↦ |x.1|).sum)) * w a)) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set τ := t / N with hτdef
  have hτ : 0 < τ := div_pos ht hN'
  have hc0 := hY.nonneg
  have hKm : AEStronglyMeasurable (fun s ↦ ∑ a, h a s) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ hY.measurable a
  have hKn : ∀ s, ‖∑ a, h a s‖ ≤ ∑ a, c a := fun s ↦ norm_sum_le_of_le _ fun a _ ↦ hY.norm_le a s
  have hKs : ∀ s, IsSelfAdjoint (∑ a, h a s) := fun s ↦
    isSelfAdjoint_sum _ fun a _ ↦ hY.isSelfAdjoint a s
  have hu := hU.mem_unitary hKm hKn hKs
  have hYs : ∀ n, IsSelfAdjoint (∑ a, Y n a) := fun n ↦
    isSelfAdjoint_sum _ fun a _ ↦ hY.isSelfAdjoint_step n a
  set v : ℝ := (l.map fun x ↦ |x.1|).sum
  have hv : 0 ≤ v := List.sum_nonneg fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hy
    exact abs_nonneg _
  -- the bound of the commutators of the terms with the elements in the light cone
  set m : T → ℝ := fun a ↦ ‖O‖ * min 1 (Real.exp (2 * J * (t + τ * v)) * w a) with hm
  have hm0 : ∀ a, 0 ≤ m a := fun a ↦ mul_nonneg (norm_nonneg O)
    (le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (hw a)))
  set P : ℝ → 𝔸 → Prop := fun s z ↦ ‖z‖ ≤ ‖O‖ ∧
    ∀ a, commutantDist (S a) z ≤ ‖O‖ * Real.exp (2 * J * s) * w a with hP
  have hPm : ∀ s s' z, s ≤ s' → P s z → P s' z := fun s s' z hs hz ↦ ⟨hz.1, fun a ↦
    (hz.2 a).trans (by have := hw a; gcongr)⟩
  have hPz : ∀ s ≤ t + τ * v, ∀ z, P s z → ∀ a, ∀ X ∈ W a, ‖⁅X, z⁆‖ ≤ 2 * ‖X‖ * m a :=
    fun s hs z hz a X hX ↦ by
      refine (norm_lie_le_commutantDist (hWS a X hX)).trans
        (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [hm]
      dsimp only
      rw [mul_min_of_nonneg _ _ (norm_nonneg O), mul_one, ← mul_assoc]
      exact le_min ((commutantDist_le_norm _ _).trans hz.1) ((hPm _ _ _ hs hz).2 a)
  -- the evolution generated by terms of this class
  have hPV : ∀ (F : T → ℝ → 𝔸), (∀ a, AEStronglyMeasurable (F a) volume) → (∀ a s, ‖F a s‖ ≤ c a) →
      (∀ a s, IsSelfAdjoint (F a s)) → (∀ a s, F a s ∈ W a) → ∀ V,
      IsEvolution (fun s ↦ ∑ a, F a s) V → ∀ s z u, P s z → P (s + |u|) (V u * z * star (V u)) := by
    intro F hF1 hF2 hF3 hF4 V hV s z u hz
    have hv := hV.mem_unitary (Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ hF1 a)
      (M := ∑ a, c a) (fun s ↦ norm_sum_le_of_le _ fun a _ ↦ hF2 a s)
      (fun s ↦ isSelfAdjoint_sum _ fun a _ ↦ hF3 a s)
    refine ⟨(norm_unitary_conj_eq (hv u) z).trans_le hz.1, fun a ↦
      (hV.commutantDist_conj_le hF1 hF2 hF3 (fun a s ↦ hWS a _ (hF4 a s))
        (fun a b hb s ↦ hrel a b hb _ (hF4 b s)) hw (by positivity) hJ hz.2 a u).trans_eq ?_⟩
    rw [mul_add (2 * J), Real.exp_add]
    ring
  have hexp : ∀ X : 𝔸, IsEvolution (fun _ ↦ X) fun u : ℝ ↦ exp ((-u) • (Complex.I • X)) :=
    isEvolution_exp
  -- one step
  set Q := ∑ a, Real.exp (η * n a) * c a * m a with hQ
  set R : ℕ → 𝔸 := fun i ↦
    productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, Y i a) l τ with hR
  have hRs : ∀ i k, IsSelfAdjoint (∑ a with grp a = k, Y i a) := fun i k ↦
    isSelfAdjoint_sum _ fun a _ ↦ hY.isSelfAdjoint_step i a
  have hO0 : P 0 O := ⟨le_rfl, fun a ↦ by simpa using hO a⟩
  have hstep : ∀ i < N, ∀ z, P (i * τ) z → ‖R i * z * star (R i) -
      U (i * τ + τ) * star (U (i * τ)) * z * star (U (i * τ + τ) * star (U (i * τ)))‖ ≤
      2 * drivenError γ p (4 * M / η) ω L δ τ 1 * Q := by
    intro i hi z hz
    have hi1 : i * τ + τ ≤ t := by
      have h1 : ((i : ℝ) + 1) * τ ≤ N * τ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hτ.le
      rw [hτdef, mul_div_cancel₀ t hN'.ne', ← hτdef] at h1
      linarith
    have hcone : ∀ s ≤ τ, ∀ z, P (i * τ + s) z → ∀ a, ∀ X ∈ W a, ‖⁅X, z⁆‖ ≤ 2 * ‖X‖ * m a :=
      fun s hs ↦ hPz _ (by have := mul_nonneg hτ.le hv; linarith)
    have hd := hY.stepData hτ hW hh hi
    have hYa := hY.isSelfAdjoint_step i
    -- the evolution in the step
    have hVe := hU.comp_affine hKm hKn hKs (i * τ) 1
    simp only [one_mul, one_smul] at hVe
    have hVm : AEStronglyMeasurable (fun s ↦ ∑ a, h a (i * τ + s)) volume :=
      Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ hd.meas a
    have hMn : ‖∑ a, ManyBody.stepMean (h a) τ i‖ ≤ ∑ a, c a :=
      norm_sum_le_of_le _ fun a _ ↦ hd.norm_mean a
    have hMs : IsSelfAdjoint (∑ a, ManyBody.stepMean (h a) τ i) :=
      isSelfAdjoint_sum _ fun a _ ↦ hd.sa_mean a
    -- the formula
    have h1 := norm_conj_step_sub_le_of_size (h := fun a ↦ (-Complex.I) • Y i a) (grp := grp)
      (r := r) (n := n) (η := η) (M := M) (l := l) (γ := γ) (p := p) (P := P) (τ := τ)
      (s := i * τ) (B := z) (q := fun a ↦ 2 * c a * m a)
      (fun a b hab ↦ ((hcomm a b hab _ (hYW i a) _ (hYW i b)).smul_left _).smul_right _) hr hn hM0
      hη (fun a ↦ (sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (by
        rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
        exact hY.norm_step_le i b) (Real.exp_pos _).le).trans (hM a))
      (fun k ↦ by rw [← smul_sum]; exact expGrowth_neg_I_smul (hRs i k)) hγ hl hp
      (by simpa only [← smul_sum] using hS i) (fun s z k u hz ↦ by
        rw [← smul_sum, exp_conj_eq (hRs i k)]
        refine hPV (fun a _ ↦ if grp a = k then Y i a else 0) (fun a ↦ aestronglyMeasurable_const)
          (fun a _ ↦ ?_) (fun a _ ↦ ?_) (fun a _ ↦ ?_) _ (by
            simp only [← sum_filter]
            exact hexp _) s z u hz
        all_goals split_ifs
        exacts [hY.norm_step_le i a, by simpa using hc0 a, hYa a, .zero 𝔸, hYW i a, zero_mem _])
      hPm (fun z hz a ↦ by
        rw [LGT.PeriodicAverage.smul_lie', norm_smul, norm_neg, Complex.norm_I, one_mul]
        rw [abs_of_pos hτ] at hz
        refine (hPz _ (by linarith) z hz a _ (hYW i a)).trans ?_
        have := hm0 a
        gcongr
        exact hY.norm_step_le i a) hz
    simp only [← smul_sum] at h1
    rw [← star_productFormula_neg_I_smul (hRs i) l τ, exp_conj_eq (hYs i),
      abs_of_pos hτ] at h1
    -- the replacement of the terms by the means
    have h2 := (hexp (∑ a, Y i a)).norm_conj_sub_conj_le (M := ∑ a, c a) (M' := ∑ a, c a)
      aestronglyMeasurable_const (fun _ ↦ norm_sum_le_of_le _ fun a _ ↦ hY.norm_step_le i a)
      (fun _ ↦ hYs i) aestronglyMeasurable_const (fun _ ↦ hMn) (fun _ ↦ hMs)
      (hexp (∑ a, ManyBody.stepMean (h a) τ i)) z (C := 2 * δ * Q) hτ.le fun s hs ↦ by
        have h3 := hPV (fun a _ ↦ Y i a) (fun a ↦ aestronglyMeasurable_const)
          (fun a _ ↦ hY.norm_step_le i a) (fun a _ ↦ hYa a) (fun a _ ↦ hYW i a) _
          (hexp (∑ a, Y i a)) _ z s hz
        rw [abs_of_pos hs.1] at h3
        set z' := exp ((-s) • (Complex.I • ∑ a, Y i a)) * z *
          star (exp ((-s) • (Complex.I • ∑ a, Y i a)))
        rw [← sum_sub_distrib, sum_lie_eq, hQ, mul_sum]
        refine norm_sum_le_of_le _ fun a _ ↦ (hcone s hs.2 z' h3 a _
          (sub_mem (hYW i a) (hd.mem_mean a))).trans ?_
        have h5 := hY.norm_sub_mean_le i hi a
        have h6 : 0 ≤ c a * δ := (norm_nonneg _).trans h5
        have h7 := Real.one_le_exp (mul_nonneg hη.le (hn a))
        have := hm0 a
        calc _ ≤ 2 * (c a * δ) * m a := by gcongr
          _ ≤ 2 * (Real.exp (η * n a) * (c a * δ)) * m a := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left h6 h7) zero_le_two) this
          _ = _ := by ring
    -- the means and the exact evolution
    have h3 := norm_conj_evolution_sub_le_of_primitive (M := ∑ a, c a) aestronglyMeasurable_const
      hVm (fun _ ↦ hMn) (fun _ ↦ hKn _) (fun _ ↦ hMs) (fun _ ↦ hKs _) (hexp _) hVe hτ.le
      hd.primitive_eq_zero (b := fun s ↦ 8 * M / η * Q * ((ω / τ + L / 2) * (s * (τ - s))))
      (Continuous.intervalIntegrable (by fun_prop) _ _) z fun x hx V hV s hs ↦ by
        have hF : ∀ a s, lineMap (ManyBody.stepMean (h a) τ i) (h a (i * τ + s)) x ∈ W a :=
          fun a s ↦ lineMap_mem (hd.mem_mean a) (hh a _) x
        have hFn : ∀ a s, ‖lineMap (ManyBody.stepMean (h a) τ i) (h a (i * τ + s)) x‖ ≤ c a :=
          fun a s ↦ norm_lineMap_le (hd.norm_mean a) (hY.norm_le a _) hx
        simp only [lineMap_sum] at hV
        have h4 := hPV (fun a s ↦ lineMap (ManyBody.stepMean (h a) τ i) (h a (i * τ + s)) x)
          (fun a ↦ by
            simp only [lineMap_apply_module]
            exact aestronglyMeasurable_const.add ((hd.meas a).const_smul x)) hFn
          (fun a s ↦ isSelfAdjoint_lineMap (hd.sa_mean a) (hY.isSelfAdjoint a _) x) hF V hV _ z s hz
        rw [abs_of_pos hs.1] at h4
        rw [lineMap_sum, hd.sum_primitive]
        exact norm_lie_lie_related_le hcomm hr hc0 hn hM0 hη hM (fun a ↦ hF a s)
          (fun a ↦ hd.mem_primitive a s) (by
            have := hY.nonneg_osc
            have := hY.nonneg_lip
            have := hs.1
            have := sub_nonneg.mpr hs.2
            positivity) (fun a ↦ hFn a s) (fun a ↦ hd.norm_primitive a s hs) hm0 (hcone s hs.2 _ h4)
    rw [intervalIntegral.integral_const_mul, integral_primitive_bound hτ, norm_sub_rev] at h3
    refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h1
      ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h2 h3)))).trans_eq ?_
    have h4 : ∑ a, Real.exp (η * n a) * (2 * c a * m a) = 2 * Q := by
      rw [hQ, mul_sum]
      exact sum_congr rfl fun a _ ↦ by ring
    rw [h4, drivenError]
    push_cast
    ring
  -- the sum over the steps
  have hQ' : Q = ‖O‖ * ∑ a, Real.exp (η * n a) * c a *
      min 1 (Real.exp (2 * J * (t + τ * v)) * w a) := by
    rw [hQ, mul_sum]
    exact sum_congr rfl fun a _ ↦ by rw [hm]; ring
  have hRn := fun i ↦ norm_productFormula_le_one (hRs i) l τ
  have key := norm_conj_sub_le_of_steps (S := R) (S' := fun i ↦ star (R i)) (P := stepProd R)
    (P' := fun i ↦ star (stepProd R i)) (E := fun i ↦ U (i * τ) * O * star (U (i * τ)))
    (ε := 2 * drivenError γ p (4 * M / η) ω L δ τ 1 * Q) (stepProd_zero R)
    (by rw [stepProd_zero, star_one]) (stepProd_succ R) (fun i ↦ by rw [stepProd_succ, star_mul])
    (fun i X ↦ ?_) N fun i hi ↦ ?_
  · have h2 : U (N * τ) = U t := by rw [hτdef, mul_div_cancel₀ t hN'.ne']
    simp only [Nat.cast_zero, zero_mul, hU.zero, mul_one, star_one, one_mul, h2] at key
    refine key.trans_eq ?_
    rw [← hQ', ← mul_drivenError_one _ _ _ _ _ _ _ hN]
    ring
  · calc _ ≤ ‖R i‖ * ‖X‖ * ‖star (R i)‖ := norm_mul₃_le
      _ ≤ 1 * ‖X‖ * 1 := by
          rw [norm_star]
          have := hRn i
          gcongr
      _ = _ := by ring
  · have h1 := hPV h hY.measurable hY.norm_le hY.isSelfAdjoint hh U hU 0 O (i * τ) hO0
    rw [zero_add, abs_of_nonneg (by positivity)] at h1
    refine le_trans (le_of_eq ?_) (hstep i hi _ h1)
    have h3 : ∀ X, star (U (i * τ)) * (U (i * τ) * X) = X := fun X ↦ by
      rw [← mul_assoc, (Unitary.mem_iff.mp (hu _)).1, one_mul]
    push_cast
    rw [add_one_mul, star_mul, star_star]
    simp only [mul_assoc, h3]

/-- **The error of a product formula for a time-dependent Hamiltonian on one observable, by the
volume of its light cone.** The bound of `ProductFormula.norm_conj_drivenFormula_sub_le`, with the
same hypotheses, for the evolution of an observable:

`‖S* O S - U(t)* O U(t)‖ ≤ 2 E ‖O‖ ∑_a e^{η n_a} c_a min(1, e^{2J(t + (t/N) ∑_j |a_j|)} w_a)`,

for `S = 𝒮_{N-1}(t/N) ⋯ 𝒮_0(t/N)`. For negative times reverse the terms. -/
theorem norm_heisenberg_drivenFormula_sub_le {t : ℝ} {N : ℕ}
    (hY : SampledTerms c h Y (t / N) ω L δ N)
    (ht : 0 < t) (hN : 0 < N) (hW : ∀ a, IsClosed (W a : Set 𝔸)) (hh : ∀ a s, h a s ∈ W a)
    (hYW : ∀ n a, Y n a ∈ W a)
    (hcomm : ∀ a b, ¬r a b → ∀ X ∈ W a, ∀ X' ∈ W b, Commute X X') (hr : ∀ a b, r a b → r b a)
    (hn : ∀ a, 0 ≤ n a) (hM0 : 0 ≤ M) (hη : 0 < η)
    (hM : ∀ a, ∑ b with r a b, Real.exp (η * n b) * c b ≤ n a * M)
    (hWS : ∀ a, ∀ X ∈ W a, ∀ C ∈ Subalgebra.centralizer ℂ (S a), Commute X C)
    (hrel : ∀ a, ∀ b ∉ rel a, ∀ X ∈ W b, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
      ⁅X, C⁆ ∈ Subalgebra.centralizer ℂ (S a)) (hw : ∀ a, 0 ≤ w a) (hJ0 : 0 ≤ J)
    (hJ : ∀ a, ∑ b ∈ rel a, c b * w b ≤ J * w a) {O : 𝔸}
    (hO : ∀ a, commutantDist (S a) O ≤ ‖O‖ * w a) (hγ : 0 ≤ γ) (hl : ∀ k, weight l k ≤ γ)
    (hp : 1 ≤ p)
    (hS : ∀ n, IsOrder (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, Y n a) l)
      ((-Complex.I) • ∑ a, Y n a) p) {U : ℝ → 𝔸} (hU : IsEvolution (fun s ↦ ∑ a, h a s) U) :
    ‖star (drivenFormula (fun n k ↦ ∑ a with grp a = k, Y n a) l (t / N) N) * O *
          drivenFormula (fun n k ↦ ∑ a with grp a = k, Y n a) l (t / N) N -
        star (U t) * O * U t‖ ≤
      2 * drivenError γ p (4 * M / η) ω L δ t N * (‖O‖ * ∑ a, Real.exp (η * n a) * c a *
        min 1 (Real.exp (2 * J * (t + t / N * (l.map fun x ↦ |x.1|).sum)) * w a)) := by
  have hKm : AEStronglyMeasurable (fun s ↦ ∑ a, h a s) volume :=
    Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ hY.measurable a
  have hKn : ∀ s, ‖∑ a, h a s‖ ≤ ∑ a, c a := fun s ↦ norm_sum_le_of_le _ fun a _ ↦ hY.norm_le a s
  have hNt : N * (t / N) = t := mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hN.ne')
  -- the backward evolution
  have hU' := hU.comp_affine hKm hKn (fun s ↦ isSelfAdjoint_sum _ fun a _ ↦ hY.isSelfAdjoint a s)
    t (-1)
  have key := norm_conj_drivenFormula_sub_le (grp := grp) (r := r) (n := n) (η := η) (M := M)
    (S := S) (rel := rel) (w := w) (J := J) (O := O) (l := l.reverse) (γ := γ) (p := p) hY.reverse
    ht hN hW (fun a s ↦ neg_mem (hh a _)) (fun n a ↦ neg_mem (hYW _ a)) hcomm hr hn hM0 hη hM hWS
    hrel hw hJ0 hJ hO hγ (fun k ↦ by rw [weight_reverse]; exact hl k) hp (fun n ↦ ?_)
    (U := fun s ↦ U (t + -1 * s) * star (U t)) (by
      simpa only [hNt, sum_neg_distrib, neg_one_smul, neg_one_mul, ← sub_eq_add_neg] using hU')
  · -- the reversed formula is the adjoint
    have h1 : ∀ i, star (productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, Y i a) l
        (t / N)) = productFormula (fun k ↦ (-Complex.I) • ∑ a with grp a = k, -Y i a) l.reverse
          (t / N) := fun i ↦ by
      rw [star_productFormula_neg_I_smul (fun k ↦ isSelfAdjoint_sum _ fun a _ ↦
        hY.isSelfAdjoint_step i a), productFormula_neg_time]
      simp only [sum_neg_distrib, smul_neg]
    have h3 : drivenFormula (fun n k ↦ ∑ a with grp a = k, -Y (N - 1 - n) a) l.reverse (t / N) N =
        star (drivenFormula (fun n k ↦ ∑ a with grp a = k, Y n a) l (t / N) N) := by
      simp only [drivenFormula, ← h1]
      exact (star_stepProd (fun i ↦ productFormula
        (fun k ↦ (-Complex.I) • ∑ a with grp a = k, Y i a) l (t / N)) N).symm
    rw [h3, star_star, neg_one_mul, add_neg_cancel, hU.zero, one_mul, star_star, List.map_reverse,
      List.sum_reverse] at key
    exact key
  · have h1 := (hS (N - 1 - n)).reverse
    rw [← exponents_reverse] at h1
    simpa only [sum_neg_distrib, smul_neg] using isOrder_neg h1

omit [Finite κ] [DecidableEq κ] in
/-- **From time-dependent to time-independent Hamiltonians, for any sign of the time.** Let the
bound `C` hold for `N` steps of the length `|t|/N` with the constant Hamiltonian `± ∑_k H_k`, with
the sign of `t`. Then it holds for the powers of the formula and
the exponentials. -/
theorem norm_heisenberg_productFormula_pow_sub_le_of_driven [Fintype κ] {H : κ → 𝔸}
    (hH : ∀ k, IsSelfAdjoint (H k)) {l : List (ℝ × κ)} {p : ℕ}
    (hS : IsOrder (productFormula (fun k ↦ (-Complex.I) • H k) l) ((-Complex.I) • ∑ k, H k) p)
    {t : ℝ} {N : ℕ} {O : 𝔸} {C : ℝ} (hC : t = 0 → 0 ≤ C) (key : 0 < |t| → ∀ ε : ℝ, |ε| = 1 →
      IsOrder (productFormula (fun k ↦ (-Complex.I) • ε • H k) l) ((-Complex.I) • ∑ k, ε • H k) p →
      ∀ U, IsEvolution (fun _ ↦ ∑ k, ε • H k) U →
        ‖star (drivenFormula (fun _ k ↦ ε • H k) l (|t| / N) N) * O *
          drivenFormula (fun _ k ↦ ε • H k) l (|t| / N) N - star (U |t|) * O * U |t|‖ ≤ C) :
    ‖star (productFormula (fun k ↦ (-Complex.I) • H k) l (t / N) ^ N) * O *
          productFormula (fun k ↦ (-Complex.I) • H k) l (t / N) ^ N -
        exp ((Complex.I * t) • ∑ k, H k) * O * exp ((-Complex.I * t) • ∑ k, H k)‖ ≤ C := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℂ 𝔸
  have hHs : IsSelfAdjoint (∑ k, H k) := isSelfAdjoint_sum _ fun k _ ↦ hH k
  rcases eq_or_ne t 0 with rfl | ht
  · have h0 : productFormula (fun k ↦ (-Complex.I) • H k) l 0 = 1 := expProd_zero _
    simpa only [zero_div, h0, Complex.ofReal_zero, mul_zero, zero_smul, exp_zero, one_pow, star_one,
      one_mul, mul_one, sub_self, norm_zero] using hC rfl
  obtain ⟨ε, hε, hεt⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ε * |t| = t := by
    rcases lt_or_gt_of_ne ht with h | h
    · exact ⟨-1, .inr rfl, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, .inl rfl, by rw [abs_of_pos h]; ring⟩
  have h1 : ∀ s, productFormula (fun k ↦ (-Complex.I) • ε • H k) l s =
      productFormula (fun k ↦ (-Complex.I) • H k) l (ε * s) := fun s ↦ by
    rcases hε with rfl | rfl
    · simp
    · rw [neg_one_mul, productFormula_neg_time]
      simp only [neg_one_smul, smul_neg]
  have h2 := key (abs_pos.mpr ht) ε (by rcases hε with rfl | rfl <;> simp) ?_ _ (isEvolution_exp _)
  · rw [drivenFormula_const, h1, mul_div_assoc', hεt] at h2
    refine le_trans (le_of_eq ?_) h2
    have h3 : (-|t|) • (Complex.I • ∑ k, ε • H k) = (-Complex.I * t) • ∑ k, H k := by
      rw [← smul_sum, ← Complex.coe_smul (-|t|), ← Complex.coe_smul ε, smul_smul, smul_smul]
      nth_rewrite 2 [← hεt]
      push_cast
      congr 1
      ring
    rw [h3, NormedSpace.star_exp, star_smul, hHs.star_eq]
    simp
  · rcases hε with rfl | rfl
    · simpa only [one_smul] using hS
    · simpa only [neg_one_smul, smul_neg, sum_neg_distrib] using isOrder_neg hS

end Observable

end ProductFormula
