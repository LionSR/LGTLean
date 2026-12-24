/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalNet
import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Bounded measurable periodic functions with values in an algebra

For a real number `T` and a C*-algebra `A`, the bounded strongly measurable functions `ℝ → A` with
period `T`, with pointwise operations and the norm `sup_t ‖f(t)‖`, form a C*-algebra
`ManyBody.PeriodicFunction T A`. It contains `A` as the constant functions. A Hamiltonian that is
driven periodically in time is one element of this algebra, and a statement on operators whose
proof uses only norms and locality holds for it without change. In particular a net of local
algebras in `A` gives a net in the algebra of functions (`ManyBody.LocalNet.periodic`).

Measurability is almost everywhere strong measurability with respect to Lebesgue measure. For
matrices this is Lebesgue measurability of the entries. No continuity in time is required.

For `T > 0` the average `T⁻¹ ∫₀ᵀ f` and the primitive `∫₀ᵗ f - (t / T) ∫₀ᵀ f`, which has period
`T` and vanishes at the multiples of `T`, are linear maps. The norm of the primitive is at most
`(T / 2) ‖f‖`, since for `0 ≤ t ≤ T` it equals `(1 - t / T) ∫₀ᵗ f - (t / T) ∫ₜᵀ f`, of norm at most
`2 t (T - t) / T ‖f‖`.

This file mentions no gauge theory and belongs in QICLean.

Source: Abanin, De Roeck, Ho and Huveneers, arXiv:1509.05386
(`slowheating_nonperturbative_submitted.tex`): the norm of time-dependent potentials with the
supremum over time, lines 655–677; the primitive that vanishes at the stroboscopic times and its
bound `(T / 2) ‖V_n‖`, lines 924–984.

## Main definitions

* `ManyBody.PeriodicFunction T A` — the algebra; `ManyBody.PeriodicFunction.ofFun` its constructor.
* `ManyBody.PeriodicFunction.eval`, `ManyBody.PeriodicFunction.const` — the value at a time, and the
  constant functions.
* `ManyBody.PeriodicFunction.average`, `ManyBody.PeriodicFunction.primitive`.
* `ManyBody.LocalNet.periodic` — the net of local functions.

## Main results

* `ManyBody.PeriodicFunction.norm_primitive_le` — the bound `T / 2`.
* `ManyBody.PeriodicFunction.ae_hasDerivAt_primitive` — the derivative of the primitive.
-/

open MeasureTheory Set BoundedContinuousFunction intervalIntegral

namespace ManyBody

variable (T : ℝ) (A : Type*) [CStarAlgebra A]

/-- The bounded strongly measurable functions of period `T`, as a star subalgebra of all bounded
functions, which are the bounded continuous functions on the line with the discrete topology. -/
def periodicSubalgebra : StarSubalgebra ℂ (WithDiscreteTopology ℝ →ᵇ A) where
  carrier := {f | AEStronglyMeasurable (fun t : ℝ ↦ f (.toTopology ⊥ t)) volume ∧
    Function.Periodic (fun t : ℝ ↦ f (.toTopology ⊥ t)) T}
  mul_mem' hf hg := ⟨hf.left.mul hg.left, hf.right.mul hg.right⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  algebraMap_mem' _ := ⟨aestronglyMeasurable_const, fun _ ↦ rfl⟩
  star_mem' hf := ⟨continuous_star.comp_aestronglyMeasurable hf.1, fun t ↦ congrArg star (hf.2 t)⟩

instance isClosed_periodicSubalgebra :
    IsClosed (periodicSubalgebra T A : Set (WithDiscreteTopology ℝ →ᵇ A)) := by
  refine IsSeqClosed.isClosed fun f g hf hfg ↦ ?_
  have h : ∀ t : ℝ, Filter.Tendsto (fun n ↦ f n (.toTopology ⊥ t)) Filter.atTop
      (nhds (g (.toTopology ⊥ t))) := fun t ↦
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hfg).tendsto_at _
  refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun n ↦ (hf n).1)
    (Filter.Eventually.of_forall h), fun t ↦ ?_⟩
  exact tendsto_nhds_unique (h (t + T)) ((h t).congr fun n ↦ ((hf n).2 t).symm)

/-- **Bounded strongly measurable functions `ℝ → A` of period `T`**, with pointwise operations and
the supremum norm. -/
def PeriodicFunction : Type _ := periodicSubalgebra T A

namespace PeriodicFunction

noncomputable instance : CStarAlgebra (PeriodicFunction T A) :=
  inferInstanceAs (CStarAlgebra (periodicSubalgebra T A))

variable {T A}

instance : FunLike (PeriodicFunction T A) ℝ A where
  coe f t := f.val (.toTopology ⊥ t)
  coe_injective _ _ h :=
    Subtype.ext (BoundedContinuousFunction.ext fun t ↦ congrFun h t.ofTopology)

@[ext]
theorem ext {f g : PeriodicFunction T A} (h : ∀ t, f t = g t) : f = g :=
  DFunLike.ext f g h

@[simp]
protected theorem add_apply (f g : PeriodicFunction T A) (t : ℝ) : (f + g) t = f t + g t := rfl

@[simp]
protected theorem sub_apply (f g : PeriodicFunction T A) (t : ℝ) : (f - g) t = f t - g t := rfl

@[simp]
protected theorem mul_apply (f g : PeriodicFunction T A) (t : ℝ) : (f * g) t = f t * g t := rfl

@[simp]
protected theorem one_apply (t : ℝ) : (1 : PeriodicFunction T A) t = 1 := rfl

@[simp]
protected theorem star_apply (f : PeriodicFunction T A) (t : ℝ) : (star f) t = star (f t) := rfl

theorem aestronglyMeasurable (f : PeriodicFunction T A) :
    AEStronglyMeasurable f volume :=
  f.property.left

theorem periodic (f : PeriodicFunction T A) : Function.Periodic f T := f.property.right

theorem norm_apply_le (f : PeriodicFunction T A) (t : ℝ) : ‖f t‖ ≤ ‖f‖ :=
  BoundedContinuousFunction.norm_coe_le_norm f.val _

theorem norm_le {f : PeriodicFunction T A} {M : ℝ} (hM : 0 ≤ M) (h : ∀ t, ‖f t‖ ≤ M) : ‖f‖ ≤ M :=
  (BoundedContinuousFunction.norm_le hM).mpr fun t ↦ h t.ofTopology

/-- The element of the algebra given by a bounded measurable function of period `T`. -/
noncomputable def ofFun (f : ℝ → A) (hf : AEStronglyMeasurable f volume)
    (hp : Function.Periodic f T) (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) : PeriodicFunction T A :=
  ⟨.ofNormedAddCommGroupDiscrete (fun t ↦ f t.ofTopology) M fun _ ↦ hM _, hf, hp⟩

@[simp]
theorem ofFun_apply (f : ℝ → A) (hf : AEStronglyMeasurable f volume) (hp : Function.Periodic f T)
    (M : ℝ) (hM : ∀ t, ‖f t‖ ≤ M) (t : ℝ) : ofFun f hf hp M hM t = f t := rfl

/-- The value at the time `t`, as a homomorphism of star algebras. -/
def eval (t : ℝ) : PeriodicFunction T A →⋆ₐ[ℂ] A where
  toFun f := f t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
theorem eval_apply (t : ℝ) (f : PeriodicFunction T A) : eval t f = f t := rfl

theorem continuous_eval (t : ℝ) : Continuous (eval t : PeriodicFunction T A →⋆ₐ[ℂ] A) :=
  AddMonoidHomClass.continuous_of_bound (eval t) 1 fun f ↦ by
    rw [one_mul]
    exact f.norm_apply_le t

/-- The constant functions. -/
noncomputable def const : A →⋆ₐ[ℂ] PeriodicFunction T A where
  toFun a := ofFun (fun _ ↦ a) aestronglyMeasurable_const (fun _ ↦ rfl) ‖a‖ fun _ ↦ le_rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

@[simp]
theorem const_apply (a : A) (t : ℝ) : (const a : PeriodicFunction T A) t = a := rfl

@[simp]
theorem norm_const (a : A) : ‖(const a : PeriodicFunction T A)‖ = ‖a‖ :=
  le_antisymm (norm_le (norm_nonneg a) fun _ ↦ le_rfl) (norm_apply_le (const a) 0)

theorem locallyIntegrable (f : PeriodicFunction T A) : LocallyIntegrable f volume := by
  exact (memLp_top_of_bound f.aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall f.norm_apply_le)).locallyIntegrable le_top

theorem intervalIntegrable (f : PeriodicFunction T A) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  intervalIntegrable_iff.mpr <| (f.locallyIntegrable.integrableOn_isCompact
    isCompact_uIcc).mono_set uIoc_subset_uIcc

/-- The function `∫₀ᵗ f`. -/
noncomputable def integral (f : PeriodicFunction T A) (t : ℝ) : A := ∫ s in (0 : ℝ)..t, f s

theorem norm_integral_sub_le (f : PeriodicFunction T A) (s t : ℝ) :
    ‖f.integral t - f.integral s‖ ≤ ‖f‖ * |t - s| := by
  rw [integral, integral, integral_interval_sub_left (f.intervalIntegrable _ _)
    (f.intervalIntegrable _ _)]
  exact norm_integral_le_of_norm_le_const fun x _ ↦ f.norm_apply_le x

theorem integral_add_period (f : PeriodicFunction T A) (t : ℝ) :
    f.integral (t + T) = f.integral t + f.integral T := by
  have h := f.periodic.intervalIntegral_add_eq_add 0 t f.intervalIntegrable
  rw [zero_add] at h
  exact h

/-- The average `T⁻¹ ∫₀ᵀ f`. -/
noncomputable def mean : PeriodicFunction T A →ₗ[ℂ] A where
  toFun f := (T⁻¹ : ℝ) • f.integral T
  map_add' f g := by
    rw [integral, ← smul_add, integral, integral,
      ← intervalIntegral.integral_add (f.intervalIntegrable _ _) (g.intervalIntegrable _ _)]
    rfl
  map_smul' c f := by
    have h : (c • f).integral T = c • f.integral T := intervalIntegral.integral_smul c _
    rw [h, RingHom.id_apply, smul_comm c]

theorem mean_apply (f : PeriodicFunction T A) : mean f = (T⁻¹ : ℝ) • f.integral T := rfl

/-- The primitive `∫₀ᵗ f - (t / T) ∫₀ᵀ f`, at the time `t`. -/
noncomputable def primitiveFun (f : PeriodicFunction T A) (t : ℝ) : A :=
  f.integral t - (t / T) • f.integral T

variable (hT : 0 < T)
include hT

theorem norm_mean_le (f : PeriodicFunction T A) : ‖mean f‖ ≤ ‖f‖ := by
  have h := f.norm_integral_sub_le 0 T
  rw [integral, integral, integral_same, sub_zero, sub_zero, abs_of_pos hT] at h
  rw [mean_apply, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hT, mul_comm T]
  exact h

theorem mean_const (a : A) : mean (const a : PeriodicFunction T A) = a := by
  rw [mean_apply, integral]
  simp only [const_apply, intervalIntegral.integral_const, sub_zero]
  rw [smul_smul, inv_mul_cancel₀ hT.ne', one_smul]

theorem periodic_primitiveFun (f : PeriodicFunction T A) :
    Function.Periodic f.primitiveFun T := fun t ↦ by
  rw [primitiveFun, primitiveFun, f.integral_add_period, add_div, div_self hT.ne', add_smul,
    one_smul]
  abel

/-- The primitive has norm at most `(T / 2) ‖f‖`. -/
theorem norm_primitiveFun_le (f : PeriodicFunction T A) (t : ℝ) :
    ‖f.primitiveFun t‖ ≤ T / 2 * ‖f‖ := by
  obtain ⟨s, ⟨h0, h1⟩, h⟩ := (f.periodic_primitiveFun hT).exists_mem_Ico₀ hT t
  rw [h]
  have h2 := f.norm_integral_sub_le 0 s
  have h3 := f.norm_integral_sub_le s T
  rw [sub_zero, abs_of_nonneg h0, integral, integral, integral_same, sub_zero] at h2
  rw [abs_of_nonneg (by linarith)] at h3
  have h4 : f.primitiveFun s = (1 - s / T) • f.integral s -
      (s / T) • (f.integral T - f.integral s) := by
    rw [primitiveFun, sub_smul, one_smul, smul_sub]
    abel
  have h5 : 0 ≤ s / T := by positivity
  have h6 : 0 ≤ 1 - s / T := by
    rw [sub_nonneg, div_le_one hT]
    exact h1.le
  have h7 := norm_nonneg f
  rw [h4]
  calc _ ≤ (1 - s / T) * (‖f‖ * s) + s / T * (‖f‖ * (T - s)) := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h5, Real.norm_of_nonneg h6]
        gcongr
        exact h2
    _ = (T / 2 - 2 * (s - T / 2) ^ 2 / T) * ‖f‖ := by
        field_simp
        ring
    _ ≤ _ := by
        gcongr
        have : 0 ≤ 2 * (s - T / 2) ^ 2 / T := by positivity
        linarith

omit hT in
theorem continuous_primitiveFun (f : PeriodicFunction T A) : Continuous f.primitiveFun := by
  have h : Continuous f.integral := continuous_primitive f.intervalIntegrable 0
  unfold primitiveFun
  fun_prop

/-- **The primitive** `t ↦ ∫₀ᵗ f - (t / T) ∫₀ᵀ f`, as a linear map. -/
noncomputable def primitive : PeriodicFunction T A →ₗ[ℂ] PeriodicFunction T A where
  toFun f := ofFun f.primitiveFun (f.continuous_primitiveFun).aestronglyMeasurable
    (f.periodic_primitiveFun hT) _ (f.norm_primitiveFun_le hT)
  map_add' f g := by
    ext t
    have h : ∀ t, (f + g).integral t = f.integral t + g.integral t := fun t ↦
      intervalIntegral.integral_add (f.intervalIntegrable _ _) (g.intervalIntegrable _ _)
    change (f + g).primitiveFun t = f.primitiveFun t + g.primitiveFun t
    simp only [primitiveFun, h, smul_add]
    abel
  map_smul' c f := by
    ext t
    have h : ∀ t, (c • f).integral t = c • f.integral t := fun t ↦
      intervalIntegral.integral_smul c _
    change (c • f).primitiveFun t = c • f.primitiveFun t
    simp only [primitiveFun, h, smul_sub, smul_comm c]

theorem primitive_apply (f : PeriodicFunction T A) (t : ℝ) :
    primitive hT f t = f.integral t - (t / T) • f.integral T := rfl

theorem norm_primitive_le (f : PeriodicFunction T A) : ‖primitive hT f‖ ≤ T / 2 * ‖f‖ :=
  norm_le (by positivity) (f.norm_primitiveFun_le hT)

/-- The primitive vanishes at the multiples of the period. -/
theorem primitive_apply_int_mul (f : PeriodicFunction T A) (k : ℤ) :
    primitive hT f (k * T) = 0 := by
  have h := (primitive hT f).periodic.int_mul k 0
  simp only [zero_add] at h
  rw [h, primitive_apply, integral, integral_same, zero_div, zero_smul, sub_zero]

/-- **The derivative of the primitive** is `f - T⁻¹ ∫₀ᵀ f` at almost every time. -/
theorem ae_hasDerivAt_primitive (f : PeriodicFunction T A) :
    ∀ᵐ t : ℝ, HasDerivAt (fun t ↦ primitive hT f t) (f t - mean f) t := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral f.locallyIntegrable] with t ht
  refine (ht 0).sub ?_
  rw [mean_apply]
  have h1 : HasDerivAt (fun x : ℝ ↦ x / T) (T⁻¹) t := by
    simpa using HasDerivAt.div_const (hasDerivAt_id' t) T
  exact h1.smul_const (f.integral T)

/-- The primitive is Lipschitz. -/
theorem lipschitzWith_primitive (f : PeriodicFunction T A) :
    LipschitzWith (2 * ‖f‖₊) fun t ↦ primitive hT f t := by
  refine LipschitzWith.of_dist_le_mul fun t s ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, primitive_apply, primitive_apply]
  have h1 := f.norm_integral_sub_le s t
  have h2 := f.norm_mean_le hT
  have h3 : f.integral t - (t / T) • f.integral T - (f.integral s - (s / T) • f.integral T) =
      f.integral t - f.integral s - (t - s) • mean f := by
    rw [mean_apply, smul_smul, sub_mul, sub_smul, div_eq_mul_inv, div_eq_mul_inv]
    abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (t - s))
  linarith

omit hT in
theorem star_integral (f : PeriodicFunction T A) (t : ℝ) :
    star (f.integral t) = (star f).integral t :=
  ((starL ℝ : A ≃L⋆[ℝ] A).toContinuousLinearMap.intervalIntegral_comp_comm
    (f.intervalIntegrable 0 t)).symm

omit hT in
theorem star_mean (f : PeriodicFunction T A) : star (mean f) = mean (star f) := by
  rw [mean_apply, star_smul, star_trivial (T⁻¹), star_integral, mean_apply]

theorem star_primitive (f : PeriodicFunction T A) :
    star (primitive hT f) = primitive hT (star f) := by
  ext t
  change star (primitive hT f t) = _
  rw [primitive_apply, star_sub, star_smul, star_trivial (t / T), star_integral, star_integral,
    primitive_apply]

end PeriodicFunction

/-! ### The net of local functions -/

namespace LocalNet

open PeriodicFunction

variable {A} {V : Type*} (𝔄 : LocalNet ℂ V A)

/-- **The net of local functions**: the functions with values in the local algebra of a region. -/
def periodic : LocalNet ℂ V (PeriodicFunction T A) where
  region Z :=
    { carrier := {f | ∀ t : ℝ, f t ∈ 𝔄.region Z}
      mul_mem' := fun hf hg t ↦ mul_mem (hf t) (hg t)
      add_mem' := fun hf hg t ↦ add_mem (hf t) (hg t)
      algebraMap_mem' := fun c _ ↦ algebraMap_mem _ c }
  mono _ _ h _ hf t := 𝔄.mono h (hf t)
  commute_of_disjoint _ _ h _ hf _ hg :=
    PeriodicFunction.ext fun t ↦ (𝔄.commute_of_disjoint h (hf t) (hg t)).eq

variable {𝔄} {T} {Z : Finset V}

theorem mem_periodic_iff {f : PeriodicFunction T A} :
    f ∈ (𝔄.periodic T).region Z ↔ ∀ t : ℝ, f t ∈ 𝔄.region Z := Iff.rfl

theorem const_mem {a : A} (ha : a ∈ 𝔄.region Z) : const a ∈ (𝔄.periodic T).region Z := fun _ ↦ ha

variable (hcl : IsClosed (𝔄.region Z : Set A))
include hcl

theorem isClosed_periodic : IsClosed ((𝔄.periodic T).region Z : Set (PeriodicFunction T A)) := by
  have h : ((𝔄.periodic T).region Z : Set (PeriodicFunction T A)) =
      ⋂ t : ℝ, (fun f ↦ eval t f) ⁻¹' (𝔄.region Z : Set A) := by
    ext f
    simp [mem_periodic_iff]
  rw [h]
  exact isClosed_iInter fun t ↦ hcl.preimage (continuous_eval t)

/-- The integral of a local function is local. -/
theorem integral_mem {f : PeriodicFunction T A} (hf : f ∈ (𝔄.periodic T).region Z) (t : ℝ) :
    f.integral t ∈ 𝔄.region Z := by
  let S : Submodule ℝ A := (Subalgebra.toSubmodule (𝔄.region Z)).restrictScalars ℝ
  have hS : IsClosed (S : Set A) := hcl
  have : IsClosed (S : Set A) := hS
  have h := S.mkQL.intervalIntegral_comp_comm (f.intervalIntegrable 0 t)
  have h0 : ∀ x, S.mkQL (f x) = 0 := fun x ↦ (Submodule.Quotient.mk_eq_zero S).mpr (hf x)
  simp only [h0, intervalIntegral.integral_zero] at h
  exact (Submodule.Quotient.mk_eq_zero S).mp h.symm

theorem mean_mem {f : PeriodicFunction T A} (hf : f ∈ (𝔄.periodic T).region Z) :
    mean f ∈ 𝔄.region Z := by
  rw [mean_apply, ← Complex.coe_smul]
  exact (𝔄.region Z).smul_mem (integral_mem hcl hf T) _

theorem primitive_mem (hT : 0 < T) {f : PeriodicFunction T A}
    (hf : f ∈ (𝔄.periodic T).region Z) : primitive hT f ∈ (𝔄.periodic T).region Z := fun t ↦ by
  rw [primitive_apply, ← Complex.coe_smul]
  exact sub_mem (integral_mem hcl hf t) ((𝔄.region Z).smul_mem (integral_mem hcl hf T) _)

end LocalNet

end ManyBody
