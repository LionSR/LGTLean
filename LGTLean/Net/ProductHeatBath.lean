/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Tactic

/-!
# Heat-bath forms on a compact spin space

The reference law is a product of probability measures. A continuous strictly positive weight
tilts it. On continuous real functions the conditional expectations given the spins outside a
region are explicit integrals. The squared distance to the range is an unnormalized Dirichlet
form. In particular, multiplying the weight by a constant multiplies all the forms by that same
constant. This lets one compare weights without introducing ratios of partition functions.

`Weight.energy_le_scan` compares the form for a block to the forms for its parts by moving a cut
from one end to the other. The estimate grows linearly with the number of parts and quadratically
with the largest weight ratio across a cut. It needs no lower bound on the mass of a single spin.

This interface belongs with the finite matrix heat baths in QICLean when the two move there.
-/

noncomputable section

open Finset MeasureTheory

namespace LGT.HeatBath

variable {E G : Type*} [TopologicalSpace G]

/-- Changing the spins in `A` has no effect on `f`. -/
abbrev Off (A : Finset E) (f : C(E → G, ℝ)) : Prop := DependsOn f (↑A : Set E)ᶜ

namespace Off

variable {A B : Finset E} {f g : C(E → G, ℝ)}

theorem subset (hf : Off A f) (h : B ⊆ A) : Off B f :=
  fun _ _ hxy ↦ hf fun i hi ↦ hxy i fun h' ↦ hi (h h')

theorem mul (hf : Off A f) (hg : Off A g) : Off A (f * g) := by
  intro x y h
  rw [mul_apply, mul_apply, hf h, hg h]

theorem sub (hf : Off A f) (hg : Off A g) : Off A (f - g) := by
  intro x y h
  rw [sub_apply, sub_apply, hf h, hg h]

theorem prod {ι : Type*} {s : Finset ι} {u : ι → C(E → G, ℝ)}
    (h : ∀ i ∈ s, Off A (u i)) : Off A (∏ i ∈ s, u i) := by
  intro x y hxy
  simp only [prod_apply]
  exact prod_congr rfl fun i hi ↦ h i hi hxy

theorem zero (A : Finset E) : Off A (0 : C(E → G, ℝ)) := fun _ _ _ ↦ rfl

theorem one (A : Finset E) : Off A (1 : C(E → G, ℝ)) := fun _ _ _ ↦ rfl

theorem union [DecidableEq E] (hf : Off A f) (hf' : Off B f) : Off (A ∪ B) f := by
  intro x y hxy
  refine (hf (x := x) (y := A.piecewise y x) fun i hi ↦
    (piecewise_eq_of_notMem _ _ _ hi).symm).trans (hf' fun i hi ↦ ?_)
  by_cases ha : i ∈ A
  · exact piecewise_eq_of_mem _ _ _ ha
  · rw [piecewise_eq_of_notMem _ _ _ ha]
    exact hxy i fun h ↦ (mem_union.mp h).elim ha hi

end Off

/-- A positive continuous Boltzmann weight. -/
structure Weight (E G : Type*) [TopologicalSpace G] where
  /-- The density with respect to the reference product law. -/
  val : C(E → G, ℝ)
  /-- Strict positivity includes every boundary condition. -/
  pos : ∀ x, 0 < val x

variable [DecidableEq E]

private theorem continuous_piecewise {X : Type*} [TopologicalSpace X] (A : Finset E)
    {f g : X → E → G} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x ↦ A.piecewise (f x) (g x) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i ∈ A
  · simpa only [piecewise_eq_of_mem _ _ _ hi] using!
      (show Continuous fun x ↦ f x i from (continuous_apply i).comp hf)
  · simpa only [piecewise_eq_of_notMem _ _ _ hi] using!
      (show Continuous fun x ↦ g x i from (continuous_apply i).comp hg)

private theorem integrable_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : E → Measure G) [∀ e, IsProbabilityMeasure (μ e)]

/-- Average over the variables in `A` with the reference law. -/
def resample (A : Finset E) : C(E → G, ℝ) →ₗ[ℝ] C(E → G, ℝ) where
  toFun f := ⟨fun x ↦ ∫ y, f (A.piecewise y x) ∂Measure.pi μ, by
    have h := continuous_parametric_integral_of_continuous (μ := Measure.pi μ)
      (f := fun x y ↦ f (A.piecewise y x))
      (f.continuous.comp (continuous_piecewise A continuous_snd continuous_fst)) isCompact_univ
    simpa using h⟩
  map_add' f g := by
    ext x
    exact integral_add
      (integrable_continuous (f.continuous.comp
        (continuous_piecewise A continuous_id continuous_const)))
      (integrable_continuous (g.continuous.comp
        (continuous_piecewise A continuous_id continuous_const)))
  map_smul' c f := by
    ext x
    exact integral_const_mul c _

theorem resample_apply (A : Finset E) (f : C(E → G, ℝ)) (x : E → G) :
    resample μ A f x = ∫ y, f (A.piecewise y x) ∂Measure.pi μ := rfl

theorem resample_off (A : Finset E) (f : C(E → G, ℝ)) : Off A (resample μ A f) := by
  intro x y h
  refine integral_congr_ae (.of_forall fun z ↦ congrArg f (funext fun e ↦ ?_))
  by_cases he : e ∈ A
  · simp [he]
  · simp [he, h e he]

theorem resample_mul {A : Finset E} {f : C(E → G, ℝ)} (hf : Off A f)
    (g : C(E → G, ℝ)) : resample μ A (f * g) = f * resample μ A g := by
  ext x
  have h (y : E → G) : f (A.piecewise y x) = f x :=
    hf fun _ he ↦ piecewise_eq_of_notMem _ _ _ he
  simp only [resample_apply, mul_apply, h, integral_const_mul]

theorem resample_fixed {A : Finset E} {f : C(E → G, ℝ)} (hf : Off A f) :
    resample μ A f = f := by
  ext x
  have h (y : E → G) : f (A.piecewise y x) = f x :=
    hf fun _ he ↦ piecewise_eq_of_notMem _ _ _ he
  simp [resample_apply, h]

theorem resample_mono (A : Finset E) : Monotone (resample μ A) := by
  intro f g h x
  exact integral_mono
    (integrable_continuous (f.continuous.comp
        (continuous_piecewise A continuous_id continuous_const)))
    (integrable_continuous (g.continuous.comp
        (continuous_piecewise A continuous_id continuous_const)))
    (fun _ ↦ h _)

omit [T2Space G] in
private theorem integral_piecewise (A : Finset E) (f : C(E → G, ℝ)) :
    ∫ x, ∫ y, f (A.piecewise y x) ∂Measure.pi μ ∂Measure.pi μ =
      ∫ x, f x ∂Measure.pi μ := by
  have h : MeasurePreserving (fun p : (E → G) × (E → G) ↦ A.piecewise p.2 p.1)
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
    have hm : ∀ i, MeasurePreserving (fun p : G × G ↦ if i ∈ A then p.2 else p.1)
        ((μ i).prod (μ i)) (μ i) := by
      intro i
      by_cases hi : i ∈ A
      · simpa [hi] using (measurePreserving_snd (μ := μ i) (ν := μ i))
      · simpa [hi] using (measurePreserving_fst (μ := μ i) (ν := μ i))
    exact (measurePreserving_pi _ _ hm).comp
      (measurePreserving_arrowProdEquivProdArrow G G E μ μ).symm
  refine (integral_prod _ (integrable_continuous (f.continuous.comp
    (continuous_piecewise A continuous_snd continuous_fst)))).symm.trans ?_
  refine (integral_map h.measurable.aemeasurable f.continuous.aestronglyMeasurable).symm.trans ?_
  rw [h.map_eq]

theorem resample_resample (A B : Finset E) (f : C(E → G, ℝ)) :
    resample μ A (resample μ B f) = resample μ (A ∪ B) f := by
  ext x
  have h (y z : E → G) : B.piecewise z (A.piecewise y x) =
      (A ∪ B).piecewise (B.piecewise z y) x := by
    ext i
    by_cases hi : i ∈ A <;> by_cases hi' : i ∈ B <;> simp [hi, hi']
  simp only [resample_apply, h]
  exact integral_piecewise μ B ⟨fun y ↦ f ((A ∪ B).piecewise y x),
    f.continuous.comp (continuous_piecewise _ continuous_id continuous_const)⟩

theorem resample_off_of_off (A : Finset E) {B : Finset E} {f : C(E → G, ℝ)} (hf : Off B f) :
    Off B (resample μ A f) := by
  have h : resample μ B (resample μ A f) = resample μ A f := by
    rw [resample_resample, union_comm, ← resample_resample, resample_fixed μ hf]
  exact h ▸ resample_off μ B (resample μ A f)

/-- The reference mean, as a linear functional on continuous observables. -/
def mean : C(E → G, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f x ∂Measure.pi μ
  map_add' f g := integral_add (integrable_continuous f.continuous)
    (integrable_continuous g.continuous)
  map_smul' c f := integral_const_mul c f

omit [DecidableEq E] [T2Space G] in
theorem mean_mono : Monotone (mean μ) :=
  fun f g h ↦ integral_mono (integrable_continuous f.continuous)
    (integrable_continuous g.continuous) h

theorem mean_resample (A : Finset E) (f : C(E → G, ℝ)) :
    mean μ (resample μ A f) = mean μ f := integral_piecewise μ A f

namespace Weight

variable (W : Weight E G) (A : Finset E) (f : C(E → G, ℝ))

/-- Integration over a region leaves a positive weight on its complement. -/
def marginal : Weight E G where
  val := resample μ A W.val
  pos x := by
    rw [resample_apply]
    apply (integral_pos_iff_support_of_nonneg (fun _ ↦ (W.pos _).le)
      (integrable_continuous (W.val.continuous.comp
        (continuous_piecewise A continuous_id continuous_const)))).mpr
    have h : Function.support (fun y ↦ W.val (A.piecewise y x)) = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ (W.pos _).ne'
    simpa only [id_eq, h, measure_univ] using (one_pos : (0 : ENNReal) < 1)

/-- Conditional expectation for the weighted product, given the configuration outside `A`. -/
def proj : C(E → G, ℝ) →ₗ[ℝ] C(E → G, ℝ) where
  toFun f := ⟨fun x ↦ resample μ A (W.val * f) x / resample μ A W.val x,
    (resample μ A _).continuous.div (resample μ A _).continuous fun x ↦
      ((W.marginal μ A).pos x).ne'⟩
  map_add' f g := by
    ext x
    simp only [mul_add, map_add, ContinuousMap.coe_mk, add_apply, add_div]
  map_smul' c f := by
    ext x
    simp only [mul_smul_comm, map_smul, RingHom.id_apply, ContinuousMap.coe_mk, smul_apply,
      smul_eq_mul, mul_div_assoc]

theorem proj_apply (x : E → G) :
    W.proj μ A f x = resample μ A (W.val * f) x / resample μ A W.val x := rfl

theorem proj_off : Off A (W.proj μ A f) := by
  intro x y h
  rw [proj_apply, proj_apply, resample_off μ A _ h, resample_off μ A _ h]

theorem proj_mul_resample :
    W.proj μ A f * resample μ A W.val = resample μ A (W.val * f) := by
  ext x
  rw [mul_apply, proj_apply]
  exact div_mul_cancel₀ _ ((W.marginal μ A).pos x).ne'

/-- A characterization that involves no division. -/
theorem proj_eq {g : C(E → G, ℝ)} (hg : Off A g)
    (h : resample μ A (W.val * f) = resample μ A (W.val * g)) : W.proj μ A f = g := by
  ext x
  rw [proj_apply, h, mul_comm W.val g, resample_mul μ hg, mul_apply]
  exact mul_div_cancel_right₀ _ ((W.marginal μ A).pos x).ne'

theorem resample_proj :
    resample μ A (W.val * W.proj μ A f) = resample μ A (W.val * f) := by
  rw [mul_comm W.val (W.proj μ A f), resample_mul μ (W.proj_off μ A f), proj_mul_resample]

variable {A f} {B : Finset E}

theorem proj_fixed (hf : Off A f) : W.proj μ A f = f := W.proj_eq μ A f hf rfl

@[simp] theorem proj_empty (f : C(E → G, ℝ)) : W.proj μ ∅ f = f :=
  W.proj_fixed μ fun _ _ h ↦ congrArg f (funext fun i ↦ h i (by simp))

theorem proj_proj (h : A ⊆ B) (f : C(E → G, ℝ)) :
    W.proj μ B (W.proj μ A f) = W.proj μ B f := by
  apply W.proj_eq μ _ _ (W.proj_off μ B f)
  have ht (g : C(E → G, ℝ)) : resample μ B (resample μ A g) = resample μ B g := by
    rw [resample_resample, union_eq_left.mpr h]
  rw [resample_proj, ← ht (W.val * W.proj μ A f), resample_proj, ht]

/-- The unnormalized squared `L²` norm. -/
def sq (f : C(E → G, ℝ)) : ℝ := mean μ (W.val * f ^ 2)

/-- Integrating out variables ignored by the test function preserves its second moment. -/
theorem sq_marginal {f : C(E → G, ℝ)} (hf : Off A f) :
    (W.marginal μ A).sq μ f = W.sq μ f := by
  rw [sq, sq, ← mean_resample μ A (W.val * _), mul_comm W.val, pow_two,
    resample_mul μ (hf.mul hf), mul_comm]
  rfl

/-- The heat-bath form for a region. -/
def energy (A : Finset E) (f : C(E → G, ℝ)) : ℝ := W.sq μ (f - W.proj μ A f)

omit [DecidableEq E] [T2Space G] in
theorem sq_nonneg (f : C(E → G, ℝ)) : 0 ≤ W.sq μ f := by
  refine (map_zero (mean μ)).symm.le.trans (mean_mono μ fun x ↦ ?_)
  exact mul_nonneg (W.pos x).le (_root_.sq_nonneg (f x))

/-- Integrating out unused coordinates in the updated region does not change
the conditional projection. -/
theorem proj_marginal (h : B ⊆ A) (hf : Off B f) :
    (W.marginal μ B).proj μ A f = W.proj μ A f := by
  ext x
  rw [proj_apply, proj_apply]
  have he : (W.marginal μ B).val * f = resample μ B (W.val * f) := by
    rw [mul_comm W.val, resample_mul μ hf, mul_comm]
    rfl
  rw [he, resample_resample, union_eq_left.mpr h]
  change _ / resample μ A (resample μ B W.val) x = _
  rw [resample_resample, union_eq_left.mpr h]

theorem energy_marginal (h : B ⊆ A) (hf : Off B f) :
    (W.marginal μ B).energy μ A f = W.energy μ A f := by
  rw [energy, energy, W.proj_marginal μ h hf]
  exact W.sq_marginal μ (hf.sub ((W.proj_off μ A f).subset h))
theorem energy_nonneg (A : Finset E) (f : C(E → G, ℝ)) : 0 ≤ W.energy μ A f :=
  W.sq_nonneg μ _

omit [DecidableEq E] [T2Space G] in
@[simp] theorem sq_zero : W.sq μ 0 = 0 := by simp [sq]

@[simp] theorem energy_empty (f : C(E → G, ℝ)) : W.energy μ ∅ f = 0 := by simp [energy]

theorem resample_orthogonal (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : Off A g) :
    resample μ A (W.val * ((f - W.proj μ A f) * g)) = 0 := by
  rw [show W.val * ((f - W.proj μ A f) * g) =
      g * (W.val * f - W.val * W.proj μ A f) by ring,
    resample_mul μ hg, map_sub, resample_proj, sub_self, mul_zero]

/-- Pointwise conditional Pythagoras, before integrating over the exterior. -/
theorem resample_pythagoras (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : Off A g) :
    resample μ A (W.val * (f - W.proj μ A f) ^ 2) +
      resample μ A (W.val * (W.proj μ A f - g) ^ 2) = resample μ A (W.val * (f - g) ^ 2) := by
  have h := W.resample_orthogonal μ f ((W.proj_off μ A f).sub hg)
  rw [show W.val * (f - g) ^ 2 =
    W.val * (f - W.proj μ A f) ^ 2 + W.val * (W.proj μ A f - g) ^ 2 +
      (W.val * ((f - W.proj μ A f) * (W.proj μ A f - g)) +
       W.val * ((f - W.proj μ A f) * (W.proj μ A f - g))) by ring,
    map_add, map_add, map_add, h, add_zero, add_zero]

theorem orthogonal (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : Off A g) :
    mean μ (W.val * ((f - W.proj μ A f) * g)) = 0 := by
  rw [← mean_resample μ A, W.resample_orthogonal μ f hg, map_zero]

/-- The projection minimizes the error among observables off the region. -/
theorem pythagoras (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : Off A g) :
    W.energy μ A f + W.sq μ (W.proj μ A f - g) = W.sq μ (f - g) := by
  simpa only [energy, sq, map_add, mean_resample] using
    congrArg (mean μ) (W.resample_pythagoras μ f hg)

theorem energy_le (f : C(E → G, ℝ)) {g : C(E → G, ℝ)} (hg : Off A g) :
    W.energy μ A f ≤ W.sq μ (f - g) :=
  (le_add_of_nonneg_right (W.sq_nonneg μ _)).trans (W.pythagoras μ f hg).le

theorem energy_add_sq_proj (A : Finset E) (f : C(E → G, ℝ)) :
    W.energy μ A f + W.sq μ (W.proj μ A f) = W.sq μ f := by
  simpa using W.pythagoras μ f (Off.zero A)

theorem sq_proj_le (A : Finset E) (f : C(E → G, ℝ)) :
    W.sq μ (W.proj μ A f) ≤ W.sq μ f :=
  (le_add_of_nonneg_left (W.energy_nonneg μ A f)).trans (W.energy_add_sq_proj μ A f).le

theorem energy_add_energy_proj (h : A ⊆ B) (f : C(E → G, ℝ)) :
    W.energy μ A f + W.energy μ B (W.proj μ A f) = W.energy μ B f := by
  have hg := (W.proj_off μ B f).subset h
  change _ + W.sq μ (W.proj μ A f - W.proj μ B (W.proj μ A f)) = _
  rw [W.proj_proj μ h]
  exact W.pythagoras μ f hg

theorem energy_mono (h : A ⊆ B) (f : C(E → G, ℝ)) :
    W.energy μ A f ≤ W.energy μ B f :=
  (le_add_of_nonneg_right (W.energy_nonneg μ _ _)).trans (W.energy_add_energy_proj μ h f).le

omit [DecidableEq E] [T2Space G] in
theorem sq_le_mul {U : Weight E G} {r : ℝ} (h : ∀ x, W.val x ≤ r * U.val x)
    (f : C(E → G, ℝ)) : W.sq μ f ≤ r * U.sq μ f := by
  change _ ≤ r • mean μ (U.val * f ^ 2)
  rw [← map_smul]
  refine mean_mono μ fun x ↦ ?_
  change W.val x * (f x) ^ 2 ≤ r * (U.val x * (f x) ^ 2)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (_root_.sq_nonneg _)

theorem energy_le_mul {U : Weight E G} {r : ℝ} (h : ∀ x, W.val x ≤ r * U.val x)
    (A : Finset E) (f : C(E → G, ℝ)) : W.energy μ A f ≤ r * U.energy μ A f :=
  (W.energy_le μ f (U.proj_off μ A f)).trans (W.sq_le_mul μ h _)

omit [DecidableEq E] [T2Space G] in
theorem sq_sum_le {ι : Type*} (s : Finset ι) (g : ι → C(E → G, ℝ)) :
    W.sq μ (∑ i ∈ s, g i) ≤ #s * ∑ i ∈ s, W.sq μ (g i) := by
  simp only [sq, ← map_sum]
  change _ ≤ (#s : ℝ) • mean μ _
  rw [← map_smul, ← mul_sum]
  refine mean_mono μ (ContinuousMap.le_def.mpr fun x ↦ ?_)
  simp only [smul_apply, smul_eq_mul, mul_apply, pow_apply, sum_apply]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (W.pos x).le

omit [DecidableEq E] [T2Space G] in
theorem sq_sub_le (f g : C(E → G, ℝ)) :
    W.sq μ (f - g) ≤ 2 * (W.sq μ f + W.sq μ g) := by
  simp only [sq, ← map_add]
  rw [two_mul, ← map_add]
  refine mean_mono μ (ContinuousMap.le_def.mpr fun x ↦ ?_)
  simp only [add_apply, mul_apply, pow_apply, sub_apply]
  nlinarith [mul_nonneg (W.pos x).le (_root_.sq_nonneg (f x + g x))]

/-! ### A cut in the interaction -/

/-- At fixed exterior spins the weight factors between `A` and `B`, up to a factor in `[1,r]`.
Neither factor needs uniform bounds. For a nearest-neighbour chain only one bond crosses a cut. -/
def Cut (A B : Finset E) (r : ℝ) : Prop :=
  ∃ L D : Weight E G, Off B L.val ∧ Off A D.val ∧
    ∀ x, L.val x * D.val x ≤ W.val x ∧ W.val x ≤ r * (L.val x * D.val x)

variable {W} {r : ℝ}

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem Cut.subset {A' B' : Finset E} (h : W.Cut A B r) (ha : A' ⊆ A) (hb : B' ⊆ B) :
    W.Cut A' B' r := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  exact ⟨L, D, hL.subset hb, hD.subset ha, hw⟩

omit [Fintype E] [DecidableEq E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
theorem Cut.symm (h : W.Cut A B r) : W.Cut B A r := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  exact ⟨D, L, hD, hL, fun x ↦ by rw [mul_comm (D.val x)]; exact hw x⟩

omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A prescribed splitting of a product into left and right factors, with at most
`n` exceptions. The choice of left factor matters for successive cuts in a scan. -/
theorem cut_with_left_factor {ι : Type*} (I D : Finset ι) {n : ℕ} (hD : #D ≤ n)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hoff : Off (A ∪ B) u)
    {φ : ι → C(E → G, ℝ)} (hw : W.val = u * ∏ i ∈ I, φ i)
    (hr : 1 ≤ r) {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ φ i x ∧ φ i x ≤ r * a i)
    (P : ι → Prop) [DecidablePred P] (hp : ∀ i ∈ I, P i → i ∉ D ∧ Off B (φ i))
    (hs : ∀ i ∈ I, i ∉ D → ¬ P i → Off A (φ i)) :
    ∃ L R : Weight E G, L.val = u * ∏ i ∈ I.filter P, φ i ∧ Off B L.val ∧ Off A R.val ∧
      ∀ x, L.val x * R.val x ≤ W.val x ∧ W.val x ≤ r ^ n * (L.val x * R.val x) := by
  classical
  let J := I ∩ D
  let L := (I \ J).filter P
  let R := (I \ J).filter fun i ↦ ¬ P i
  have hj : J ⊆ I := inter_subset_left
  have hL : L ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hR : R ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hpos (s : Finset ι) (h : s ⊆ I) (x : E → G) : 0 < (∏ i ∈ s, φ i) x := by
    rw [prod_apply]
    exact prod_pos fun i hi ↦ (ha i (h hi)).trans_le (hb i (h hi) x).1
  let c := ∏ i ∈ J, a i
  have hc : 0 < c := prod_pos fun i hi ↦ ha i (hj hi)
  let g := u * ∏ i ∈ L, φ i
  let t := ∏ i ∈ R, φ i
  have hg (x : E → G) : 0 < g x := mul_pos (hu x) (hpos L hL x)
  have hgo : Off B g := (hoff.subset subset_union_right).mul
    (Off.prod fun i hi ↦ (hp i (hL hi) (mem_filter.mp hi).2).2)
  have hto : Off A t := by
    refine Off.prod fun i hi ↦ ?_
    have him := mem_filter.mp hi
    have hii := hR hi
    exact hs i hii (fun he ↦ (mem_sdiff.mp him.1).2 (mem_inter.mpr ⟨hii, he⟩)) him.2
  have heq : L = I.filter P := by
    ext i
    simp only [L, J, mem_filter, mem_sdiff, mem_inter]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, fun hi ↦ (hp i h.1 h.2).1 hi.2⟩, h.2⟩⟩
  refine ⟨⟨g, hg⟩, ⟨c • t, fun x ↦ mul_pos hc (hpos R hR x)⟩, ?_, hgo, ?_, fun x ↦ ?_⟩
  · change g = _
    rw [← heq]
  · intro x y h
    rw [smul_apply, smul_apply, hto h]
  have split : W.val = g * t * ∏ i ∈ J, φ i := by
    have h : (∏ i ∈ L, φ i) * ∏ i ∈ R, φ i = ∏ i ∈ I \ J, φ i :=
      prod_filter_mul_prod_filter_not _ _ _
    unfold g t
    rw [mul_assoc u, h, mul_assoc u, prod_sdiff hj, hw]
  have hlo : c ≤ ∏ i ∈ J, φ i x :=
    prod_le_prod₀ (fun i hi ↦ (ha i (hj hi)).le) fun i hi ↦ (hb i (hj hi) x).1
  have hhi : ∏ i ∈ J, φ i x ≤ r ^ n * c := by
    refine (prod_le_prod₀ (fun i hi ↦ ((ha i (hj hi)).trans_le (hb i (hj hi) x).1).le)
      (fun i hi ↦ (hb i (hj hi) x).2)).trans ?_
    rw [prod_mul_distrib, prod_const]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hr ((card_le_card inter_subset_right).trans hD)) hc.le
  have hgt : 0 < g x * t x := mul_pos (hg x) (hpos R hR x)
  change g x * (c * t x) ≤ W.val x ∧ W.val x ≤ r ^ n * (g x * (c * t x))
  have hx : W.val x = g x * t x * ∏ i ∈ J, φ i x := by
    rw [split, ← prod_apply]
    rfl
  rw [hx]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hlo hgt.le,
    mul_le_mul_of_nonneg_left hhi hgt.le]

omit [Fintype E] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- If all but at most `n` factors depend on at most one side of a cut, then the ratio
across the cut is at most `r^n`. The factor off the whole region may be arbitrary. -/
theorem cut_of_product {ι : Type*} (I D : Finset ι) {n : ℕ} (hD : #D ≤ n)
    {u : C(E → G, ℝ)} (hu : ∀ x, 0 < u x) (hoff : Off (A ∪ B) u)
    {φ : ι → C(E → G, ℝ)} (hw : W.val = u * ∏ i ∈ I, φ i)
    (hr : 1 ≤ r) {a : ι → ℝ} (ha : ∀ i ∈ I, 0 < a i)
    (hb : ∀ i ∈ I, ∀ x, a i ≤ φ i x ∧ φ i x ≤ r * a i)
    (hs : ∀ i ∈ I, i ∉ D → Off A (φ i) ∨ Off B (φ i)) : W.Cut A B (r ^ n) := by
  classical
  obtain ⟨L, R, _, hL, hR, hw⟩ := cut_with_left_factor I D hD hu hoff hw hr ha hb
    (fun i ↦ i ∉ D ∧ Off B (φ i)) (fun _ _ h ↦ h)
    (fun i hi hd h ↦ (hs i hi hd).resolve_right fun h' ↦ h ⟨hd, h'⟩)
  exact ⟨L, R, hL, hR, hw⟩

/-- An exterior factor cancels from the conditional distribution. -/
theorem proj_of_factor {L : Weight E G} {d : C(E → G, ℝ)} (hd : Off A d)
    (hw : W.val = d * L.val) (f : C(E → G, ℝ)) : W.proj μ A f = L.proj μ A f := by
  apply W.proj_eq μ _ _ (L.proj_off μ A f)
  rw [hw, mul_assoc, mul_assoc d, resample_mul μ hd, resample_mul μ hd, L.resample_proj μ]

/-- Conditional independence across an exact cut. -/
theorem Cut.proj_off (h : W.Cut A B 1) (hf : Off B f) : Off B (W.proj μ A f) := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  have hW : W.val = D.val * L.val := by
    ext x
    rw [mul_apply, mul_comm]
    exact le_antisymm (by simpa using (hw x).2) (hw x).1
  rw [proj_of_factor μ hD hW]
  intro x y h
  rw [proj_apply, proj_apply, resample_off_of_off μ A (hL.mul hf) h,
    resample_off_of_off μ A hL h]

/-! ### Passing a cut across a block -/

/-- Replace the spins in `A` by an independent sample of their marginal on `A ∪ B`.
For this operator the right side of the cut is forgotten when sampling the left side. -/
def replace (W : Weight E G) (A B : Finset E) : C(E → G, ℝ) →ₗ[ℝ] C(E → G, ℝ) :=
  (W.marginal μ B).proj μ A

theorem replace_end (W : Weight E G) (A : Finset E) (f : C(E → G, ℝ)) :
    W.replace μ A ∅ f = W.proj μ A f := by
  have he : W.marginal μ ∅ = W := by
    have h : resample μ ∅ W.val = W.val :=
      resample_fixed μ fun _ _ h ↦ congrArg W.val (funext fun i ↦ h i (by simp))
    simp only [marginal, h]
  rw [replace, he]

theorem replace_move {D : Finset E} (W : Weight E G) (A B : Finset E) (hf : Off D f) :
    W.replace μ (A ∪ D) B f = W.replace μ A (D ∪ B) f := by
  ext x
  simp only [replace, proj_apply, marginal, ← resample_resample μ A D, mul_comm _ f,
    resample_mul μ hf, resample_resample μ D B]

/-- The squared operator norm of independent replacement is at most `r²`. Tilt the product
of the two sides so its conditional law on the left is the true left marginal. -/
theorem Cut.sq_replace_le (h : W.Cut A B r) (hr : 0 ≤ r) (f : C(E → G, ℝ)) :
    W.sq μ (W.replace μ A B f) ≤ r ^ 2 * W.sq μ f := by
  obtain ⟨L, D, hL, hD, hw⟩ := h
  let M := D.marginal μ B
  let N := W.marginal μ B
  let d : C(E → G, ℝ) := ⟨fun x ↦ D.val x / M.val x,
    D.val.continuous.div M.val.continuous fun x ↦ (M.pos x).ne'⟩
  have hd : Off A d := by
    intro x y h
    change D.val x / resample μ B D.val x = D.val y / resample μ B D.val y
    rw [hD h, resample_off_of_off μ B hD h]
  let U : Weight E G := ⟨d * N.val,
    fun x ↦ mul_pos (div_pos (D.pos x) (M.pos x)) (N.pos x)⟩
  have h₁ : L.val * M.val ≤ N.val := by
    change L.val * resample μ B D.val ≤ resample μ B W.val
    rw [← resample_mul μ hL]
    exact resample_mono μ B fun x ↦ (hw x).1
  have h₂ : N.val ≤ r • (L.val * M.val) := by
    change resample μ B W.val ≤ r • (L.val * resample μ B D.val)
    rw [← resample_mul μ hL, ← map_smul]
    exact resample_mono μ B fun x ↦ (hw x).2
  have hmul (x : E → G) : d x * (L.val x * M.val x) = L.val x * D.val x := by
    change D.val x / M.val x * _ = _
    field_simp [(M.pos x).ne']
  have hd0 (x : E → G) : 0 ≤ d x := (div_pos (D.pos x) (M.pos x)).le
  have hWU (x : E → G) : W.val x ≤ r * U.val x := by
    apply (hw x).2.trans
    rw [← hmul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h₁ x) (hd0 x)) hr
  have hUW (x : E → G) : U.val x ≤ r * W.val x := by
    refine le_trans (mul_le_mul_of_nonneg_left (h₂ x) (hd0 x)) ?_
    change d x * (r * (L.val x * M.val x)) ≤ _
    rw [mul_left_comm, hmul]
    exact mul_le_mul_of_nonneg_left (hw x).1 hr
  have hp : U.proj μ A f = W.replace μ A B f :=
    proj_of_factor μ (L := N) hd rfl f
  rw [← hp, pow_two r, mul_assoc]
  exact (W.sq_le_mul μ hWU _).trans (mul_le_mul_of_nonneg_left
    ((U.sq_proj_le μ A f).trans (U.sq_le_mul μ hUW _)) hr)

/-- Interpolate between the identity and any operator with output independent of the region.
If two successive maps agree on observables independent of the current block, their
difference is controlled by its heat-bath form. The endpoint need not be a Gibbs mean. -/
theorem energy_le_interpolation (W : Weight E G) {n : ℕ} (S : ℕ → Finset E)
    (T : ℕ → C(E → G, ℝ) →ₗ[ℝ] C(E → G, ℝ)) {b : ℝ}
    (hb : ∀ k ≤ n, ∀ g, W.sq μ (T k g) ≤ b * W.sq μ g)
    (hm : ∀ k < n, ∀ g, Off (S k) g → T (k + 1) g = T k g)
    (f : C(E → G, ℝ)) (h₀ : T 0 f = f) (hn : Off A (T n f)) :
    W.energy μ A f ≤ 4 * n * b * ∑ i ∈ range n, W.energy μ (S i) f := by
  have hstep (i : ℕ) (hi : i ∈ range n) :
      W.sq μ (T i f - T (i + 1) f) ≤ 4 * b * W.energy μ (S i) f := by
    have hi := mem_range.mp hi
    set g := W.proj μ (S i) f
    have he := hm i hi g (W.proj_off μ (S i) f)
    have ht : T i f - T (i + 1) f = T i (f - g) - T (i + 1) (f - g) := by
      rw [map_sub, map_sub, he]
      abel
    rw [ht]
    refine (W.sq_sub_le μ _ _).trans ?_
    have h₁ := hb i hi.le (f - g)
    have h₂ := hb (i + 1) hi (f - g)
    exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)).trans
      (by change _ ≤ 4 * b * W.sq μ (f - g); exact le_of_eq (by ring))
  have hsum := W.sq_sum_le μ (range n) fun i ↦ T i f - T (i + 1) f
  rw [sum_range_sub' (fun i ↦ T i f), h₀, card_range] at hsum
  refine (W.energy_le μ f hn).trans (hsum.trans
    ((mul_le_mul_of_nonneg_left (sum_le_sum hstep) (Nat.cast_nonneg _)).trans ?_))
  rw [← mul_sum]
  exact le_of_eq (by ring)

/-- A finite scan with a bound on the interaction across each cut. The interpolating operators
sample an entire prefix from its marginal. On a function independent of the next block they
agree exactly. There is no factor from the minimum mass of a spin. -/
theorem energy_le_scan (W : Weight E G) {r : ℝ} (hr : 0 ≤ r) {n : ℕ}
    (L D S : ℕ → Finset E) (hL : L 0 = ∅) (hD : D n = ∅)
    (hl : ∀ i < n, L (i + 1) = L i ∪ S i) (hd : ∀ i < n, D i = S i ∪ D (i + 1))
    (hc : ∀ i ≤ n, W.Cut (L i) (D i) r) (f : C(E → G, ℝ)) :
    W.energy μ (L n) f ≤ 4 * n * r ^ 2 * ∑ i ∈ range n, W.energy μ (S i) f := by
  apply W.energy_le_interpolation μ S (fun i ↦ W.replace μ (L i) (D i))
    (fun i hi g ↦ (hc i hi).sq_replace_le μ hr g) _ f
  · simp [hL, replace]
  · rw [hD, replace_end]
    exact W.proj_off μ _ _
  · intro i hi g hg
    rw [hl i hi, hd i hi, replace_move μ W _ _ hg]

end Weight
end LGT.HeatBath
