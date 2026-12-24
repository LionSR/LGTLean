/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.MultilinearIntegral

/-!
# Integrals of functions with values in a finite-dimensional space without a norm

Linear maps on operators, matrices of such maps, and similar spaces are finite-dimensional complex
vector spaces on which no norm is chosen. The integral of a function `F` with values in such a space
`W` is taken in the coordinates of a basis, `ManyBody.vectorIntegral`; it is determined by
`φ(∫ F dμ) = ∫ φ(F) dμ` for the linear functionals `φ`, and it commutes with all linear maps
(`ManyBody.map_vectorIntegral`). A multilinear expression in functions of independent variables is
integrated variable by variable (`ManyBody.integral_multilinearMap_apply`).

A function `F` has *bounded measurable coordinates* if `φ ∘ F` is bounded and measurable for every
linear functional `φ` (`ManyBody.CoordBounded`). This is preserved by linear and bilinear maps and
by measurable changes of variables, it holds for continuous functions on a compact space, and it
implies the integrability of the coordinates for a finite measure.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory

noncomputable section

namespace ManyBody

variable {X Y : Type*} {W W' W'' : Type*} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
  [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W'] [AddCommGroup W''] [Module ℂ W'']

variable [MeasurableSpace X] [MeasurableSpace Y]

/-! ### Functions with bounded measurable coordinates -/

/-- A function with values in a finite-dimensional space has bounded measurable coordinates. -/
def CoordBounded (F : X → W) : Prop :=
  ∀ φ : Module.Dual ℂ W, Measurable (fun x ↦ φ (F x)) ∧ ∃ C : ℝ, ∀ x, ‖φ (F x)‖ ≤ C

section Bounded

variable {F F' : X → W} {H : X → W'}

omit [FiniteDimensional ℂ W] in
theorem coordBounded_const (w : W) : CoordBounded fun _ : X ↦ w :=
  fun φ ↦ ⟨measurable_const, ‖φ w‖, fun _ ↦ le_rfl⟩

omit [FiniteDimensional ℂ W] in
theorem CoordBounded.comp (hF : CoordBounded F) {f : Y → X} (hf : Measurable f) :
    CoordBounded fun y ↦ F (f y) :=
  fun φ ↦ ⟨(hF φ).1.comp hf, (hF φ).2.imp fun _ hC y ↦ hC (f y)⟩

omit [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] in
theorem CoordBounded.map (hF : CoordBounded F) (L : W →ₗ[ℂ] W') :
    CoordBounded fun x ↦ L (F x) :=
  fun φ ↦ hF (φ ∘ₗ L)

/-- A continuous function on a compact space has bounded measurable coordinates. -/
theorem CoordBounded.of_continuous [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {F : X → W}
    (hF : Continuous F) : CoordBounded F := fun φ ↦ by
  have h : Continuous fun x ↦ φ (F x) :=
    (LinearMap.toContinuousLinearMap φ).continuous.comp hF
  obtain ⟨C, hC⟩ := (isCompact_range h.norm).bddAbove
  exact ⟨h.measurable, C, fun x ↦ hC ⟨x, rfl⟩⟩

omit [FiniteDimensional ℂ W] in
theorem CoordBounded.add (hF : CoordBounded F) (hF' : CoordBounded F') :
    CoordBounded fun x ↦ F x + F' x := fun φ ↦ by
  obtain ⟨h1, C, hC⟩ := hF φ
  obtain ⟨h2, C', hC'⟩ := hF' φ
  simp only [map_add]
  exact ⟨h1.add h2, C + C', fun x ↦ (norm_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩

omit [FiniteDimensional ℂ W] in
theorem CoordBounded.sum {ι : Type*} (t : Finset ι) {F : ι → X → W}
    (hF : ∀ i, CoordBounded (F i)) : CoordBounded fun x ↦ ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact coordBounded_const 0
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a).add ih

omit [FiniteDimensional ℂ W] in
/-- A matrix-valued function has bounded measurable coordinates if its entries do. -/
theorem coordBounded_matrix {I J : Type*} [Finite I] [Finite J] {F : X → Matrix I J W}
    (hF : ∀ i j, CoordBounded fun x ↦ F x i j) : CoordBounded F := by
  classical
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  have h : F = fun x ↦ ∑ i, ∑ j, Matrix.singleLinearMap ℂ i j (F x i j) :=
    funext fun x ↦ Matrix.matrix_eq_sum_single (F x)
  rw [h]
  exact CoordBounded.sum _ fun i ↦ CoordBounded.sum _ fun j ↦ (hF i j).map _

omit [FiniteDimensional ℂ W'] in
/-- A bilinear map of two functions with bounded measurable coordinates. -/
theorem CoordBounded.map₂ (hF : CoordBounded F) (hH : CoordBounded H)
    (B : W →ₗ[ℂ] W' →ₗ[ℂ] W'') : CoordBounded fun x ↦ B (F x) (H x) := by
  intro φ
  let b := Module.finBasis ℂ W
  have h : ∀ x, φ (B (F x) (H x)) = ∑ i, b.coord i (F x) * φ (B (b i) (H x)) := fun x ↦ by
    conv_lhs => rw [← b.sum_repr (F x)]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rfl
  choose C hC using fun i ↦ (hF (b.coord i)).2
  choose C' hC' using fun i ↦ (hH (φ ∘ₗ B (b i))).2
  simp only [h]
  refine ⟨Finset.measurable_fun_sum _ fun i _ ↦ (hF _).1.mul (hH (φ ∘ₗ B (b i))).1,
    ∑ i, C i * C' i, fun x ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)⟩
  rw [norm_mul]
  exact mul_le_mul (hC i x) (hC' i x) (norm_nonneg _) ((norm_nonneg _).trans (hC i x))

omit [FiniteDimensional ℂ W] in
theorem CoordBounded.smul {f : X → ℂ} (hf : CoordBounded f) (hF : CoordBounded F) :
    CoordBounded fun x ↦ f x • F x :=
  hf.map₂ hF (LinearMap.lsmul ℂ W)

theorem CoordBounded.mul {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {F H : X → A} (hF : CoordBounded F) (hH : CoordBounded H) :
    CoordBounded fun x ↦ F x * H x :=
  hF.map₂ hH (LinearMap.mul ℂ A)

theorem CoordBounded.noncommProd {A β : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    {F : β → X → A} (hF : ∀ b, CoordBounded (F b)) (t : Finset β)
    (h : ∀ x, (t : Set β).Pairwise fun a b ↦ Commute (F a x) (F b x)) :
    CoordBounded fun x ↦ t.noncommProd (fun b ↦ F b x) (h x) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.noncommProd_empty]
    exact coordBounded_const 1
  | insert a t ha ih =>
    simp only [Finset.noncommProd_insert_of_notMem t a _ _ ha]
    exact (hF a).mul (ih fun x ↦ (h x).mono (by simp))

end Bounded

/-! ### The integral in coordinates -/

variable {μ : Measure X} {F : X → W}

variable (μ) in
/-- **The integral of a function with values in a finite-dimensional space**, taken in the
coordinates of a basis. -/
def vectorIntegral (F : X → W) : W :=
  (Module.finBasis ℂ W).equivFun.symm (∫ x, (Module.finBasis ℂ W).equivFun (F x) ∂μ)

variable (μ) in
/-- The coordinates of a function are integrable. -/
def CoordIntegrable (F : X → W) : Prop :=
  Integrable (fun x ↦ (Module.finBasis ℂ W).equivFun (F x)) μ

/-- **The integral commutes with linear functionals.** -/
theorem apply_vectorIntegral {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z]
    (hF : CoordIntegrable μ F) (L : W →ₗ[ℂ] Z) : L (vectorIntegral μ F) = ∫ x, L (F x) ∂μ := by
  let e := (Module.finBasis ℂ W).equivFun
  have h := (LinearMap.toContinuousLinearMap (L ∘ₗ e.symm.toLinearMap)).integral_comp_comm hF
  refine h.symm.trans (integral_congr_ae (.of_forall fun x ↦ ?_))
  change L (e.symm (e (F x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem CoordIntegrable.apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (hF : CoordIntegrable μ F) (L : W →ₗ[ℂ] Z) : Integrable (fun x ↦ L (F x)) μ := by
  let e := (Module.finBasis ℂ W).equivFun
  refine ((LinearMap.toContinuousLinearMap (L ∘ₗ e.symm.toLinearMap)).integrable_comp hF).congr
    (.of_forall fun x ↦ ?_)
  change L (e.symm (e (F x))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem CoordIntegrable.map (hF : CoordIntegrable μ F) (L : W →ₗ[ℂ] W') :
    CoordIntegrable μ fun x ↦ L (F x) :=
  hF.apply ((Module.finBasis ℂ W').equivFun.toLinearMap ∘ₗ L)

/-- **The integral commutes with linear maps.** -/
theorem map_vectorIntegral (hF : CoordIntegrable μ F) (L : W →ₗ[ℂ] W') :
    L (vectorIntegral μ F) = vectorIntegral μ fun x ↦ L (F x) := by
  refine (Module.finBasis ℂ W').equivFun.injective ?_
  refine Eq.trans ?_ (LinearEquiv.apply_symm_apply _ _).symm
  exact apply_vectorIntegral hF ((Module.finBasis ℂ W').equivFun.toLinearMap ∘ₗ L)

/-- **The integral of a function with values in a subspace lies in the subspace.** -/
theorem vectorIntegral_mem (hF : CoordIntegrable μ F) (S : Submodule ℂ W) (h : ∀ x, F x ∈ S) :
    vectorIntegral μ F ∈ S := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_vectorIntegral hF,
    show (fun x ↦ S.mkQ (F x)) = 0 from
      funext fun x ↦ (Submodule.Quotient.mk_eq_zero S).mpr (h x)]
  simp [vectorIntegral]

/-- A function with bounded measurable coordinates is integrable for a finite measure. -/
theorem CoordBounded.coordIntegrable [IsFiniteMeasure μ] (hF : CoordBounded F) :
    CoordIntegrable μ F := by
  choose hm C hC using fun i ↦ hF ((Module.finBasis ℂ W).coord i)
  refine Integrable.of_bound (Measurable.of_eval hm).aestronglyMeasurable (∑ i, |C i|)
    (.of_forall fun x ↦ (pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mpr fun i ↦ ?_)
  exact ((hC i x).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i ↦ |C i|) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ i))

/-- A change of variables that preserves the measure. -/
theorem vectorIntegral_comp {f : X ≃ᵐ X} (hf : MeasurePreserving f μ μ) (F : X → W) :
    vectorIntegral μ (fun x ↦ F (f x)) = vectorIntegral μ F :=
  congrArg (Module.finBasis ℂ W).equivFun.symm
    (hf.integral_comp' fun x ↦ (Module.finBasis ℂ W).equivFun (F x))

/-- **A multilinear expression in functions of independent variables is integrated variable by
variable.** -/
theorem integral_multilinearMap_apply {ι : Type*} [Fintype ι] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℂ Z] [CompleteSpace Z] {μ : ι → Measure X}
    [∀ i, SigmaFinite (μ i)] (M : MultilinearMap (.id ℂ) W Z) {F : ∀ i, X → W i}
    (hF : ∀ i, CoordIntegrable (μ i) (F i)) :
    ∫ g, M (fun i ↦ F i (g i)) ∂Measure.pi μ = M fun i ↦ vectorIntegral (μ i) (F i) := by
  let e : ∀ i, W i ≃ₗ[ℂ] (Fin (Module.finrank ℂ (W i)) → ℂ) := fun i ↦
    (Module.finBasis ℂ (W i)).equivFun
  have h := integral_multilinearMap (M.compLinearMap fun i ↦ (e i).symm.toLinearMap)
    (f := fun i x ↦ e i (F i x)) hF
  refine Eq.trans (integral_congr_ae (.of_forall fun g ↦ ?_)) h
  change _ = M fun i ↦ (e i).symm (e i (F i (g i)))
  simp only [LinearEquiv.symm_apply_apply]

end ManyBody

end
