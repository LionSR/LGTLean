/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.Matrix

/-!
# Averages over a compact group in a vector space without topology

Setting: a measure `μ` on a space `K`, usually the Haar measure of a compact group, and a complex
vector space `𝓐` without a topology, for instance a space of polynomials on which the group acts.
A vector `Y` is called the average of `φ : K → 𝓐` if `∫ ℓ(φ(k)) dμ(k) = ℓ(Y)` for every linear
functional `ℓ` on `𝓐`, all integrands being integrable (`LGT.IsAverage`).

The average is unique. It exists if `K` is compact and `φ` is a finite combination `∑ c_i(k) w_i`
of vectors with continuous coefficients (`LGT.expansions`), and it lies in every subspace that
contains the `w_i`.

The last theorem concerns two continuous matrix representations `Q` and `R` of a compact group:
the matrix with the entries `∫ Q(k)_{yb} R(k⁻¹)_{ax} dk` is an intertwiner from `R` to `Q`.

## Main definitions

* `LGT.IsAverage`, `LGT.expansions`

## Main results

* `LGT.IsAverage.unique`, `LGT.exists_isAverage`, `LGT.average_intertwines`
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

/-! ### Averages tested on linear functionals -/

section Average

variable {K : Type*} [MeasurableSpace K] (μ : Measure K) {𝓐 : Type*} [AddCommGroup 𝓐] [Module ℂ 𝓐]

/-- The vector `Y` is the average of `φ : K → 𝓐` for the measure `μ`: for every linear functional
`ℓ` the function `ℓ ∘ φ` is integrable with the integral `ℓ(Y)`. -/
def IsAverage (φ : K → 𝓐) (Y : 𝓐) : Prop :=
  ∀ ℓ : 𝓐 →ₗ[ℂ] ℂ, Integrable (fun k ↦ ℓ (φ k)) μ ∧ ∫ k, ℓ (φ k) ∂μ = ℓ Y

variable {μ}

/-- A function has at most one average, since linear functionals separate the vectors. -/
theorem IsAverage.unique {φ : K → 𝓐} {Y Y' : 𝓐} (h : IsAverage μ φ Y) (h' : IsAverage μ φ Y') :
    Y = Y' := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, ← (h ℓ).2, ← (h' ℓ).2, sub_self]

/-- The average of a constant function for a probability measure is its value. -/
theorem isAverage_const [IsProbabilityMeasure μ] (Y : 𝓐) : IsAverage μ (fun _ ↦ Y) Y :=
  fun ℓ ↦ ⟨integrable_const _, by simp⟩

theorem IsAverage.zero : IsAverage μ (fun _ : K ↦ (0 : 𝓐)) 0 := fun ℓ ↦ by simp

theorem IsAverage.add {φ φ' : K → 𝓐} {Y Y' : 𝓐} (h : IsAverage μ φ Y) (h' : IsAverage μ φ' Y') :
    IsAverage μ (fun k ↦ φ k + φ' k) (Y + Y') := fun ℓ ↦ by
  simp only [map_add]
  exact ⟨(h ℓ).1.add (h' ℓ).1, by rw [integral_add (h ℓ).1 (h' ℓ).1, (h ℓ).2, (h' ℓ).2]⟩

theorem IsAverage.sum {ι : Type*} (s : Finset ι) {φ : ι → K → 𝓐} {Y : ι → 𝓐}
    (h : ∀ i, IsAverage μ (φ i) (Y i)) : IsAverage μ (fun k ↦ ∑ i ∈ s, φ i k) (∑ i ∈ s, Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsAverage.zero
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

/-- If `Y` is the average of `φ` and `f` is linear, then `f(Y)` is the average of `f ∘ φ`. -/
theorem IsAverage.map {𝓑 : Type*} [AddCommGroup 𝓑] [Module ℂ 𝓑] {φ : K → 𝓐} {Y : 𝓐}
    (h : IsAverage μ φ Y) (f : 𝓐 →ₗ[ℂ] 𝓑) : IsAverage μ (fun k ↦ f (φ k)) (f Y) :=
  fun ℓ ↦ h (ℓ ∘ₗ f)

theorem IsAverage.smul {φ : K → 𝓐} {Y : 𝓐} (h : IsAverage μ φ Y) (c : ℂ) :
    IsAverage μ (fun k ↦ c • φ k) (c • Y) :=
  h.map (LinearMap.lsmul ℂ 𝓐 c)

/-- For a left-invariant measure `φ` and `k ↦ φ(a k)` have the same average. -/
theorem IsAverage.mul_left [Group K] [MeasurableMul K] [μ.IsMulLeftInvariant] {φ : K → 𝓐}
    {Y : 𝓐} (h : IsAverage μ φ Y) (a : K) : IsAverage μ (fun k ↦ φ (a * k)) Y := fun ℓ ↦
  ⟨(h ℓ).1.comp_mul_left a, by rw [integral_mul_left_eq_self fun k ↦ ℓ (φ k), (h ℓ).2]⟩

/-! ### Finite expansions with continuous coefficients -/

variable [TopologicalSpace K]

variable (K) in
/-- The functions on `K` that are finite combinations of elements of `W` with continuous
coefficients. -/
def expansions (W : Submodule ℂ 𝓐) : Submodule ℂ (K → 𝓐) :=
  Submodule.span ℂ {φ | ∃ (c : C(K, ℂ)) (w : 𝓐), w ∈ W ∧ φ = fun k ↦ c k • w}

omit [MeasurableSpace K] in
theorem const_mem_expansions {W : Submodule ℂ 𝓐} {w : 𝓐} (hw : w ∈ W) :
    (fun _ ↦ w) ∈ expansions K W :=
  Submodule.subset_span ⟨1, w, hw, by simp⟩

omit [MeasurableSpace K] in
theorem smul_mem_expansions {W : Submodule ℂ 𝓐} {w : 𝓐} (hw : w ∈ W) {c : K → ℂ}
    (hc : Continuous c) : (fun k ↦ c k • w) ∈ expansions K W :=
  Submodule.subset_span ⟨⟨c, hc⟩, w, hw, rfl⟩

omit [MeasurableSpace K] in
/-- Composition with a continuous map preserves the finite combinations with continuous
coefficients. -/
theorem expansions_comp {K' : Type*} [TopologicalSpace K'] {W : Submodule ℂ 𝓐} {φ : K → 𝓐}
    (hφ : φ ∈ expansions K W) {κ : K' → K} (hκ : Continuous κ) : φ ∘ κ ∈ expansions K' W := by
  induction hφ using Submodule.span_induction with
  | zero => exact zero_mem _
  | add φ φ' _ _ h h' => exact add_mem h h'
  | smul a φ _ h => exact Submodule.smul_mem _ a h
  | mem φ h =>
    obtain ⟨c, w, hw, rfl⟩ := h
    exact smul_mem_expansions hw (c.continuous.comp hκ)

omit [MeasurableSpace K] in
theorem map_mem_expansions {𝓑 : Type*} [AddCommGroup 𝓑] [Module ℂ 𝓑] {W : Submodule ℂ 𝓐}
    {W' : Submodule ℂ 𝓑} (f : 𝓐 →ₗ[ℂ] 𝓑) (hf : ∀ w ∈ W, f w ∈ W') {φ : K → 𝓐}
    (hφ : φ ∈ expansions K W) : (fun k ↦ f (φ k)) ∈ expansions K W' := by
  induction hφ using Submodule.span_induction with
  | zero =>
    simp only [Pi.zero_apply, map_zero]
    exact zero_mem _
  | add φ φ' _ _ h h' =>
    simp only [Pi.add_apply, map_add]
    exact add_mem h h'
  | smul a φ _ h =>
    simp only [Pi.smul_apply, map_smul]
    exact Submodule.smul_mem _ a h
  | mem φ h =>
    obtain ⟨c, w, hw, rfl⟩ := h
    simp only [map_smul]
    exact smul_mem_expansions (hf w hw) c.continuous

omit [MeasurableSpace K] in
/-- The product of finite combinations of elements of `W` and of `W'`, with values in an algebra,
is a finite combination of elements of `W''` if `W W' ⊆ W''`. -/
theorem mul_mem_expansions {𝓑 : Type*} [Ring 𝓑] [Algebra ℂ 𝓑] {W W' W'' : Submodule ℂ 𝓑}
    (hW : ∀ w ∈ W, ∀ w' ∈ W', w * w' ∈ W'') {φ φ' : K → 𝓑} (hφ : φ ∈ expansions K W)
    (hφ' : φ' ∈ expansions K W') : φ * φ' ∈ expansions K W'' := by
  induction hφ, hφ' using Submodule.span_induction₂ with
  | mem_mem φ φ' h h' =>
    obtain ⟨c, w, hw, rfl⟩ := h
    obtain ⟨c', w', hw', rfl⟩ := h'
    convert smul_mem_expansions (hW w hw w' hw') (c.continuous.mul c'.continuous) using 1
    funext k
    simp only [Pi.mul_apply, smul_mul_smul_comm]
  | zero_left φ _ => rw [zero_mul]; exact zero_mem _
  | zero_right φ _ => rw [mul_zero]; exact zero_mem _
  | add_left _ _ _ _ _ _ h h' => rw [add_mul]; exact add_mem h h'
  | add_right _ _ _ _ _ _ h h' => rw [mul_add]; exact add_mem h h'
  | smul_left a _ _ _ _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a h
  | smul_right a _ _ _ _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ a h

/-- The average of `k ↦ c(k) w`, for continuous `c` on a compact space, is `(∫ c) w`. -/
theorem isAverage_smul [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] {c : K → ℂ}
    (hc : Continuous c) (w : 𝓐) : IsAverage μ (fun k ↦ c k • w) ((∫ k, c k ∂μ) • w) := fun ℓ ↦ by
  simp only [map_smul, smul_eq_mul]
  exact ⟨(hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).mul_const _,
    integral_mul_const _ _⟩

/-- **Existence of averages**: on a compact space with a finite measure, a finite combination of
elements of `W` with continuous coefficients has an average, and it belongs to `W`. -/
theorem exists_isAverage [CompactSpace K] [BorelSpace K] [IsFiniteMeasure μ] {W : Submodule ℂ 𝓐}
    {φ : K → 𝓐} (hφ : φ ∈ expansions K W) : ∃ Y ∈ W, IsAverage μ φ Y := by
  induction hφ using Submodule.span_induction with
  | zero => exact ⟨0, zero_mem _, .zero⟩
  | add φ φ' _ _ h h' =>
    obtain ⟨Y, hY, h⟩ := h
    obtain ⟨Y', hY', h'⟩ := h'
    exact ⟨_, add_mem hY hY', h.add h'⟩
  | smul a φ _ h =>
    obtain ⟨Y, hY, h⟩ := h
    exact ⟨_, W.smul_mem a hY, h.smul a⟩
  | mem φ h =>
    obtain ⟨c, w, hw, rfl⟩ := h
    exact ⟨_, W.smul_mem _ hw, isAverage_smul c.continuous w⟩

/-- **The averaged product of matrix elements of two representations is an intertwiner.** For
continuous matrix representations `Q`, `R` of a compact group and indices `b`, `a`, the matrix `M`
with the entries `∫ Q(k)_{yb} R(k⁻¹)_{ax} dμ(k)` satisfies `Q(h) M = M R(h)`, for every finite
left-invariant measure `μ`. -/
theorem average_intertwines [Group K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] {I J : Type*} [Fintype I] [Fintype J]
    {Q : K → Matrix I I ℂ} {R : K → Matrix J J ℂ} (hQ : Continuous Q) (hR : Continuous R)
    (hQm : ∀ h k, Q (h * k) = Q h * Q k) (hRm : ∀ h k, R (h * k) = R h * R k) (b : I) (a : J)
    (h : K) :
    Q h * (Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) =
      (Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) * R h := by
  have hint : ∀ y x, Integrable (fun k ↦ Q k y b * R k⁻¹ a x) μ := fun y x ↦
    ((hQ.matrix_elem y b).mul ((hR.matrix_elem a x).comp continuous_inv)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  ext y x
  have h1 : (Q h * Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) y x =
      ∫ k, Q (h * k) y b * R k⁻¹ a x ∂μ := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ← integral_const_mul]
    rw [← integral_finsetSum _ fun y' _ ↦ (hint y' x).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [hQm, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  have h2 : ((Matrix.of fun y x ↦ ∫ k, Q k y b * R k⁻¹ a x ∂μ) * R h) y x =
      ∫ k, Q k y b * R (k⁻¹ * h) a x ∂μ := by
    simp only [Matrix.mul_apply, Matrix.of_apply, ← integral_mul_const]
    rw [← integral_finsetSum _ fun x' _ ↦ (hint y x').mul_const _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    simp only [hRm, Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  rw [h1, h2, ← integral_mul_left_eq_self (fun k ↦ Q k y b * R (k⁻¹ * h) a x) h]
  simp [_root_.mul_inv_rev]

end Average

end LGT
