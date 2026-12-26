/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CyclicLieAlgebra
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The span of the states of a variational circuit

On a finite-dimensional space, the states that circuits make from an initial state `φ`, with layers
`exp(-iθ₀ T₀) exp(-iθ₁ T₁) ⋯` for a list of generators, span the smallest subspace that contains `φ`
and is invariant under the generators (`ManyBody.span_isCircuitState`). The first is the definition
of the subspace of a variational circuit in arXiv:2606.05719v1, line 344; the second is
`ManyBody.circuitSubspace`.

A subspace of a finite-dimensional space is closed, so it is invariant under `exp(-iα A)` for all
real `α` if and only if it is invariant under `A`: one direction is the exponential series, the
other the derivative at `α = 0`.

The file mentions no gauge theory and is to be moved to QICLean.
-/

open NormedSpace

noncomputable section

namespace ManyBody

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]

/-- The operator `exp(-iα A)` on a finite-dimensional space. -/
def evolution (A : Module.End ℂ H) (α : ℝ) : H →L[ℂ] H :=
  exp ((-(α : ℂ) * Complex.I) • LinearMap.toContinuousLinearMap A)

/-- One layer `exp(-iθ₀ T₀) exp(-iθ₁ T₁) ⋯` of a circuit with the generators `T₀, T₁, …`. -/
def layer : List (Module.End ℂ H) → (ℕ → ℝ) → H → H
  | [], _, v => v
  | T :: Ts, θ, v => evolution T (θ 0) (layer Ts (fun k ↦ θ (k + 1)) v)

/-- The states made from `φ` by circuits with the generators `Ts`. -/
inductive IsCircuitState (Ts : List (Module.End ℂ H)) (φ : H) : H → Prop
  | initial : IsCircuitState Ts φ φ
  | layer (θ : ℕ → ℝ) (v : H) : IsCircuitState Ts φ v → IsCircuitState Ts φ (layer Ts θ v)

theorem evolution_zero (A : Module.End ℂ H) (v : H) : evolution A 0 v = v := by
  simp [evolution]

/-- A subspace that is invariant under `A` is invariant under `exp(-iα A)`. -/
theorem evolution_mem {A : Module.End ℂ H} {W : Submodule ℂ H} (hA : ∀ v ∈ W, A v ∈ W) (α : ℝ)
    {v : H} (hv : v ∈ W) : evolution A α v ∈ W := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hW : IsClosed (W : Set H) := W.isClosed_of_finiteDimensional
  set T : H →L[ℂ] H := (-(α : ℂ) * Complex.I) • LinearMap.toContinuousLinearMap A
  have hT : ∀ k : ℕ, (T ^ k) v ∈ W := by
    intro k
    induction k with
    | zero => simpa using hv
    | succ k ih =>
      rw [pow_succ']
      exact W.smul_mem _ (hA _ ih)
  have h1 : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • T ^ k) v) (exp T v) :=
    (exp_series_hasSum_exp' (𝕂 := ℂ) T).mapL (ContinuousLinearMap.apply ℂ H v)
  exact hW.mem_of_tendsto h1 (Filter.Eventually.of_forall fun s ↦
    W.sum_mem fun k _ ↦ W.smul_mem _ (hT k))

/-- A subspace that is invariant under all `exp(-iα A)` is invariant under `A`. -/
theorem mem_of_evolution_mem {A : Module.End ℂ H} {W : Submodule ℂ H}
    (hA : ∀ (α : ℝ), ∀ v ∈ W, evolution A α v ∈ W) {v : H} (hv : v ∈ W) : A v ∈ W := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  have hW : IsClosed (W : Set H) := W.isClosed_of_finiteDimensional
  set T : H →L[ℂ] H := (-Complex.I) • LinearMap.toContinuousLinearMap A with hT
  -- the derivative of `α ↦ exp(-iα A) v` at zero
  have h1 : HasDerivAt (fun α : ℝ ↦ exp (α • T)) T 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) T (0 : ℝ)
  have h2 : HasDerivAt (fun α : ℝ ↦ exp (α • T) v) (T v) 0 :=
    ((ContinuousLinearMap.apply ℂ H v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h1
  have h3 : ∀ α : ℝ, exp (α • T) v = evolution A α v := fun α ↦ by
    rw [evolution, hT, ← Complex.coe_smul, smul_smul, mul_neg, neg_mul]
  have h4 : T v ∈ W := by
    refine hW.mem_of_tendsto (hasDerivAt_iff_tendsto_slope.1 h2) (Filter.Eventually.of_forall
      fun α ↦ ?_)
    rw [slope_def_module]
    rw [h3, h3, ← Complex.coe_smul]
    exact W.smul_mem _ (W.sub_mem (hA _ _ hv) (hA _ _ hv))
  have h5 := W.smul_mem Complex.I h4
  have h6 : Complex.I • T v = A v := by
    change Complex.I • (-Complex.I) • A v = A v
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rwa [h6] at h5

theorem layer_zero (Ts : List (Module.End ℂ H)) (v : H) : layer Ts (fun _ ↦ 0) v = v := by
  induction Ts with
  | nil => rfl
  | cons T Ts ih => rw [layer, ih, evolution_zero]

/-- A layer can be the exponential of a single generator. -/
theorem exists_layer_eq {Ts : List (Module.End ℂ H)} {T : Module.End ℂ H} (hT : T ∈ Ts) (α : ℝ) :
    ∃ θ : ℕ → ℝ, ∀ v, layer Ts θ v = evolution T α v := by
  induction Ts with
  | nil => simp at hT
  | cons T' Ts ih =>
    rcases List.mem_cons.1 hT with rfl | hT
    · refine ⟨fun k ↦ if k = 0 then α else 0, fun v ↦ ?_⟩
      have h := layer_zero Ts v
      simpa [layer] using congrArg (evolution T α) h
    · obtain ⟨θ, hθ⟩ := ih hT
      refine ⟨fun k ↦ if k = 0 then 0 else θ (k - 1), fun v ↦ ?_⟩
      simpa [layer, evolution_zero] using hθ v

theorem layer_mem {W : Submodule ℂ H} : ∀ {Ts : List (Module.End ℂ H)},
    (∀ T ∈ Ts, ∀ v ∈ W, T v ∈ W) → ∀ (θ : ℕ → ℝ) {v : H}, v ∈ W → layer Ts θ v ∈ W
  | [], _, _, _, hv => hv
  | T :: _, h, _, _, hv => evolution_mem (h T List.mem_cons_self) _
      (layer_mem (fun T' hT' ↦ h T' (List.mem_cons_of_mem T hT')) _ hv)

/-- **The span of the circuit states** is the smallest subspace that contains the initial state and
is invariant under the generators. -/
theorem span_isCircuitState (Ts : List (Module.End ℂ H)) (φ : H) :
    Submodule.span ℂ {v | IsCircuitState Ts φ v} = circuitSubspace Ts φ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    induction hv with
    | initial => exact mem_circuitSubspace_self
    | layer θ v _ ih => exact layer_mem (fun _ hT _ ↦ map_mem_circuitSubspace hT) θ ih
  · refine circuitSubspace_le (Submodule.subset_span IsCircuitState.initial) fun T hT v hv ↦
      mem_of_evolution_mem (fun α w hw ↦ ?_) hv
    obtain ⟨θ, hθ⟩ := exists_layer_eq hT α
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rw [← hθ]
      exact Submodule.subset_span (IsCircuitState.layer θ x hx)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end ManyBody
