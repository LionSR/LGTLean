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

On a finite-dimensional space, the states that the circuits with layers `exp(-iα A) exp(-iβ B)` make
from an initial state `φ` span the smallest subspace that contains `φ` and is invariant under `A`
and `B` (`ManyBody.span_isCircuitState`). The first is the definition of the subspace of a variational
circuit in arXiv:2606.05719v1, line 344; the second is `ManyBody.cyclicSubspace`.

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

/-- The states made from `φ` by circuits of layers `exp(-iα A) exp(-iβ B)`. -/
inductive IsCircuitState (A B : Module.End ℂ H) (φ : H) : H → Prop
  | initial : IsCircuitState A B φ φ
  | layer (α β : ℝ) (v : H) : IsCircuitState A B φ v →
      IsCircuitState A B φ (evolution A α (evolution B β v))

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

/-- **The span of the circuit states** is the smallest subspace that contains the initial state and
is invariant under both generators. -/
theorem span_isCircuitState (A B : Module.End ℂ H) (φ : H) :
    Submodule.span ℂ {v | IsCircuitState A B φ v} = cyclicSubspace A B φ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro v hv
    induction hv with
    | initial => exact mem_cyclicSubspace_self
    | layer α β v _ ih =>
      exact evolution_mem (fun _ ↦ map_left_mem_cyclicSubspace) α
        (evolution_mem (fun _ ↦ map_right_mem_cyclicSubspace) β ih)
  · refine cyclicSubspace_le (Submodule.subset_span IsCircuitState.initial) ?_ ?_
    · refine fun v hv ↦ mem_of_evolution_mem (fun α w hw ↦ ?_) hv
      induction hw using Submodule.span_induction with
      | mem x hx =>
        have h := IsCircuitState.layer α 0 x hx
        rw [evolution_zero] at h
        exact Submodule.subset_span h
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
    · refine fun v hv ↦ mem_of_evolution_mem (fun α w hw ↦ ?_) hv
      induction hw using Submodule.span_induction with
      | mem x hx =>
        have h := IsCircuitState.layer 0 α x hx
        rw [evolution_zero] at h
        exact Submodule.subset_span h
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

end ManyBody
