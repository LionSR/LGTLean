/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# A map applied to the variables in a set

`LGT.twistOn τ J` applies `τ` to the variables in `J` and leaves the others; it preserves a product
measure if `τ` preserves each factor.
-/

open MeasureTheory

namespace LGT

variable {I X : Type*} [DecidableEq I] [MeasurableSpace X]

/-- The map `τ` applied to the variables in `J`. -/
def twistOn (τ : X → X) (J : Finset I) (x : I → X) : I → X :=
  fun i ↦ if i ∈ J then τ (x i) else x i

/-- If `τ` preserves the finite measure `μ i` for every `i`, then the map `twistOn τ J` preserves
the product measure. -/
theorem measurePreserving_twistOn [Fintype I] {μ : I → Measure X} [∀ i, IsFiniteMeasure (μ i)]
    {τ : X → X} (hτ : ∀ i, MeasurePreserving τ (μ i) (μ i)) (J : Finset I) :
    MeasurePreserving (twistOn τ J) (Measure.pi μ) (Measure.pi μ) := by
  classical
  have h1 := measurePreserving_pi μ μ (f := fun i ↦ if i ∈ J then τ else id) fun i ↦ by
    split_ifs
    exacts [hτ i, .id _]
  convert h1 using 1
  funext x i
  by_cases h : i ∈ J <;> simp [twistOn, h]

end LGT
