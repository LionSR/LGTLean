/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus

/-!
# The flow of the plaquettes of the hypercubic torus

For `μ ≠ ν` the plaquette `(x, μ, ν)` of `LGT.hypercubicTorus L d`, with the flow
`LGT.flow_hypercubicPlaquette`, passes every link at most once
(`LGT.abs_flow_hypercubicPlaquette_le`), for every side `L`, also for `L = 0`, the lattice `ℤ^d`.
-/

namespace LGT

variable {L d : ℕ}

/-- A plaquette in the plane of two different directions passes every link at most once. -/
theorem abs_flow_hypercubicPlaquette_le (x : Fin d → ZMod L) {μ ν : Fin d} (h : μ ≠ ν)
    (e : (Fin d → ZMod L) × Fin d) : |(hypercubicPlaquette x μ ν).flow e| ≤ 1 := by
  obtain ⟨y, κ⟩ := e
  rw [flow_hypercubicPlaquette]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : κ = μ
  · have h2 : κ ≠ ν := h1 ▸ h
    simp only [h1, h, and_true, and_false, ite_false, add_zero, sub_zero]
    split_ifs <;> simp
  · simp only [h1, and_false]
    split_ifs <;> simp

end LGT
