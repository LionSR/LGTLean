/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorus

/-!
# The flow of a plaquette of the hypercubic torus is at most one on each link

On `LGT.hypercubicTorus L d`, the lattice `(ℤ_L)^d` with the links `(x, μ)` from `x` to `x + e_μ`,
the plaquette `(x, μ, ν)` is the closed path along `(x, μ)` and `(x + e_μ, ν)` and back along
`(x + e_ν, μ)` and `(x, ν)`. Its flow assigns to each link the number of times the path passes it
forwards minus the number of times it passes it backwards. For `μ ≠ ν` the flow has the values
`0, 1, -1` only (`LGT.abs_flow_hypercubicPlaquette_le`). This holds for every side `L`: for `L = 1`
the flow vanishes, and `L = 0` is the infinite lattice `ℤ^d`.

## Main results

* `LGT.abs_flow_hypercubicPlaquette_le` — the flow of a plaquette is at most one in absolute value.
-/

namespace LGT

variable {L d : ℕ}

/-- For two different directions `μ`, `ν`, the flow of the plaquette `(x, μ, ν)` through each link
is `0`, `1` or `-1`, for every side `L`. -/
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
