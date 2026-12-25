/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicBlocks
import LGTLean.Gauge.Lattices.HypercubicTorus

/-!
# The flow of the plaquettes of the hypercubic torus

The plaquette `(x, μ, ν)` of `LGT.hypercubicTorus L d` follows the links `(x, μ)` and `(x + μ̂, ν)`
forwards and `(x + ν̂, μ)` and `(x, ν)` backwards (`LGT.flow_hypercubicPlaquette`). For `μ ≠ ν` it
passes every link at most once (`LGT.abs_flow_hypercubicPlaquette_le`), for every side `L`, also for
`L = 0`, the lattice `ℤ^d`.

## Main results

* `LGT.flow_hypercubicPlaquette` — the flow of a plaquette.
* `LGT.abs_flow_hypercubicPlaquette_le` — every link is passed at most once.
-/

namespace LGT

variable {L d : ℕ}

/-- **The flow of a plaquette**: one on the first two links, minus one on the other two. -/
theorem flow_hypercubicPlaquette (x : Fin d → ZMod L) (μ ν : Fin d) :
    (hypercubicPlaquette x μ ν).flow = Pi.single (x, μ) 1 + Pi.single (x + Pi.single μ 1, ν) 1 -
      Pi.single (x + Pi.single ν 1, μ) 1 - Pi.single (x, ν) 1 := by
  simp only [hypercubicPlaquette, Lattice.Path.flow, Lattice.Path.flow_cast]
  abel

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
