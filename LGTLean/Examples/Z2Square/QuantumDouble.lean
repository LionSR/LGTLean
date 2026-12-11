/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TorusGroundSpace
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# The toric code as the quantum double of `ℤ₂`

The ground space of the toric-code limit of the `ℤ₂` gauge theory on the `L × L` torus
(`LGT.Z2.toricCodeGroundSpace`, the gauge-invariant states fixed by every plaquette operator
`W_p`) is the ground space of the quantum double of `ℤ₂`
(`LGT.GroupElement.quantumDoubleGroundSpace`, the gauge-invariant states fixed by every flatness
projector `Π_{1,p} = (1 + W_p) / 2`). The general count of
`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_units_int` therefore recovers the four-fold
degeneracy `LGT.Z2.finrank_toricCodeGroundSpace`.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 603–605.

## Main results

* `LGT.Z2.quantumDoubleGroundSpace_eq_toricCodeGroundSpace` — the two ground spaces agree.
-/

namespace LGT

namespace Z2

variable (L : ℕ) [NeZero L]

/-- **The toric code is the quantum double of `ℤ₂`**: the gauge-invariant states fixed by every
plaquette operator are the gauge-invariant states fixed by every flatness projector. Source:
arXiv:1409.3085v2, lines 603–605. -/
theorem quantumDoubleGroundSpace_eq_toricCodeGroundSpace :
    GroupElement.quantumDoubleGroundSpace ℂ ℤˣ (squareTorus L)
      (QuantumDouble.torusPlaquettes L) = toricCodeGroundSpace L := by
  ext ψ
  rw [GroupElement.mem_quantumDoubleGroundSpace_iff, mem_toricCodeGroundSpace_iff]
  simp only [GroupElement.IsFlat, ← fluxMap_torus]
  rfl

end Z2

end LGT
