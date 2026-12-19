/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TorusGroundSpace
import LGTLean.Models.PureGauge.MagneticGroundSpace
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

The sign representation of `ℤ₂` is faithful, its character `±1` attaining the dimension `1` only
at the identity. For `β > 0` the gauge-invariant ground space of the magnetic Hamiltonian
`-β Σ_p (W_p + W_p†) = -2β Σ_p W_p` is therefore the ground space of the toric code.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 600–605.

## Main results

* `LGT.Z2.quantumDoubleGroundSpace_eq_toricCodeGroundSpace` — the two ground spaces agree.
* `LGT.Z2.toricCodeGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian` — they are the
  gauge-invariant ground space of the magnetic Hamiltonian in the sign representation.
-/

namespace LGT

namespace Z2

variable (L : ℕ) [NeZero L]

/-- **The toric code is the quantum double of `ℤ₂`**: the gauge-invariant states fixed by every
plaquette operator are the gauge-invariant states fixed by every flatness projector. Source:
arXiv:1409.3085v2, lines 603–605. -/
theorem quantumDoubleGroundSpace_eq_toricCodeGroundSpace :
    GroupElement.quantumDoubleGroundSpace ℂ ℤˣ (squareTorus L)
      (squareTorusPlaquettes L) = toricCodeGroundSpace L := by
  ext ψ
  rw [GroupElement.mem_quantumDoubleGroundSpace_iff, mem_toricCodeGroundSpace_iff]
  simp only [GroupElement.IsFlat, ← fluxMap_torus]
  rfl

/-- The character of the sign representation is the sign. -/
theorem trace_sign (u : ℤˣ) : (sign u).trace = ((u : ℤ) : ℂ) := by
  simp [Matrix.trace, signChar]

/-- **The gauge-invariant ground space of the magnetic Hamiltonian of `ℤ₂`** in the sign
representation, for `β > 0`, is the ground space of the toric code: the gauge-invariant
eigenspace of `-β Σ_p (W_p + W_p†)` at its least eigenvalue `-2βL²`. Source: arXiv:1409.3085v2,
lines 600–605. -/
theorem toricCodeGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian {β : ℝ}
    (hβ : 0 < β) :
    toricCodeGroundSpace L = (system (L := L)).physical ⊓
      Module.End.eigenspace (GroupElement.magneticHamiltonian (squareTorusPlaquettes L) sign β)
        (-(2 * β * L ^ 2) : ℝ) := by
  rw [← quantumDoubleGroundSpace_eq_toricCodeGroundSpace]
  have hle (u : ℤˣ) : (sign u).trace.re ≤ Fintype.card Unit := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [trace_sign]
  have hone (u : ℤˣ) (h : (sign u).trace.re = Fintype.card Unit) : u = 1 := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · rfl
    · norm_num [trace_sign] at h
  convert GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_re_trace
    (squareTorusPlaquettes L) β hβ hle hone using 4
  simp only [Fintype.card_unit, Fintype.card_prod, ZMod.card]
  push_cast
  ring

end Z2

end LGT
