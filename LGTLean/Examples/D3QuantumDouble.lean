/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.QuantumDoubleTorus
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Example: the quantum double of `D₃` on the torus

The magnetic limit of the pure `D₃` gauge theory on the `L × L` square torus. By
`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace` the dimension of its gauge-invariant ground
space is the number of commuting pairs in `D₃` up to simultaneous conjugation. `D₃` has eighteen
commuting pairs, `|D₃|` times its three conjugacy classes, and they fall into eight classes:
three with `a = 1` (one for each conjugacy class of `b`), and, for `a ≠ 1`, `b` in the centralizer
of `a` up to conjugation by it, three classes for `a` a rotation (centralizer `ℤ₃`) and two for
`a` a reflection (centralizer `ℤ₂`). The ground space of the `D₃` quantum double on the torus
therefore has dimension eight, the number of anyon types of `D(D₃)`.

Sources: Zohar and Burrello, arXiv:1409.3085v2, lines 603–605 (the ground state of the magnetic
Hamiltonian of a finite group is that of Kitaev's quantum double) and lines 645–678 (the group
`D₃`); Bender, Zohar, Farace and Cirac, arXiv:1804.02082v1, lines 634–1098, the `D₃` lattice
gauge theory. The torus degeneracy is not stated in these sources (Kitaev, Ann. Phys. 303 (2003)
2); here it is computed.

**Scope restriction (torus):** see `docs/paper-gaps/qd_torus_scope.tex`.

## Main results

* `LGT.D3.card_commutingPairClass` — `D₃` has eight commuting pairs up to conjugation.
* `LGT.D3.finrank_quantumDoubleGroundSpace` — the gauge-invariant ground space of the `D₃`
  quantum double on the torus has dimension eight.
-/

namespace LGT

namespace D3

open QuantumDouble

/-- **`D₃` has eight commuting pairs up to simultaneous conjugation.** -/
theorem card_commutingPairClass : Nat.card (CommutingPairClass (DihedralGroup 3)) = 8 := by
  rw [Nat.card_eq_fintype_card]
  decide

/-- `D₃` has eighteen commuting pairs, `|D₃|` times its number of conjugacy classes. -/
theorem card_commutingPairs :
    Nat.card {p : DihedralGroup 3 × DihedralGroup 3 // Commute p.1 p.2} = 18 := by
  rw [Nat.card_eq_fintype_card]
  decide

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] (L : ℕ) [NeZero L]

/-- **The ground space of the `D₃` quantum double on the `L × L` torus has dimension eight**, for
every `L ≥ 1`. Source: arXiv:1409.3085v2, lines 603–605, for the identification with the quantum
double; the degeneracy is computed here. -/
theorem finrank_quantumDoubleGroundSpace :
    Module.finrank 𝕜 (GroupElement.quantumDoubleGroundSpace 𝕜 (DihedralGroup 3) (squareTorus L)
      (torusPlaquettes L)) = 8 := by
  rw [QuantumDouble.finrank_quantumDoubleGroundSpace, card_commutingPairClass]

end D3

end LGT
