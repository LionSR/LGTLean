/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.D3
import LGTLean.Models.PureGauge.MagneticGroundSpace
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

The character of the two-dimensional representation `LGT.D3.rep` is `2` at the identity, `-1` at
the rotations and `0` at the reflections, so it attains the dimension only at the identity. For
`β > 0` the gauge-invariant ground space of the magnetic Hamiltonian `-β Σ_p (W_p + W_p†)` in this
representation is therefore the ground space of the quantum double (arXiv:1409.3085v2, lines
600–605), and it has dimension eight on the torus.

**Scope restriction (torus):** see `docs/paper-gaps/qd_torus_scope.tex`.

## Main results

* `LGT.D3.card_commutingPairClass` — `D₃` has eight commuting pairs up to conjugation.
* `LGT.D3.finrank_quantumDoubleGroundSpace` — the gauge-invariant ground space of the `D₃`
  quantum double on the torus has dimension eight.
* `LGT.D3.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian` — it is the
  gauge-invariant ground space of the magnetic Hamiltonian in the two-dimensional
  representation.
* `LGT.D3.finrank_physical_inf_eigenspace_magneticHamiltonian` — which therefore has dimension
  eight on the torus.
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
      (squareTorusPlaquettes L)) = 8 := by
  rw [QuantumDouble.finrank_quantumDoubleGroundSpace, card_commutingPairClass]

/-- The real part of the character of the two-dimensional representation is at most `2`. -/
theorem re_trace_rep_le (x : DihedralGroup 3) : (rep x).trace.re ≤ Fintype.card (Fin 2) := by
  rw [trace_rep]
  split_ifs <;> norm_num

/-- **The character of the two-dimensional representation attains the dimension `2` only at the
identity**, the condition of arXiv:1409.3085v2, lines 600–601. -/
theorem eq_one_of_re_trace_rep_eq (x : DihedralGroup 3)
    (h : (rep x).trace.re = Fintype.card (Fin 2)) : x = 1 := by
  by_contra hx
  simp only [trace_rep, hx, ite_false] at h
  split_ifs at h <;> norm_num at h

/-- **The gauge-invariant ground space of the magnetic Hamiltonian of `D₃`**, in the
two-dimensional representation and for `β > 0`, is the ground space of the quantum double: the
gauge-invariant eigenspace of `-β Σ_p (W_p + W_p†)` at its least eigenvalue `-4βL²`. Source:
arXiv:1409.3085v2, lines 600–605. -/
theorem quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian {β : ℝ}
    (hβ : 0 < β) :
    GroupElement.quantumDoubleGroundSpace ℂ (DihedralGroup 3) (squareTorus L)
        (squareTorusPlaquettes L) = (system (L := L)).physical ⊓
      Module.End.eigenspace (GroupElement.magneticHamiltonian (squareTorusPlaquettes L) rep β)
        (-(4 * β * L ^ 2) : ℝ) := by
  convert GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_re_trace
    (squareTorusPlaquettes L) β hβ re_trace_rep_le eq_one_of_re_trace_rep_eq using 4
  simp only [Fintype.card_fin, Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- **The gauge-invariant ground space of the magnetic Hamiltonian of `D₃` on the `L × L` torus
has dimension eight**, for `β > 0` and every `L ≥ 1`. -/
theorem finrank_physical_inf_eigenspace_magneticHamiltonian {β : ℝ} (hβ : 0 < β) :
    Module.finrank ℂ ↥((system (L := L)).physical ⊓
      Module.End.eigenspace (GroupElement.magneticHamiltonian (squareTorusPlaquettes L) rep β)
        (-(4 * β * L ^ 2) : ℝ)) = 8 := by
  rw [← quantumDoubleGroundSpace_eq_physical_inf_eigenspace_magneticHamiltonian L hβ,
    finrank_quantumDoubleGroundSpace]

end D3

end LGT
