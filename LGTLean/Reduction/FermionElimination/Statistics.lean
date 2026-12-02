/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.Core

/-!
# Elimination of fermionic matter: the statistics constraint

The transformation of Zohar and Cirac moves the auxiliary fermion of type I at a vertex `x`,
whose number operator is `N = χ†_x χ_x`, by `c_x^{div E}`, with `div E = E_h + E_v - E_{h'} -
E_{v'}` the divergence of the `E` operators at the vertex: the building block `V` with
`C = e^{iπ div E}` and `P = c_x`. If `c` is the Majorana mode of `χ`, so that `c N c = 1 - N`,
then
`c^{div E} N c^{div E} = ½(1 - e^{iπ(div E - N)})`,
and the condition `N |Ψ⟩ = 0` on the initial state becomes `e^{iπ div E} |Ψ̃⟩ = e^{iπ N} |Ψ̃⟩` on
the transformed state. Combined with the `ℤ₂` part of the Gauss law, which identifies
`e^{iπ div E}` with the parity of the matter at the vertex, this is the relation `statphys`
between the parity of the hard-core bosons and that of the auxiliary fermion.

The statements hold in any algebra, for `C = e^{iπ div E}` any involution commuting with `c` and
`N`.

Source: Zohar and Cirac, arXiv:1805.05347, `statphys` (line 359) and appendix `appb`
(lines 566–575).

## Main results

* `LGT.FermionElimination.vOp_conj_number` — `V N V = ½(1 - C(1 - 2N))`.
* `LGT.FermionElimination.statphys` — the transformed constraint.
-/

namespace LGT

namespace FermionElimination

variable {R : Type*} [Ring R] [Algebra ℂ R]

/-- **The transformation of the auxiliary number operator**: for `V = ½(1 + C) + ½(1 - C) c` with
`C² = c² = 1`, `C` commuting with `c` and `N`, and `c N c = 1 - N`,
`V N V = ½(1 - C(1 - 2N))`, which is `½(1 - e^{iπ(div E - N)})` for `C = e^{iπ div E}`.
Source: arXiv:1805.05347, lines 566–571. -/
theorem vOp_conj_number {C c N : R} (hC : C * C = 1) (hCc : Commute C c) (hCN : Commute C N)
    (hcN : c * N * c = 1 - N) :
    vOp C c * N * vOp C c = (1 / 2 : ℂ) • (1 - C * (1 - 2 * N)) := by
  have hpa : Commute (projPlus C) N := (commute_projPlus (C := C) hCN.symm).symm
  have hmb : Commute (projMinus C) N := (commute_projMinus (C := C) hCN.symm).symm
  have hpc : Commute (projPlus C) c := (commute_projPlus (C := C) hCc.symm).symm
  have hmc : Commute (projMinus C) c := (commute_projMinus (C := C) hCc.symm).symm
  have h0 := projPlus_mul_projMinus hC
  have h0' := projMinus_mul_projPlus hC
  have hpp := projPlus_mul_self hC
  have hmm := projMinus_mul_self hC
  have hNa : N * projPlus C = projPlus C * N := hpa.eq.symm
  have hNb : N * projMinus C = projMinus C * N := hmb.eq.symm
  have e3 : c * (projPlus C * N) = projPlus C * (c * N) := by
    rw [← mul_assoc, ← hpc.eq, mul_assoc]
  have e4 : c * (projMinus C * N) = projMinus C * (c * N) := by
    rw [← mul_assoc, ← hmc.eq, mul_assoc]
  have step : vOp C c * N * vOp C c = projPlus C * N + projMinus C * (1 - N) := by
    rw [vOp_eq_proj]
    calc (projPlus C + projMinus C * c) * N * (projPlus C + projMinus C * c)
        = projPlus C * (N * projPlus C) + projPlus C * (N * projMinus C) * c +
            projMinus C * (c * (N * projPlus C)) +
            projMinus C * (c * (N * projMinus C)) * c := by noncomm_ring
      _ = projPlus C * (projPlus C * N) + projPlus C * (projMinus C * N) * c +
            projMinus C * (projPlus C * (c * N)) +
            projMinus C * (projMinus C * (c * N)) * c := by rw [hNa, hNb, e3, e4]
      _ = projPlus C * projPlus C * N + projPlus C * projMinus C * N * c +
            projMinus C * projPlus C * (c * N) + projMinus C * projMinus C * (c * N * c) := by
          noncomm_ring
      _ = _ := by rw [hpp, hmm, h0, h0', hcN]; noncomm_ring
  rw [step]
  unfold projPlus projMinus
  simp only [smul_mul_assoc, mul_sub, sub_mul, add_mul, mul_add, one_mul, mul_one, smul_sub,
    smul_add, two_mul]
  module

/-- **The statistics constraint** `statphys`: a state `Ψ̃` annihilated by the transformed number
operator `V N V` satisfies `C Ψ̃ = (1 - 2N) Ψ̃`, that is `e^{iπ div E} |Ψ̃⟩ = e^{iπ χ†χ} |Ψ̃⟩`.
Source: arXiv:1805.05347, `statphys` and lines 572–575. -/
theorem statphys {C c N Ψ : R} (hC : C * C = 1) (hCc : Commute C c) (hCN : Commute C N)
    (hcN : c * N * c = 1 - N) (hΨ : vOp C c * N * vOp C c * Ψ = 0) :
    C * Ψ = (1 - 2 * N) * Ψ := by
  rw [vOp_conj_number hC hCc hCN hcN, smul_mul_assoc] at hΨ
  have h2 : (1 - C * (1 - 2 * N)) * Ψ = 0 := by
    rw [← one_smul ℂ ((1 - C * (1 - 2 * N)) * Ψ), ← show (2 : ℂ) * (1 / 2) = 1 by norm_num,
      mul_smul, hΨ, smul_zero]
  rw [sub_mul, one_mul, sub_eq_zero] at h2
  calc C * Ψ = C * (C * (1 - 2 * N) * Ψ) := by rw [← h2]
    _ = (1 - 2 * N) * Ψ := by rw [← mul_assoc, ← mul_assoc, hC, one_mul]

end FermionElimination

end LGT
