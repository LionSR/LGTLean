/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SU2ChainGroundState
import LGTLean.Reduction.SpinHalfChainVacuum

/-!
# The vacuum of the `SU(2)` lattice gauge theory with massless fermions in one dimension is unique

The Kogut–Susskind Hamiltonian of `SU(2)` with one flavour of massless fermions on an open chain
with an even number `L + 1` of sites, without a cutoff of the electric field:

`H = Σ_e κ_e E_e² + Σ_e (ε_e ψ†_e U_e ψ_{e+1} + h.c.)`.

`LGT.SU2OpenChain.exists_unique_groundState_even` gives a unique ground state in every sector of the
number of fermions. Here the ground state among all gauge-invariant states is unique, for all real
`κ_e` and all complex `ε_e ≠ 0`, and it has half filling
(`LGT.SU2OpenChain.exists_unique_vacuum`): every state with another number of fermions has a higher
energy.

**Not covered.** A staggered mass, which breaks the pseudospin that the proof uses, and an odd
number of sites. There the numbers `L` and `L + 2` of fermions have the same lowest energy by the
pseudospin, which is a remark and not proved here. The gap `Δ` depends on `L` and on the couplings
and is not bounded: this is no mass gap.
-/

open Matrix ManyBody
open scoped TensorProduct ComplexConjugate ComplexOrder

noncomputable section

namespace LGT

namespace SU2OpenChain

open RepFunctions YangMills FermionChain SpinHalfChain
open Schwinger (chain chainTree)

variable {L : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {t : ι → lieAlgebra (specialUnitaryHom (Fin 2))}

/-- **The vacuum of the `SU(2)` lattice gauge theory with massless fermions on an open chain is
unique**, without a cutoff of the electric field and for all couplings. The number `L + 1` of the
sites is even, the `κ_e` are any real numbers, and the `ε_e` any complex numbers different from
zero. The ground state among all gauge-invariant states is simple, has `L + 1` fermions, and all
other eigenvalues are at least `E + Δ` with a `Δ > 0`. -/
theorem exists_unique_vacuum (ht : IsColourBasis t) (hL : L % 2 = 1) (κ : Fin L → ℝ)
    {ε : Fin L → ℂ} (hε : ∀ e, ε e ≠ 0) :
    ∃ (E Δ : ℝ) (Φ : (⨂[ℂ] _ : Fin (L + 1), FermionFock.Fock (Fin 2)) ⊗[ℂ]
        (⨂[ℂ] _ : Fin L, Space (specialUnitaryHom (Fin 2)))), 0 < Δ ∧
      Φ ∈ physicalSector L 0 L (L + 1) 0 ∧ Φ ≠ 0 ∧ hamiltonian ht κ 0 ε Φ = (E : ℂ) • Φ ∧
      ∀ Ψ ∈ (system (chain L) (fermions (Fin (L + 1)) (specialUnitaryHom (Fin 2)))).physical,
        ∀ μ : ℂ, Ψ ≠ 0 → hamiltonian ht κ 0 ε Ψ = μ • Ψ →
          (μ = E ∧ Ψ ∈ Submodule.span ℂ {Φ}) ∨ ((E + Δ : ℝ) : ℂ) ≤ μ := by
  have hJ := isFermion_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin 2))
  obtain ⟨E, Δ, χ, h1, h2, h3, h4, h5⟩ := SpinHalfChain.exists_unique_vacuum
    (isAdjoint_jw (V := Fin (L + 1)) (D := specialUnitaryHom (Fin 2))) hJ injOn_site
    exists_site (m := (L + 1) / 2) (by omega) (by omega) (t := amplitude ε)
    (fun k hk ↦ by
      rw [amplitude, dite_eq_left (by omega)]
      exact hε _)
    (fun k hk ↦ by rw [amplitude, dite_eq_right (by omega)])
    (isAdjoint_diagonalPart κ 0) (fun s ↦ ⟨_, diagonalPart_fluxState κ 0 s⟩) (fun v ↦ by
      rw [diagonalPart, add_mul, mul_add]
      simp only [Pi.zero_apply, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, zero_mul,
        mul_zero, add_zero]
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ ↦ by
        rw [smul_mul_assoc, mul_smul_comm, chargeSquare_mul_pairAdd hJ])
  have h2' : χ ∈ matterSector L 0 L (L + 1) 0 := by
    rw [numberSector, Nat.add_sub_cancel] at h2
    exact h2
  refine ⟨E, Δ, dressed L χ, h1, mem_physicalSector.2 ⟨χ, h2', rfl⟩,
    fun h ↦ h3 (dressed_injective (h.trans (map_zero _).symm)), ?_, fun Ψ hΨ μ hΨ0 hμ ↦ ?_⟩
  · rw [dressed, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      hamiltonian_apply ht κ 0 ε (mem_matterSector.1 h2').1, h4, map_smul, map_smul]
  · obtain ⟨χ', hχ', rfl⟩ := exists_dressed_eq hΨ
    have hH : hamiltonian ht κ 0 ε (dressed L χ') = dressed L _ := hamiltonian_apply ht κ 0 ε hχ'
    rw [hH, ← map_smul, dressed_injective.eq_iff] at hμ
    obtain ⟨g1, g2, g3⟩ := partialSum_apply_eq_zero hχ'
    refine (h5 χ' g1 g2 g3 μ (fun h ↦ hΨ0 (by rw [h, map_zero])) hμ).imp_left fun ⟨g4, g5⟩ ↦
      ⟨g4, ?_⟩
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 g5
    exact Submodule.mem_span_singleton.2 ⟨z, (map_smul _ _ _).symm⟩

end SU2OpenChain

end LGT

end
