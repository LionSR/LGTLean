/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxCutoff
import LGTLean.Models.SU2Lattice.FluxTruncation

/-!
# The error of the truncated `SU(2)` lattice gauge theory

The truncated Kogut–Susskind Hamiltonian of the library,
`LGT.SU2Lattice.Untruncated.truncatedHamiltonian`, keeps the spins `j ≤ N/2` in the link variables.
This file bounds the difference of its time evolution from that of the untruncated theory with
fermions, on any finite lattice: with `2 |t_e| + 4 ∑_{p ∋ e} |β_p| ≤ χ` for every link, a state of
spins `2 j_e ≤ k` and the cutoff `2 j ≤ k + r`, by at most
`(√|E| (χ|T|)^{r+1}/(r+1)! + |E| (χ|T|)^{r+2}/(r+2)!) ‖x‖`
(`LGT.SU2Lattice.Untruncated.evolution_truncatedHamiltonian`).

**Scope restriction (normalization and basis):** as for `LGT.SU2Irreps.coupling`; see
`docs/paper-gaps/su2_monomial_coupling.tex`.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, the `SU(2)`
theory of lines 593–684 and `thm:truncate_ham`, lines 954–971, with the link variables truncated in
place of the Hamiltonian.
-/

open ManyBody
open scoped lp Nat

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps

variable {V E : Type*} [DecidableEq E] {G : Type*} [Group G]
  {D : G →* Matrix (Fin 2) (Fin 2) ℂ} (hD : ∀ g, (D g).det = 1)

/-- A block operator between the blocks at most `N` is the truncation of the block operator. -/
theorem blockOp_restrict (N : ℕ) (a : ∀ J K : ℕ, Matrix (Fin (K + 1)) (Fin (J + 1)) ℂ)
    (b : ∀ J K : ℕ, Matrix (Fin (J + 1)) (Fin (K + 1)) ℂ) (nbr : ℕ → Finset ℕ) :
    LGT.RepBasis.blockOp nbr (fun J K ↦ if J ≤ N ∧ K ≤ N then a J K else 0)
        (fun J K ↦ if J ≤ N ∧ K ≤ N then b J K else 0) =
      cutoffEnd linkBasis (fun k : LinkLabel ↦ k.1 ≤ N) * LGT.RepBasis.blockOp nbr a b *
        cutoffEnd linkBasis fun k : LinkLabel ↦ k.1 ≤ N := by
  have hC : cutoffEnd linkBasis (fun k : LinkLabel ↦ k.1 ≤ N) =
      LGT.RepBasis.electric fun k ↦ if k ≤ N then 1 else 0 := linkBasis.ext fun k ↦ by
    rw [cutoffEnd_basis, electric_linkBasis]
    split_ifs <;> simp
  rw [hC]
  refine LGT.RepBasis.ext_single fun J X K ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, LGT.RepBasis.electric_single,
    LGT.RepBasis.blockOp_single_apply]
  by_cases hJ : J ≤ N <;> by_cases hK : K ≤ N <;> simp [hJ, hK, LGT.RepBasis.electric_apply,
    LGT.RepBasis.blockOp_single_apply]

section Finite

variable [DecidableEq V] [Finite V] [Finite E] (Λ : Lattice V E)

/-- **The library's truncated link variables are truncations of the untruncated ones** to the spins
`2 j ≤ N` before and after. -/
theorem isCutoffOf (N : ℕ) :
    (RepBasis.system D (truncatedCoupling D hD N) Λ).IsCutoffOf
      (RepBasis.system D (normCoupling D hD) Λ) (configBasis V E) (fun e q ↦ (q.2 e).1) N :=
  GaugeSystem.isCutoffOf_tensor Λ _ _ _ _ _ (f := fun _ ↦ Sigma.fst)
    (fun _ i j ↦ by
      refine Eq.trans ?_ (blockOp_restrict N _ _ _)
      change LGT.RepBasis.blockOp _ _ _ = _
      simp only [truncatedCoupling, LGT.RepBasis.Coupling.restrict, one_smul])
    (fun _ i j ↦ by
      refine Eq.trans ?_ (blockOp_restrict N _ _ _)
      change LGT.RepBasis.blockOp _ _ _ = _
      simp only [truncatedCoupling, LGT.RepBasis.Coupling.restrict, one_smul])

end Finite

variable (D) [LinearOrder V] [Fintype V] [Fintype E] (Λ : Lattice V E) {P : Type*} [Fintype P]
  (N : ℕ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℝ) (m : V → ℝ) (t : E → ℂ)

/-- **The Hermitian truncated Hamiltonian**: `LGT.SU2Lattice.Untruncated.truncatedHamiltonian` with
the couplings of `LGT.SU2Lattice.Untruncated.hermitianHamiltonian`. -/
abbrev hermitianTruncatedHamiltonian :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  truncatedHamiltonian D hD Λ N (PureFlux.withReverse Λ plaq) (Sum.elim β fun p ↦ star (β p))
    (g2 : ℂ) (fun v ↦ (m v : ℂ)) t fun e ↦ star (t e)

theorem hermitianTruncatedHamiltonian_eq :
    hermitianTruncatedHamiltonian D hD Λ N plaq β g2 m t = diagTerm D hD Λ g2 m +
      ∑ a, GaugeSystem.fluxTerms (RepBasis.system D (truncatedCoupling D hD N) Λ)
        (fun _ ↦ SU2Fermion.parity) plaq β (linkPath Λ) t a := by
  rw [hermitianTruncatedHamiltonian, truncatedHamiltonian, RepBasis.hamiltonian_eq]
  simp only [Fintype.sum_sum_type, PureFlux.withReverse, Sum.elim_inl, Sum.elim_inr,
    GaugeSystem.fluxTerms, Finset.sum_add_distrib, diagTerm]
  simp only [add_assoc]
  rfl

variable (hplaq : ∀ p, (plaq p).2.linkList.Nodup)

include hplaq

/-- **The truncated `SU(2)` theory generates exactly one unitary group**, for every cutoff. -/
theorem existsUnique_isGeneratedBy_truncated :
    ∃! U, IsGeneratedBy (configBasis V E) U
      (hermitianTruncatedHamiltonian D hD Λ N plaq β g2 m t) := by
  rw [hermitianTruncatedHamiltonian_eq]
  exact (isCutoffOf hD Λ N).existsUnique_isGeneratedBy (isUnitary D hD Λ) (isFluxHeight D hD Λ)
    plaq β (linkPath Λ) t hplaq (fun _ ↦ List.nodup_singleton _) (diagTerm_configBasis D hD Λ g2 m)

/-- **The truncated `SU(2)` lattice gauge theory approximates the untruncated one.** Let `U` be the
unitary group of the Kogut–Susskind Hamiltonian with fermions and all spins, and `U'` that of the
Hamiltonian truncated at `2 j ≤ k + r`. If `2 |t_e| + 4 ∑_{p ∋ e} |β_p| ≤ χ` for every link and `x`
has `2 j_e ≤ k` on every link, then for all times `T`
`‖U(T) x - U'(T) x‖ ≤ (√|E| (χ|T|)^{r+1} / (r+1)! + |E| (χ|T|)^{r+2} / (r+2)!) ‖x‖`. -/
theorem evolution_truncatedHamiltonian (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {χ : ℝ} (hχ0 : 0 ≤ χ)
    (hχ : ∀ e, 2 * ‖t e‖ + 4 * ∑ p with e ∈ (plaq p).2.linkList, ‖β p‖ ≤ χ) {k r : ℕ}
    {U U' : UnitaryFlow ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hU : IsGeneratedBy (configBasis V E) U (hermitianHamiltonian D hD Λ plaq β g2 m t))
    (hU' : IsGeneratedBy (configBasis V E) U'
      (hermitianTruncatedHamiltonian D hD Λ (k + r) plaq β g2 m t))
    {x : ℓ²((V → SiteLabel) × (E → LinkLabel), ℂ)}
    (hx : ∀ e, x ∈ cutoffSpace fun q ↦ (q.2 e).1 ≤ k) (T : ℝ) :
    ‖U T x - U' T x‖ ≤ (√(Fintype.card E) * ((χ * |T|) ^ (r + 1) / (r + 1)!) +
      Fintype.card E * ((χ * |T|) ^ (r + 2) / (r + 2)!)) * ‖x‖ := by
  rw [hermitianHamiltonian_eq] at hU
  rw [hermitianTruncatedHamiltonian_eq] at hU'
  exact (isUnitary D hD Λ).truncation_links (isFluxHeight D hD Λ) (isCutoffOf hD Λ (k + r)) plaq β
    (linkPath Λ) t hplaq (fun _ ↦ List.nodup_singleton _) hloop (diagTerm_configBasis D hD Λ g2 m)
    hU hU'
    hχ0 (fun e ↦ (fluxConstant_eq Λ plaq β t e).trans_le (hχ e)) hx T

end Untruncated

end SU2Lattice

end LGT

end
