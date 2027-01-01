/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.Fermionic
import LGTLean.Reduction.FermionElimination.MajoranaVacuum

/-!
# Elimination of the fermions of abelian lattice gauge theory

The fermion elimination of Zohar and Cirac applied to the abelian lattice gauge theory with
staggered fermions of `LGTLean.Models.FluxMatter.Fermionic`, over `ℂ`, on any lattice whose links
join two different vertices and for any order of the links at every vertex. The auxiliary
Majorana modes are adjoined as in `LGTLean.Reduction.FermionElimination.AuxiliaryModes`, with the
total parity of the sites as Klein factor, and the operator `P_ℓ` of a link is the left
translation by an element `z` of the gauge group of order two with character `c(z) = -1`: for
`U(1)` the element `-1` (`P = e^{iπE}`), for `ℤ_{2N}` the element of order two.

The transformed Hamiltonian, projected onto the vacuum of the modes of type II, keeps the
electric and mass terms, multiplies every Wilson loop by its sign factor and coefficient, and
replaces every hopping term `t_e ψ†_x U_e ψ_y` by `-i t_e ξ_e η†_x U_e η_y` and every
`t'_e ψ†_y U_e† ψ_x` by `i t'_e ξ_e η†_y U_e† η_x`, with `η = c ψ` and `ξ_e` the product of the
operators `P` over the links after `e` at its two ends (`Urtrans`). For the square lattice with
the order `h, v, h', v'` this is the transformed Hamiltonian of the source
(`LGT.FluxMatter.globalConj_fermionicHamiltonian_rectangle` in
`LGTLean.Models.FluxMatter.SquareFermionElimination`). The vacuum projection of the modes of
type II is nonzero (`LGT.FluxMatter.eliminationSetup_vacuum_ne_zero`).

The source treats `U(N)` and `SU(2N)`; this is the abelian case, `U(1)` and its subgroups
`ℤ_{2N}`, with one fermion per vertex. The statement for any gauge system is
`LGT.GaugeSystem.globalConj_fermionicHamiltonian`, and the non-abelian instance, `SU(2)` with
two-colour fermions, is `LGT.SU2Lattice.RepBasis.globalConj_hamiltonian` in
`LGTLean.Models.SU2Lattice.FermionElimination` (`docs/paper-gaps/zc18_bulk_sign_factors.tex`).

Source: Zohar and Cirac, arXiv:1805.05347, lines 201–220, `Urtrans` (lines 244–255), `etadef`
(line 267) and the transformed Hamiltonian (lines 278–302); appendix A, lines 466–514 (the
operator `P` for `U(1)` and `ℤ_{2N}`).

## Main definitions

* `LGT.FluxMatter.eliminationSetup` — the fermion elimination of the model.

## Main results

* `LGT.FluxMatter.globalConj_fermionicHamiltonian` — the transformed Hamiltonian.
* `LGT.FluxMatter.eliminationSetup_vacuum_ne_zero` — the vacuum projection of the modes of type
  II is nonzero.
-/

open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson FermionElimination

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* ℂˣ)
  (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c) {V E : Type*} [DecidableEq V]
  [DecidableEq E] (Λ : Lattice V E) (s : V → ℤ) [LinearOrder V] [Fintype V] [Fintype E]

/-- **The fermion elimination of abelian lattice gauge theory with fermions**: the auxiliary
modes with the total parity of the sites as Klein factor, and `P_ℓ` the left translation by an
element `z` with `z² = 1`. Source: arXiv:1805.05347, lines 201–220 and line 144. -/
abbrev eliminationSetup (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    Setup O (AuxAlgebra (Module.End ℂ (StateSpace ℂ F V E)) V E) :=
  (system χ u hc Λ s).eliminationSetup τ z O (fun _ ↦ parity_mul_self) hz

/-- **The transformed Hamiltonian of abelian lattice gauge theory with fermions.** For an
element `z` of order two with `c(z) = -1`, any order of the links and the vacuum projection `Ω`
of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω` with
`H̃ = Σ_e f_e(E_e) + Σ_v m_v n_v + Σ_p β_p c_p ξ_p Tr W(p)
  + Σ_e (-i t_e) ξ_e η†_{src e} U_e η_{dst e} + Σ_e (i t'_e) ξ_e η†_{dst e} U_e† η_{src e}`.
Source: arXiv:1805.05347, lines 278–302 (`H̃_M`, `H̃_E`, `H̃_hor`, `H̃_vert`, `HBtr`). -/
theorem globalConj_fermionicHamiltonian (O : LinkOrder Λ) {z : G} (hcz : c z = -1)
    (hz : z * z = 1) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
    (f : E → F → ℂ) (m : V → ℂ) (t t' : E → ℂ) :
    (eliminationSetup χ u hc Λ s O hz).globalConj
        (physEmb _ V E (fermionicHamiltonian χ u hc Λ s plaq β f m t t')) *
        (eliminationSetup χ u hc Λ s O hz).vacuum =
      (∑ e, physEmb _ V E ((system χ u hc Λ s).linkEmb e (fluxOperator (f e))) +
        (∑ v, physEmb _ V E ((system χ u hc Λ s).matterEmb v (m v • number ℂ)) +
          (∑ p, (β p * O.pathCoeff (plaq p).2) •
              ((eliminationSetup χ u hc Λ s O hz).pathXi (plaq p).2 *
                physEmb _ V E ((system χ u hc Λ s).wilsonLoop (plaq p).2)) +
            (∑ e, (t e * -Complex.I) •
                (((O.xiLinks e).map (eliminationSetup χ u hc Λ s O hz).P).prod *
                  (system χ u hc Λ s).etaHopping τ
                    (.forward e (.nil (Λ.dst e)) : Λ.Path (Λ.src e) (Λ.dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((O.xiLinks e).map (eliminationSetup χ u hc Λ s O hz).P).prod *
                  (system χ u hc Λ s).etaHopping τ
                    (.backward e (.nil (Λ.src e)) : Λ.Path (Λ.dst e) (Λ.src e))))))) *
        (eliminationSetup χ u hc Λ s O hz).vacuum := by
  have hD : charRep c z = -1 := by
    ext
    simp [charRep, hcz]
  have hm : ∀ v, Commute (τ v) ((couplings χ u hc Λ s plaq β f m t t').mass v) := fun v ↦
    (commute_parity_number (𝕜 := ℂ)).smul_right (m v)
  have h := (system χ u hc Λ s).globalConj_fermionicHamiltonian (O := O)
    (hτ := fun _ ↦ parity_mul_self) (hz := hz) τ z hD (fun v ↦ isJWString_parity c (s v))
    (couplings χ u hc Λ s plaq β f m t t') hm (Setup.ffDag_mul_vacuum _)
  rw [fermionicHamiltonian, h]
  simp only [couplings, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    LinkOrder.pathCoeff_forward, LinkOrder.pathCoeff_backward, Setup.pathXi_forward,
    Setup.pathXi_backward]

omit [DecidableEq V] [DecidableEq E] [LinearOrder V] [Fintype V] [Fintype E] in
/-- The state space of the model is nontrivial: it has the basis of product states. -/
theorem nontrivial_stateSpace [Finite V] [Finite E] : Nontrivial (StateSpace ℂ F V E) :=
  nontrivial_of_ne _ 0
    ((tensorBasisBasis ℂ (fun _ : V ↦ Bool) (fun _ : E ↦ F)).ne_zero (fun _ ↦ false, fun _ ↦ 0))

omit [LinearOrder V] in
/-- **The vacuum projection of the modes of type II is nonzero** for the abelian model, so the
transformed Hamiltonian of `LGT.FluxMatter.globalConj_fermionicHamiltonian` acts on a nonzero
operator. Source: arXiv:1805.05347, lines 210–220 and 258–262. -/
theorem eliminationSetup_vacuum_ne_zero (O : LinkOrder Λ) {z : G} (hz : z * z = 1) :
    (eliminationSetup χ u hc Λ s O hz).vacuum ≠ 0 := by
  have := nontrivial_stateSpace (F := F) (V := V) (E := E)
  exact (system χ u hc Λ s).eliminationSetup_vacuum_ne_zero τ z O _ hz

end FluxMatter

end LGT

end
