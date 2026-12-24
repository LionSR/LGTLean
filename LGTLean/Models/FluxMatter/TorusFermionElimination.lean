/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionElimination
import LGTLean.Reduction.FermionElimination.TorusOrder

/-!
# Elimination of the fermions of abelian lattice gauge theory on the torus

The fermion elimination of Zohar and Cirac for the abelian lattice gauge theory with fermions of
`LGTLean.Models.FluxMatter.Fermionic` on the square lattice `LGT.squareTorus L` on the `L × L`
torus, `L ≥ 2`, with the order `h, v, h', v'` of the links of the source
(`LGT.FermionElimination.torusOrder`), the plaquettes `LGT.squareTorusPlaquettes` and any
Jordan–Wigner order of the vertices. Every vertex of the torus has its four links, so the
transformed Hamiltonian, projected onto the vacuum of the modes of type II (which is nonzero,
`LGT.FluxMatter.eliminationSetup_vacuum_ne_zero`), is that of the bulk of the source at every
vertex:

* `H̃_B = Σ_p β_p ξ_p Tr W(p)`, `ξ_p = P_a P_b P_e P_f` (`HBtr`);
* `H̃_hor = Σ_h (-i t_h) ξ_h η†_x U_h η_y + Σ_h (i t'_h) ξ_h η†_y U_h† η_x`, with
  `ξ_h = P_{x,2} P_{x,3} P_{x,4} P_{y,4}` (`sgnfactors`);
* `H̃_vert` likewise with `ξ_v = P_{x,3} P_{x,4}`.

The Jordan–Wigner strings of the global fermions wind around the torus, but the transformed
Hamiltonian contains only the local hard-core bosons `η = c ψ` and the local operators `P`. The
source discusses periodic boundary conditions only for the auxiliary `ℤ₂` field (line 446); the
torus is an extension.

The model has abelian links with one fermion per vertex, as in
`LGTLean.Models.FluxMatter.FermionElimination`; the non-abelian instance on the torus is
`LGT.SU2Lattice.RepBasis.globalConj_hamiltonian_torus`
(`docs/paper-gaps/zc18_bulk_sign_factors.tex`).

Source: Zohar and Cirac, arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), the
transformed Hamiltonian (lines 278–302) and `HBtr` (lines 294–301), Fig. 2a, 2c, 2d.

## Main results

* `LGT.FluxMatter.globalConj_fermionicHamiltonian_torus` — the transformed Hamiltonian on the
  torus.
-/

open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson FermionElimination

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* ℂˣ)
  (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c) {L : ℕ} [Fact (1 < L)]
  [LinearOrder (ZMod L × ZMod L)] (s : ZMod L × ZMod L → ℤ)

/-- **The transformed Hamiltonian of abelian lattice gauge theory with fermions on the torus.**
For the order `h, v, h', v'`, an element `z` of order two with `c(z) = -1` and the vacuum
projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω`, where `H̃` keeps the electric and mass
terms, multiplies the Wilson loop of the plaquette at `v` by `ξ_p = P_a P_b P_e P_f`, and
replaces the hopping along and against every link `e` by `-i t_e ξ_e η†_x U_e η_y` and
`i t'_e ξ_e η†_y U_e† η_x` with `ξ_e` the product of `P` over `torusXi e`. Source:
arXiv:1805.05347, lines 278–302 (`H̃_M`, `H̃_E`, `H̃_hor`, `H̃_vert`, `HBtr`) and `sgnfactors`
(lines 250–253). -/
theorem globalConj_fermionicHamiltonian_torus {z : G} (hcz : c z = -1) (hz : z * z = 1)
    (β : ZMod L × ZMod L → ℂ) (f : (ZMod L × ZMod L) × Bool → F → ℂ)
    (mass : ZMod L × ZMod L → ℂ) (t t' : (ZMod L × ZMod L) × Bool → ℂ) :
    (eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).globalConj
        (physEmb _ _ _ (fermionicHamiltonian χ u hc (squareTorus L) s
          (squareTorusPlaquettes L) β f mass t t')) *
        (eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).vacuum =
      (∑ e, physEmb _ _ _ ((system χ u hc (squareTorus L) s).linkEmb e
          (fluxOperator (f e))) +
        (∑ v, physEmb _ _ _ ((system χ u hc (squareTorus L) s).matterEmb v
            (mass v • number ℂ)) +
          (∑ v, β v •
              ((eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).P (v, false) *
                (eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).P
                  ((v.1 + 1, v.2), true) *
                ((torusPlaquetteM v).map
                  (eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).P).prod *
                physEmb _ _ _ ((system χ u hc (squareTorus L) s).wilsonLoop
                  (squarePlaquette v))) +
            (∑ e, (t e * -Complex.I) •
                (((torusXi e).map
                    (eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).P).prod *
                  (system χ u hc (squareTorus L) s).etaHopping τ
                    (.forward e (.nil _) : (squareTorus L).Path
                      ((squareTorus L).src e) ((squareTorus L).dst e))) +
              ∑ e, (t' e * Complex.I) •
                (((torusXi e).map
                    (eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).P).prod *
                  (system χ u hc (squareTorus L) s).etaHopping τ
                    (.backward e (.nil _) : (squareTorus L).Path
                      ((squareTorus L).dst e) ((squareTorus L).src e))))))) *
        (eliminationSetup χ u hc (squareTorus L) s (torusOrder L) hz).vacuum := by
  rw [globalConj_fermionicHamiltonian χ u hc (squareTorus L) s (torusOrder L) hcz hz]
  simp only [squareTorusPlaquettes, torusOrder_pathCoeff_squarePlaquette,
    Setup.pathXi_squarePlaquette, torusOrder_xiLinks, mul_one]

end FluxMatter

end LGT

end
