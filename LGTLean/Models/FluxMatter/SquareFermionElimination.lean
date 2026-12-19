/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FluxMatter.FermionElimination
import LGTLean.Reduction.FermionElimination.SquareOrder

/-!
# Elimination of the fermions of abelian lattice gauge theory on the square lattice

The fermion elimination of Zohar and Cirac for the abelian lattice gauge theory with fermions of
`LGTLean.Models.FluxMatter.Fermionic` on the square lattice `LGT.squareRectangle m n` with open
boundaries, with the order `h, v, h', v'` of the links of the source
(`LGT.FermionElimination.squareOrder`), the plaquettes `LGT.rectanglePlaquette` and any
Jordan–Wigner order of the vertices. The transformed Hamiltonian, projected onto the vacuum of
the modes of type II (which is nonzero, `LGT.FluxMatter.eliminationSetup_vacuum_ne_zero`), is
`H̃ = H̃_E + H̃_M + H̃_B + H̃_hor + H̃_vert` with

* `H̃_B = Σ_p β_p ξ_p Tr W(p)`, `ξ_p = P_a P_b ∏_{M} P` with `M` the upper and left links at the
  upper left corner of the plaquette that exist (`ξ_p = P_a P_b P_e P_f` in the bulk, `HBtr`);
* `H̃_hor = Σ_h (-i t_h) ξ_h η†_x U_h η_y + Σ_h (i t'_h) ξ_h η†_y U_h† η_x`, with
  `ξ_h = P_{x,2} P_{x,3} P_{x,4} P_{y,4}` (`sgnfactors`);
* `H̃_vert` likewise with `ξ_v = P_{x,3} P_{x,4}`;

the links missing at the boundary left out of the sign factors. In the bulk these are the
displayed formulas of the source.

The model has abelian links with one fermion per vertex, as in
`LGTLean.Models.FluxMatter.FermionElimination`; the non-abelian instance on the rectangle is
`LGT.SU2Lattice.RepBasis.globalConj_hamiltonian_rectangle`
(`docs/paper-gaps/zc18_bulk_sign_factors.tex`).

Source: Zohar and Cirac, arXiv:1805.05347, `Urtrans` and `sgnfactors` (lines 244–255), the
transformed Hamiltonian (lines 275–302) and `HBtr` (lines 294–301), Fig. 2a, 2c, 2d.

## Main results

* `LGT.FluxMatter.globalConj_fermionicHamiltonian_rectangle` — the transformed Hamiltonian on the
  square lattice.
-/

open ManyBody

noncomputable section

namespace LGT

namespace FluxMatter

open AbelianFlux HardCoreBoson FermionElimination

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F] (χ : Multiplicative F →* G →* ℂˣ)
  (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c) {m n : ℕ}
  [LinearOrder (Fin (m + 1) × Fin (n + 1))] (s : Fin (m + 1) × Fin (n + 1) → ℤ)

/-- **The transformed Hamiltonian of abelian lattice gauge theory with fermions on the square
lattice.** For the order `h, v, h', v'`, an element `z` of order two with `c(z) = -1` and the
vacuum projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω`, where `H̃` keeps the electric
and mass terms, multiplies the Wilson loop of every plaquette by `ξ_p = P_a P_b ∏_{M} P`, and
replaces the hopping along and against every horizontal link `h` by `-i t_h ξ_h η†_x U_h η_y` and
`i t'_h ξ_h η†_y U_h† η_x` with `ξ_h` the product of `P` over `squareXiHor h`, and likewise for
the vertical links with `squareXiVert`. Source: arXiv:1805.05347, lines 275–302 (`H̃_M`, `H̃_E`,
`H̃_hor`, `H̃_vert`, `HBtr`) and `sgnfactors` (lines 250–253). -/
theorem globalConj_fermionicHamiltonian_rectangle {z : G} (hcz : c z = -1) (hz : z * z = 1)
    (β : Fin m × Fin n → ℂ) (f : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → F → ℂ)
    (mass : Fin (m + 1) × Fin (n + 1) → ℂ)
    (t t' : (Fin m × Fin (n + 1)) ⊕ (Fin (m + 1) × Fin n) → ℂ) :
    (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).globalConj
        (physEmb _ _ _ (fermionicHamiltonian χ u hc (squareRectangle m n) s
          (fun p ↦ ⟨_, rectanglePlaquette p⟩) β f mass t t')) *
        (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).vacuum =
      (∑ e, physEmb _ _ _ ((system χ u hc (squareRectangle m n) s).linkEmb e
          (fluxOperator (f e))) +
        (∑ v, physEmb _ _ _ ((system χ u hc (squareRectangle m n) s).matterEmb v
            (mass v • number ℂ)) +
          (∑ p, β p •
              ((eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).P
                  (.inl (p.1, p.2.castSucc)) *
                (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).P
                  (.inr (p.1.succ, p.2)) *
                ((squarePlaquetteM p).map
                  (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).P).prod *
                physEmb _ _ _ ((system χ u hc (squareRectangle m n) s).wilsonLoop
                  (rectanglePlaquette p))) +
            ((∑ h, (t (.inl h) * -Complex.I) •
                (((squareXiHor h).map
                    (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).P).prod *
                  (system χ u hc (squareRectangle m n) s).etaHopping τ
                    (.forward (Sum.inl h) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).src (.inl h)) ((squareRectangle m n).dst (.inl h)))) +
              ∑ v, (t (.inr v) * -Complex.I) •
                (((squareXiVert v).map
                    (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).P).prod *
                  (system χ u hc (squareRectangle m n) s).etaHopping τ
                    (.forward (Sum.inr v) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).src (.inr v)) ((squareRectangle m n).dst (.inr v))))) +
              (∑ h, (t' (.inl h) * Complex.I) •
                (((squareXiHor h).map
                    (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).P).prod *
                  (system χ u hc (squareRectangle m n) s).etaHopping τ
                    (.backward (Sum.inl h) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).dst (.inl h)) ((squareRectangle m n).src (.inl h)))) +
              ∑ v, (t' (.inr v) * Complex.I) •
                (((squareXiVert v).map
                    (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).P).prod *
                  (system χ u hc (squareRectangle m n) s).etaHopping τ
                    (.backward (Sum.inr v) (.nil _) : (squareRectangle m n).Path
                      ((squareRectangle m n).dst (.inr v))
                      ((squareRectangle m n).src (.inr v))))))))) *
        (eliminationSetup χ u hc (squareRectangle m n) s (squareOrder m n) hz).vacuum := by
  rw [globalConj_fermionicHamiltonian χ u hc (squareRectangle m n) s (squareOrder m n) hcz hz]
  simp only [Fintype.sum_sum_type (f := fun e ↦ (t e * -Complex.I) • _),
    Fintype.sum_sum_type (f := fun e ↦ (t' e * Complex.I) • _),
    squareOrder_pathCoeff_rectanglePlaquette, Setup.pathXi_rectanglePlaquette,
    squareOrder_xiLinks_inl, squareOrder_xiLinks_inr, mul_one]

end FluxMatter

end LGT

end
