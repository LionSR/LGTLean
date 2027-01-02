/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.PhaseCancellation

/-!
# The digital simulation on the open square lattice and on the torus

The statements of arXiv:1607.08121 for the model with staggered fermionic spinors in a
representation `D` of a finite gauge group (`LGTLean.Models.FiniteGroupFermion.Colour`), on the
lattice that the source counts, the open `L × L` lattice with `(L-1)²` plaquettes and `2L(L-1)`
links (line 1490), and on the `L × L` torus for even `L`. Both are instances of the theorems on a
lattice with even–odd splittings (`LGT.Digital.LinkSplitting`, `LGT.Digital.EvenOddSplitting`).

* **Convergence.** `n` digital time steps of time `t/n`, with one control for each even plaquette,
  act on `|ψ⟩ ⊗ |e, …, e⟩` as `e^{-iHt}` in the limit `n → ∞`.
* **The phases.** The four gauge–matter steps with their phases `V_{W'}(θ)` act on states of `N`
  fermions as the steps without them, up to the global phase `e^{-i(2θ+2θ')N}` and a fixed diagonal
  change of basis: on the open lattice for all `θ`, `θ'`, on the torus when
  `e^{iLθ} = e^{iLθ'} = 1`.

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the scheme
(lines 381–709), appendix B (lines 1758–1819) and the numbers of plaquettes and links (line 1490).

**Local fix (twisted phases):** as in `LGTLean.Reduction.Digital.PhaseCancellation`. **Scope
restriction (finite groups):** as in `LGTLean.Models.FiniteGroupFermion.Colour`. Both are documented
in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main results

* `LGT.FiniteGroupFermion.Colour.tendsto_digitalStep_rectangle`,
  `LGT.FiniteGroupFermion.Colour.tendsto_digitalStep_torus` — the simulation converges to
  `e^{-iHt}`.
* `LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_rectangle`,
  `LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_torus` — appendix B.
-/

open Matrix NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

namespace Colour

open Digital FermionFock

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [LinearOrder n] (D : G →* Matrix n n ℂ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink D).invariants) (lamE lamB lamGM M : ℂ)

section Open

variable (a b : ℕ) [LinearOrder (Fin (a + 1) × Fin (b + 1))]

set_option synthInstance.maxSize 1000 in
/-- **The digital simulation on the open lattice converges to the evolution**: with `a × b`
plaquettes, `a = b = L - 1` in the source, as the number `k` of time steps grows, their action on
`|ψ⟩ ⊗ |e, …, e⟩` tends to `e^{-iHt} ⊗ |e, …, e⟩` (`z = -it`). Source: arXiv:1607.08121,
lines 449–452 and 703–709, on the lattice of line 1490. -/
theorem tendsto_digitalStep_rectangle (z : ℂ) :
    Tendsto (fun k : ℕ ↦ ‖digitalStep (rectangleLinks a b) (rectanglePlaquettes a b)
            (fun _ ↦ parityOp n)
            (model D (rectangleLinks a b) (squareRectanglePlaquettes _ _) elec helec lamE lamB lamGM
                M)
            (isGroupElementBasis D _ _) (fun _ ↦ lamGM) (fun _ ↦ star lamGM) (z / k) ^ k *
          controlsKet (rectanglePlaquettes a b) G _ -
        controlsKet (rectanglePlaquettes a b) G _ *
          exp (z • (model D (rectangleLinks a b) (squareRectanglePlaquettes _ _) elec helec lamE
              lamB
              lamGM
            M).fermionicHamiltonian fun _ ↦ parityOp n)‖)
      atTop (𝓝 0) :=
  tendsto_digitalStep_pow_mul_attachKet _ _
    (hasDigitalStep D (rectangleLinks a b) (squareRectanglePlaquettes _ _) elec helec lamE lamB
        lamGM M) z

/-- **The phases of the gauge–matter steps have no effect on the open lattice**, for all angles:
appendix B with `u_x = ζ^{-x₁} ζ'^{x₂} c_x`. Source: arXiv:1607.08121, lines 1758–1819, on the
lattice of line 1490. -/
theorem phased_gaugeMatter_rectangle (z w w' : ℂ) :
    ∃ u : Fin (a + 1) × Fin (b + 1) → ℂ, (∀ v, u v ≠ 0) ∧
      ∀ {N : ℕ} {ψ : SystemConfig _ G (MatterConfig (Fin (a + 1) × Fin (b + 1)) n) → ℂ},
        (∀ q, ψ q ≠ 0 → ∑ v, ((q.2 : _ → Finset n) v).card = N) →
        phasedGaugeMatterProduct (parts D (rectangleLinks a b) (rectanglePlaquettes a b)
                (squareRectanglePlaquettes _ _) elec helec lamE lamB lamGM M)
              ((fermionNumber D (rectangleLinks a b)).parityNumber (rectangleLinks a b) 0)
              ((fermionNumber D (rectangleLinks a b)).parityNumber (rectangleLinks a b) 1)
              z w w' *ᵥ ψ =
          Complex.exp ((2 * w + 2 * w') * N) •
            ((diagonal fun q ↦ ∏ v, u v ^ ((q.2 : _ → Finset n) v).card) *
              gaugeMatterProduct (parts D (rectangleLinks a b) (rectanglePlaquettes a b)
                (squareRectanglePlaquettes _ _) elec helec lamE lamB lamGM M) z *
              diagonal fun q ↦ ∏ v, (u v)⁻¹ ^ ((q.2 : _ → Finset n) v).card) *ᵥ ψ :=
  have hu := isPhasePotential_rectangle a b (Complex.exp_ne_zero (-w)) (Complex.exp_ne_zero (-w'))
  ⟨_, hu.ne_zero, fun hψ ↦ phased_gaugeMatter_mulVec_eq D _ _ _ _ _ helec _ _ _ z w w' hu hψ⟩

end Open

section Torus

variable {L : ℕ} [NeZero L] (hL : 2 ∣ L) [LinearOrder (ZMod L × ZMod L)]

set_option synthInstance.maxSize 1000 in
/-- **The digital simulation on the torus of even size converges to the evolution.** Source:
arXiv:1607.08121, lines 449–452 and 703–709. -/
theorem tendsto_digitalStep_torus (z : ℂ) :
    Tendsto (fun k : ℕ ↦ ‖digitalStep (torusLinks hL) (torusPlaquettes hL)
            (fun _ ↦ parityOp n)
            (model D (torusLinks hL) (squareTorusPlaquettes L) elec helec lamE lamB lamGM M)
            (isGroupElementBasis D _ _) (fun _ ↦ lamGM) (fun _ ↦ star lamGM) (z / k) ^ k *
          controlsKet (torusPlaquettes hL) G _ -
        controlsKet (torusPlaquettes hL) G _ *
          exp (z • (model D (torusLinks hL) (squareTorusPlaquettes L) elec helec lamE lamB lamGM
            M).fermionicHamiltonian fun _ ↦ parityOp n)‖)
      atTop (𝓝 0) :=
  tendsto_digitalStep_pow_mul_attachKet _ _
    (hasDigitalStep D (torusLinks hL) (squareTorusPlaquettes L) elec helec lamE lamB lamGM M) z

/-- **The phases of the gauge–matter steps have no effect on the torus** when their holonomies
around the two cycles are trivial, `e^{-wL} = e^{-w'L} = 1`. Source: arXiv:1607.08121, lines
1758–1819. -/
theorem phased_gaugeMatter_torus (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1) :
    ∃ u : ZMod L × ZMod L → ℂ, (∀ v, u v ≠ 0) ∧
      ∀ {N : ℕ} {ψ : SystemConfig _ G (MatterConfig (ZMod L × ZMod L) n) → ℂ},
        (∀ q, ψ q ≠ 0 → ∑ v, ((q.2 : _ → Finset n) v).card = N) →
        phasedGaugeMatterProduct (parts D (torusLinks hL) (torusPlaquettes hL)
                (squareTorusPlaquettes L) elec helec lamE lamB lamGM M)
              ((fermionNumber D (torusLinks hL)).parityNumber (torusLinks hL) 0)
              ((fermionNumber D (torusLinks hL)).parityNumber (torusLinks hL) 1)
              z w w' *ᵥ ψ =
          Complex.exp ((2 * w + 2 * w') * N) •
            ((diagonal fun q ↦ ∏ v, u v ^ ((q.2 : _ → Finset n) v).card) *
              gaugeMatterProduct (parts D (torusLinks hL) (torusPlaquettes hL)
                (squareTorusPlaquettes L) elec helec lamE lamB lamGM M) z *
              diagonal fun q ↦ ∏ v, (u v)⁻¹ ^ ((q.2 : _ → Finset n) v).card) *ᵥ ψ :=
  have hu := isPhasePotential_torus hL (Complex.exp_ne_zero (-w)) (Complex.exp_ne_zero (-w')) hw hw'
  ⟨_, hu.ne_zero, fun hψ ↦ phased_gaugeMatter_mulVec_eq D _ _ _ _ _ helec _ _ _ z w w' hu hψ⟩

end Torus

end Colour

end FiniteGroupFermion

end LGT
