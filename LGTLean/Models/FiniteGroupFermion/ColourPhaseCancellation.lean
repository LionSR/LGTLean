/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Colour
import LGTLean.Reduction.Digital.PhaseCancellationTorus

/-!
# The unphysical phases of the gauge–matter steps with fermions of `N` colours

Appendix B of arXiv:1607.08121 on the model `LGT.FiniteGroupFermion.Colour.model`, the staggered
spinors in a representation `D : G →* Matrix n n ℂ` of any dimension. The argument is that of
`LGTLean.Models.FiniteGroupFermion.PhaseCancellation`, with the number of fermions of a vertex
the number `|s|` of occupied colours, `Σ_m ψ†_m ψ_m`.

* **The site.** In the occupation basis `[N, ψ†_m] = ψ†_m`, `[N, ψ_m] = -ψ_m`,
  `u^N ψ†_m = u ψ†_m u^N` and `u^N ψ_m = u⁻¹ ψ_m u^N` for every colour `m`
  (`LGT.FermionFock.isLadder_number_ψdag`, `LGT.FermionFock.isPhased_powNumber_ψdag` and their
  companions in `LGTLean.Realization.FermionFockBasis`).
* **The model.** The sites carry number operators
  (`LGT.FiniteGroupFermion.Colour.isNumberGrading`), so the charge relations of the hops and the
  removal of the twists `u_x / u_y` by `V = Π_x u_x^{N_x}` are those of
  `LGTLean.Reduction.Digital.PhaseCancellationTorus`. In the basis of the configurations
  `N_e + N_o` is the diagonal matrix of the total number of occupied colours and `V` that of
  `Π_x u_x^{|s_x|}`.
* **Appendix B on the model.** When `e^{iLθ} = e^{iLθ'} = 1`, the phased steps
  `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` act on every state of `N` fermions as
  `e^{-i(2θ+2θ')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`
  (`LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_mulVec_eq`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the phases
`V_{W'}(θ)` (lines 1290–1353), the steps `W'_k` of the complete sequence (lines 1379–1451), and
appendix B, `App:B` (lines 1758–1819).

**Local fix (twisted phases)**, **Scope restriction (torus)** and **Scope restriction (finite
groups, even torus):** as in `LGTLean.Models.FiniteGroupFermion.PhaseCancellation` and
`LGTLean.Models.FiniteGroupFermion.Colour`: the twists are the corrected ones
(`LGT.Digital.phaseFactor`), the potential is removed when its holonomies `e^{iLθ}`, `e^{iLθ'}`
are trivial, and the group is finite. Documented in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.Colour.parityNumber` — the numbers `N_e`, `N_o` of fermions.
* `LGT.FiniteGroupFermion.Colour.phaseGaugeUnit` — `V = Π_x u_x^{N_x}`.

## Main results

* `LGT.FiniteGroupFermion.Colour.isNumberGrading` — the number operators of the sites.
* `LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_mul_eq_conj` — **appendix B on the model**.
* `LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_mulVec_eq` — the same on a state of `N`
  fermions.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### Appendix B on the model -/

namespace FiniteGroupFermion

namespace Colour

open GaugeSystem Digital DigitalPart FermionFock

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [LinearOrder n] (D : G →* Matrix n n ℂ) {L : ℕ} [NeZero L] (hL : 2 ∣ L)

/-- The configurations of the links and the matter. -/
local notation "𝒞" => TorusConfig L G (MatterConfig L n)

/-- The matrices of the configurations. -/
local notation "ℳ" => Matrix 𝒞 𝒞 ℂ

/-- **The number of fermions at the vertices of a parity**: `N_e = Σ_{x even} ψ†_m(x) ψ_m(x)` for
`p = 0` and `N_o = Σ_{x odd} ψ†_m(x) ψ_m(x)` for `p = 1`, summed over the colours. Source:
arXiv:1607.08121, lines 1768–1797. -/
def parityNumber (p : ZMod 2) : ℳ :=
  Digital.parityNumber (torusSystem D hL) hL (fun _ ↦ numberOp n) p

/-- **The total number of fermions is diagonal**: `N_e + N_o` is the diagonal matrix of the
total number of occupied colours of a configuration. Source: arXiv:1607.08121,
lines 1799–1803. -/
theorem parityNumber_add_parityNumber :
    parityNumber D hL 0 + parityNumber D hL 1 =
      Matrix.diagonal fun q : 𝒞 ↦
        ((∑ v, ((q.2 : ZMod L × ZMod L → Finset n) v).card : ℕ) : ℂ) := by
  have hv : ∀ v, (torusSystem D hL).matterEmb v (numberOp n) =
      Matrix.diagonal fun q : 𝒞 ↦
        (((q.2 : ZMod L × ZMod L → Finset n) v).card : ℂ) :=
    fun v ↦ GroupElement.matrixSystem_matterEmb_diagEnd _ _ v _
  refine (parityNumber_zero_add_one _ hL _).trans ?_
  rw [Finset.sum_congr rfl fun v _ ↦ hv v, ← diagonal_finsetSum]
  congr 1
  funext q
  push_cast
  rfl

/-- **The sites of the model carry number operators**: in the occupation basis the
number `|s|` of occupied colours satisfies the ladder and phase relations of appendix B. Source:
arXiv:1607.08121, lines 1768–1819. -/
theorem isNumberGrading :
    IsNumberGrading (torusSystem D hL) (fun _ ↦ parityOp n) (fun _ ↦ numberOp n)
      fun _ ↦ powNumber n where
  commute_string _ := commute_number_parity
  isLadder_ψdag v := isLadder_number_ψdag D (staggeredChar D hL v)
  isLadder_ψ v := isLadder_number_ψ D (staggeredChar D hL v)
  pow_mul_pow _ := powNumber_mul_powNumber
  pow_one _ := powNumber_one
  commute_pow_string _ := commute_powNumber_parity
  isPhased_ψdag v := isPhased_powNumber_ψdag D (staggeredChar D hL v)
  isPhased_ψ v _ _ := isPhased_powNumber_ψ D (staggeredChar D hL v)

/-- **The gauge transformation `V = Π_x u_x^{N_x}`** of the fermions, for nonzero numbers `u_x`
and `N_x` the number of fermions of all colours at `x`: it multiplies every configuration by
`Π_x u_x^{|s_x|}` (`LGT.FiniteGroupFermion.Colour.coe_phaseGaugeUnit`). Source:
arXiv:1607.08121, lines 1812–1819. -/
def phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    ℳˣ :=
  (isNumberGrading D hL).phaseGaugeUnit u hu

/-- **`V = Π_x u_x^{N_x}` is diagonal**: it is the diagonal matrix of `Π_x u_x^{|s_x|}`, with
`s_x` the occupied colours at `x`. -/
theorem coe_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (phaseGaugeUnit D hL u hu : ℳ) =
      Matrix.diagonal fun q : 𝒞 ↦
        ∏ v, u v ^ ((q.2 : ZMod L × ZMod L → Finset n) v).card :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

/-- `V⁻¹` is the diagonal matrix of `Π_x u_x^{-|s_x|}`. -/
theorem coe_phaseGaugeUnit_inv (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (↑(phaseGaugeUnit D hL u hu)⁻¹ : ℳ) =
      Matrix.diagonal fun q : 𝒞 ↦
        ∏ v, (u v)⁻¹ ^ ((q.2 : ZMod L × ZMod L → Finset n) v).card :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

variable [LinearOrder (ZMod L × ZMod L)] (lamGM : ℂ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink D).invariants) (lamE lamB m : ℂ)

/-- **Appendix B on the model**: when `e^{-wL} = e^{-w'L} = 1`, the four gauge–matter steps with
their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` with `W'_k = e^{w' N_k} e^{z H_k} e^{w N_k}`
(`N_k` the number of fermions of all colours at the vertices of the parity of `k`), act on every
`Y` with `(N_e + N_o) Y = N Y` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with
`V = Π_x u_x^{N_x}` the gauge transformation of `LGT.Digital.phaseGauge`. For `w = -iθ`,
`w' = -iθ'` and `z = -iτ` the phase is `e^{-i(2θ+2θ')N}` and the condition is
`e^{iLθ} = e^{iLθ'} = 1`. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mul_eq_conj (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1)
    {Y : ℳ} {N : ℂ} (hY : (parityNumber D hL 0 + parityNumber D hL 1) * Y = N • Y) :
    exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber D hL 1) *
        (exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber D hL 1)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber D hL 0)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber D hL 0)) * Y =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((phaseGaugeUnit D hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))).val *
          (exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical)) *
          (phaseGaugeUnit D hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _)
              (Complex.exp_ne_zero _)))⁻¹.val * Y) :=
  (isNumberGrading D hL).phased_gaugeMatter_mul_eq_conj hL
    (K := model D hL elec helec lamE lamB lamGM m) rfl z w w' hw hw' hY

/-- **Appendix B on a state of `N` fermions**: when `e^{-wL} = e^{-w'L} = 1`, the four
gauge–matter steps with their phases act on every state `ψ` supported on the configurations
with `N` occupied colours in all as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V`
is the diagonal matrix of `Π_x u_x^{|s_x|}` with `u = LGT.Digital.phaseGauge (e^{-w}) (e^{-w'})`.
"Within our Hilbert space (since the total number of fermions is conserved)" the middle phase is
global, and the twists are gauged away. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mulVec_eq (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1) {N : ℕ} {ψ : 𝒞 → ℂ}
    (hψ : ∀ q : 𝒞, ψ q ≠ 0 →
      ∑ v, ((q.2 : ZMod L × ZMod L → Finset n) v).card = N) :
    (exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber D hL 1) *
        (exp (w' • parityNumber D hL 1) *
          exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber D hL 1)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber D hL 0)) *
        (exp (w' • parityNumber D hL 0) *
          exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber D hL 0))) *ᵥ ψ =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((Matrix.diagonal fun q : 𝒞 ↦
              ∏ v, phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v ^
                ((q.2 : ZMod L × ZMod L → Finset n) v).card) *
          (exp (z • parts D hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts D hL elec helec lamE lamB lamGM m evenVertical)) *
          Matrix.diagonal fun q : 𝒞 ↦
            ∏ v, (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v)⁻¹ ^
              ((q.2 : ZMod L × ZMod L → Finset n) v).card) *ᵥ ψ := by
  have hN : (parityNumber D hL 0 + parityNumber D hL 1) *ᵥ ψ = (N : ℂ) • ψ := by
    funext q
    rw [parityNumber_add_parityNumber, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : ψ q = 0
    · simp [h]
    · rw [hψ q h]
  have h := mulVec_eq_smul_mulVec_of_mul_eq (fun Y hY ↦
    phased_gaugeMatter_mul_eq_conj D hL lamGM elec helec lamE lamB m z w w' hw hw' hY) hN
  rwa [coe_phaseGaugeUnit, coe_phaseGaugeUnit_inv] at h

end Colour

end FiniteGroupFermion

end LGT
