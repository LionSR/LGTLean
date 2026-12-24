/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Reduction.Digital.PhaseCancellationTorus

/-!
# The unphysical phases of the gauge–matter steps on the model

Appendix B of arXiv:1607.08121 shows that the phases `V_{W'}(θ) = e^{-iθ N_k}` that the
implementation adds to the gauge–matter steps have no physical effect. In
`LGTLean.Reduction.Digital.PhaseCancellation` this is proved in a complete normed algebra, with
the ladder relations `N F = F (N + 1)`, `N B = B (N - 1)` (`LGT.IsLadder`) of the hops `F`, `B`
and the numbers `N` of fermions as hypotheses. Here these hypotheses are proved for the model
`LGT.FiniteGroupFermion.model` of a finite group with staggered fermions on the `L × L` torus,
and appendix B becomes a statement about the model.

* **The site.** On the two-state site `[n, a†] = a†`, `[n, a] = -a` and `u^n a† = u a† u^n`,
  `u^n a = u⁻¹ a u^n` (`LGT.HardCoreBoson.isLadder_number_create`,
  `LGT.HardCoreBoson.isPhased_powNumber_create`), so the sites carry the number operators of
  `LGT.Digital.IsNumberGrading` (`LGT.FiniteGroupFermion.isNumberGrading`). The charge relations of
  the hops `F_k`, `B_k` with the numbers `N_e`, `N_o` of fermions at the even and odd vertices,
  and the removal of the twists `u_x / u_y` by `V = Π_x u_x^{n_x}`, follow for every such model on
  the torus (`LGTLean.Reduction.Digital.PhaseCancellationTorus`).
* **The configurations.** `N_e + N_o` and `V` are diagonal: `N_e + N_o` counts the occupied
  vertices and `V` is `Π_x u_x` over the occupied ones
  (`LGT.FiniteGroupFermion.parityNumber_add_parityNumber`,
  `LGT.FiniteGroupFermion.coe_phaseGaugeUnit`).
* **Appendix B on the model.** When `e^{iLθ} = e^{iLθ'} = 1`, the four gauge–matter steps with
  their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}`, act on every state of `N` fermions as
  `e^{-i(2θ+2θ')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with `V = Π_x u_x^{n_x}` the diagonal
  matrix of `LGT.Digital.phaseGauge` (`LGT.FiniteGroupFermion.phased_gaugeMatter_mul_eq_conj`,
  `LGT.FiniteGroupFermion.phased_gaugeMatter_mulVec_eq`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the phases
`V_{W'}(θ)` (lines 1290–1353), the steps `W'_k` of the complete sequence (lines 1379–1451), and
appendix B, `App:B` (lines 1758–1819).

**Local fix (twisted phases)** and **Scope restriction (torus):** as in
`LGTLean.Reduction.Digital.PhaseCancellation`, the twists are the corrected ones
(`LGT.Digital.phaseFactor`), and on the `L × L` torus the potential is removed by `V` when its
holonomies `e^{iLθ}`, `e^{iLθ'}` are trivial. **Scope restriction (finite groups,
one-dimensional representation, even torus):** the model is that of
`LGTLean.Models.FiniteGroupFermion.Digital`, with one fermionic mode at every vertex. Both are
documented in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.parityNumber` — the numbers `N_e`, `N_o` of fermions.
* `LGT.FiniteGroupFermion.phaseGaugeUnit` — `V = Π_x u_x^{n_x}`.

## Main results

* `LGT.FiniteGroupFermion.isNumberGrading` — the number operators of the sites.
* `LGT.FiniteGroupFermion.phased_gaugeMatter_mul_eq_conj` — **appendix B on the model**.
* `LGT.FiniteGroupFermion.phased_gaugeMatter_mulVec_eq` — the same on a state of `N` fermions,
  with `V` the diagonal matrix of `Π_x u_x^{n_x}`.
-/

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### Appendix B on the model -/

namespace FiniteGroupFermion

open AbelianFlux HardCoreBoson GaugeSystem Digital DigitalPart

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) {L : ℕ} [NeZero L]
  (hL : 2 ∣ L)

/-- The configurations of the links and the matter. -/
local notation "𝒞" => TorusConfig L G (MatterConfig (ZMod L × ZMod L))

/-- The matrices of the configurations. -/
local notation "ℳ" => Matrix 𝒞 𝒞 ℂ

/-- **The number of fermions at the vertices of a parity**: `N_e = Σ_{x even} ψ†(x) ψ(x)` for
`p = 0` and `N_o = Σ_{x odd} ψ†(x) ψ(x)` for `p = 1`. Source: arXiv:1607.08121,
lines 1768–1797. -/
def parityNumber (p : ZMod 2) : ℳ :=
  Digital.parityNumber (torusSystem c hL) hL (fun _ ↦ number ℂ) p

/-- **The total number of fermions is diagonal**: `N_e + N_o` is the diagonal matrix of the
number of occupied vertices of a configuration. Source: arXiv:1607.08121, lines 1799–1803. -/
theorem parityNumber_add_parityNumber :
    parityNumber c hL 0 + parityNumber c hL 1 =
      Matrix.diagonal fun q : 𝒞 ↦
        ((∑ v, ((q.2 : ZMod L × ZMod L → Bool) v).toNat : ℕ) : ℂ) := by
  have hv : ∀ v, (torusSystem c hL).matterEmb v (number ℂ) =
      Matrix.diagonal fun q : 𝒞 ↦
        if (q.2 : ZMod L × ZMod L → Bool) v then 1 else 0 :=
    fun v ↦ GroupElement.matrixSystem_matterEmb_diagEnd _ _ v _
  refine (parityNumber_zero_add_one _ hL _).trans ?_
  rw [Finset.sum_congr rfl fun v _ ↦ hv v, ← diagonal_finsetSum]
  congr 1
  funext q
  push_cast
  exact Finset.sum_congr rfl fun v _ ↦ by cases (q.2 : ZMod L × ZMod L → Bool) v <;> simp

/-- **The sites of the model carry number operators**: the number `ψ†ψ` of the two-state site
satisfies the ladder and phase relations of appendix B. Source: arXiv:1607.08121,
lines 1768–1819. -/
theorem isNumberGrading :
    IsNumberGrading (torusSystem c hL) (fun _ ↦ parity ℂ) (fun _ ↦ number ℂ)
      fun _ ↦ powNumber ℂ where
  commute_string _ := commute_parity_number.symm
  isLadder_ψdag _ _ := isLadder_number_create
  isLadder_ψ _ _ := isLadder_number_annihilate
  pow_mul_pow _ := powNumber_mul_powNumber
  pow_one _ := powNumber_one
  commute_pow_string _ := commute_powNumber_parity
  isPhased_ψdag _ z _ := isPhased_powNumber_create z
  isPhased_ψ _ _ _ h _ := isPhased_powNumber_annihilate h

/-- **The gauge transformation `V = Π_x u_x^{n_x}`** of the fermions, for nonzero numbers `u_x`:
it multiplies every configuration by the product of `u_x` over its occupied vertices
(`LGT.FiniteGroupFermion.coe_phaseGaugeUnit`). Source: arXiv:1607.08121, lines 1812–1819. -/
def phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    ℳˣ :=
  (isNumberGrading c hL).phaseGaugeUnit u hu

/-- **`V = Π_x u_x^{n_x}` is diagonal**: it is the diagonal matrix of the products of `u_x`
over the occupied vertices `x` of a configuration. -/
theorem coe_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (phaseGaugeUnit c hL u hu : ℳ) =
      Matrix.diagonal fun q : 𝒞 ↦
        ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then u v else 1 :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

/-- `V⁻¹` is the diagonal matrix of the products of `u_x⁻¹` over the occupied vertices. -/
theorem coe_phaseGaugeUnit_inv (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (↑(phaseGaugeUnit c hL u hu)⁻¹ : ℳ) =
      Matrix.diagonal fun q : 𝒞 ↦
        ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then (u v)⁻¹ else 1 :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

variable [LinearOrder (ZMod L × ZMod L)] (lamGM : ℂ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB m : ℂ)

/-- **Appendix B on the model**: when `e^{-wL} = e^{-w'L} = 1`, the four gauge–matter steps with
their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` with `W'_k = e^{w' N_k} e^{z H_k} e^{w N_k}`
(`N_k` the number of fermions at the vertices of the parity of `k`), act on every `Y` with
`(N_e + N_o) Y = N Y` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with `V = Π_x u_x^{n_x}`
the gauge transformation of `LGT.Digital.phaseGauge`. For `w = -iθ`, `w' = -iθ'` and `z = -iτ`
the phase is `e^{-i(2θ+2θ')N}` and the condition is `e^{iLθ} = e^{iLθ'} = 1`: the phases have no
physical effect. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mul_eq_conj (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1)
    {Y : ℳ} {N : ℂ} (hY : (parityNumber c hL 0 + parityNumber c hL 1) * Y = N • Y) :
    exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber c hL 1) *
        (exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber c hL 1)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber c hL 0)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber c hL 0)) * Y =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((phaseGaugeUnit c hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))).val *
          (exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical)) *
          (phaseGaugeUnit c hL (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _)
              (Complex.exp_ne_zero _)))⁻¹.val * Y) :=
  (isNumberGrading c hL).phased_gaugeMatter_mul_eq_conj hL
    (K := model c hL elec helec lamE lamB lamGM m) rfl z w w' hw hw' hY

/-- **Appendix B on a state of `N` fermions**: when `e^{-wL} = e^{-w'L} = 1`, the four
gauge–matter steps with their phases act on every state `ψ` supported on the configurations
with `N` occupied vertices as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V` is the
diagonal matrix of `Π_x u_x^{n_x}`, the product of `u_x` over the occupied vertices, with
`u = LGT.Digital.phaseGauge (e^{-w}) (e^{-w'})`. "Within our Hilbert space (since the total
number of fermions is conserved)" the middle phase is global, and the twists are gauged away.
Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mulVec_eq (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1) {N : ℕ} {ψ : 𝒞 → ℂ}
    (hψ : ∀ q : 𝒞, ψ q ≠ 0 →
      ∑ v, ((q.2 : ZMod L × ZMod L → Bool) v).toNat = N) :
    (exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
          exp (w • parityNumber c hL 1) *
        (exp (w' • parityNumber c hL 1) *
          exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
          exp (w • parityNumber c hL 1)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
          exp (w • parityNumber c hL 0)) *
        (exp (w' • parityNumber c hL 0) *
          exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical) *
          exp (w • parityNumber c hL 0))) *ᵥ ψ =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((Matrix.diagonal fun q : 𝒞 ↦
              ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then
                phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v else 1) *
          (exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical)) *
          Matrix.diagonal fun q : 𝒞 ↦
            ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then
              (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v)⁻¹
              else 1) *ᵥ ψ := by
  have hN : (parityNumber c hL 0 + parityNumber c hL 1) *ᵥ ψ = (N : ℂ) • ψ := by
    funext q
    rw [parityNumber_add_parityNumber, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : ψ q = 0
    · simp [h]
    · rw [hψ q h]
  have h := mulVec_eq_smul_mulVec_of_mul_eq (fun Y hY ↦
    phased_gaugeMatter_mul_eq_conj c hL lamGM elec helec lamE lamB m z w w' hw hw' hY) hN
  rwa [coe_phaseGaugeUnit, coe_phaseGaugeUnit_inv] at h

end FiniteGroupFermion

end LGT
