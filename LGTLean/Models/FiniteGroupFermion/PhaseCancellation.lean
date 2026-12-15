/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Digital
import LGTLean.Reduction.Digital.PhaseCancellation

/-!
# The unphysical phases of the gauge–matter steps on the model

Appendix B of arXiv:1607.08121 shows that the phases `V_{W'}(θ) = e^{-iθ N_k}` that the
implementation adds to the gauge–matter steps have no physical effect. In
`LGTLean.Reduction.Digital.PhaseCancellation` this is proved in a complete normed algebra, with
the ladder relations `N F = F (N + 1)`, `N B = B (N - 1)` (`LGT.IsLadder`) of the hops `F`, `B`
and the numbers `N` of fermions as hypotheses. Here these hypotheses are proved for the model
`LGT.FiniteGroupFermion.model` of a finite group with staggered fermions on the `L × L` torus,
and appendix B becomes a statement about the model.

* **Ladder and phase relations.** On any lattice the hop `ψ†_x W(p) ψ_y` shifts the number of
  fermions at the vertices of a set `s` by `[x ∈ s] - [y ∈ s]`
  (`LGT.GaugeSystem.isLadder_sum_matterEmb_fermionHopping`), and a product `Π_v u_v` of on-site
  elements multiplies it by a phase (`LGT.GaugeSystem.isPhased_jwStringOn_fermionHopping`). On
  the two-state site `[n, a†] = a†`, `[n, a] = -a` and `u^n a† = u a† u^n`, `u^n a = u⁻¹ a u^n`
  (`LGT.HardCoreBoson.isLadder_number_create`, `LGT.HardCoreBoson.isPhased_powNumber_create`).
* **The model.** The hops of each of the four link sets, `F_k = λ_GM Σ_e ψ†_x U_e ψ_y` forward and
  `B_k = λ̄_GM Σ_e ψ†_y U_e† ψ_x` back, add up to the gauge–matter part `H_k`
  (`LGT.FiniteGroupFermion.parts_eq_twist`); with `N_e`, `N_o` the numbers of fermions at the
  even and odd vertices they satisfy the charge relations of appendix B
  (`LGT.FiniteGroupFermion.isChargedHopping`), and the total number commutes with the hopping.
  With `u_x^{n_x}` the operator multiplying the occupied state of the vertex `x` by `u_x`,
  `V = Π_x u_x^{n_x}` removes the twists `u_x / u_y` (`LGT.FiniteGroupFermion.isPhaseGauge`).
  In the basis of the configurations `N_e + N_o` and `V` are diagonal: `N_e + N_o` counts the
  occupied vertices and `V` is `Π_x u_x` over the occupied ones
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
* `LGT.FiniteGroupFermion.forwardHop`, `LGT.FiniteGroupFermion.backwardHop` — `F_k`, `B_k`.
* `LGT.FiniteGroupFermion.phaseGaugeUnit` — `V = Π_x u_x^{n_x}`.

## Main results

* `LGT.FiniteGroupFermion.isChargedHopping` — the charge relations of the hops of the model.
* `LGT.FiniteGroupFermion.isPhaseGauge` — `V` removes the twists `u_x / u_y`.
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

/-- **The number of fermions at the vertices of a parity**: `N_e = Σ_{x even} ψ†(x) ψ(x)` for
`p = 0` and `N_o = Σ_{x odd} ψ†(x) ψ(x)` for `p = 1`. Source: arXiv:1607.08121,
lines 1768–1797. -/
def parityNumber (p : ZMod 2) :
    Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
  ∑ v with plaquetteParity hL v = p, (torusSystem c hL).matterEmb v (number ℂ)

/-- **The total number of fermions is diagonal**: `N_e + N_o` is the diagonal matrix of the
number of occupied vertices of a configuration. Source: arXiv:1607.08121, lines 1799–1803. -/
theorem parityNumber_add_parityNumber :
    parityNumber c hL 0 + parityNumber c hL 1 =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        ((∑ v, ((q.2 : ZMod L × ZMod L → Bool) v).toNat : ℕ) : ℂ) := by
  have h1 : (Finset.univ.filter fun v ↦ plaquetteParity hL v = 1) =
      Finset.univ.filter fun v ↦ ¬plaquetteParity hL v = 0 :=
    Finset.filter_congr fun v _ ↦ by
      rcases plaquetteParity_eq_zero_or_eq_one hL v with h | h <;> simp [h]
  rw [parityNumber, parityNumber, h1, Finset.sum_filter_add_sum_filter_not]
  have hv : ∀ v, (torusSystem c hL).matterEmb v (number ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        if (q.2 : ZMod L × ZMod L → Bool) v then 1 else 0 :=
    fun v ↦ GroupElement.matrixSystem_matterEmb_diagEnd _ _ v _
  rw [Finset.sum_congr rfl fun v _ ↦ hv v]
  ext q q'
  rw [Matrix.sum_apply]
  by_cases hq : q = q'
  · subst hq
    simp only [Matrix.diagonal_apply_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    cases (q.2 : ZMod L × ZMod L → Bool) v <;> simp
  · simp only [Matrix.diagonal_apply_ne _ hq, Finset.sum_const_zero]

/-- `N_e` and `N_o` commute. -/
theorem commute_parityNumber (p p' : ZMod 2) :
    Commute (parityNumber c hL p) (parityNumber c hL p') :=
  Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun v' _ ↦ by
    by_cases h : v = v'
    · subst h
      exact Commute.refl _
    · exact (torusSystem c hL).matter_commute h _ _

variable [LinearOrder (ZMod L × ZMod L)]

/-- **A hop shifts the numbers of fermions of a parity**: the hop from `x` to `y` shifts the
number of fermions at the vertices of parity `p` by `[x has parity p] - [y has parity p]`.
Source: arXiv:1607.08121, lines 1768–1797. -/
theorem isLadder_parityNumber_fermionHopping (p : ZMod 2) {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    IsLadder (parityNumber c hL p)
      ((if plaquetteParity hL x = p then 1 else 0) +
        (if plaquetteParity hL y = p then -1 else 0) : ℂ)
      ((torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) path) := by
  simpa [parityNumber] using
    (torusSystem c hL).isLadder_sum_matterEmb_fermionHopping (fun _ ↦ parity ℂ)
    (fun _ ↦ number ℂ) (fun _ ↦ commute_parity_number.symm)
    (fun _ _ ↦ isLadder_number_create) (fun _ _ ↦ isLadder_number_annihilate)
    (Finset.univ.filter fun v ↦ plaquetteParity hL v = p) path

/-- **The total number of fermions commutes with every hop.** Source: arXiv:1607.08121,
line 1803. -/
theorem commute_totalNumber_fermionHopping {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    Commute (parityNumber c hL 0 + parityNumber c hL 1)
      ((torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) path) := by
  refine IsLadder.commute (𝕜 := ℂ) ?_
  have h := (isLadder_parityNumber_fermionHopping c hL 0 path).add_left
    (isLadder_parityNumber_fermionHopping c hL 1 path)
  convert h using 1
  rcases plaquetteParity_eq_zero_or_eq_one hL x with hx | hx <;>
  rcases plaquetteParity_eq_zero_or_eq_one hL y with hy | hy <;>
  simp [hx, hy]

variable (lamGM : ℂ)

/-- **The hops forward of a link set**, `F_k = λ_GM Σ_e ψ†_x U_e ψ_y` over the links `e` of the
set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def forwardHop (k : DigitalPart) :
    Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
  ∑ e with linkPart hL e = k,
    lamGM • (torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) (.forward e (.nil _))

/-- **The hops back of a link set**, `B_k = λ̄_GM Σ_e ψ†_y U_e† ψ_x` over the links `e` of the
set `k` from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def backwardHop (k : DigitalPart) :
    Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
  ∑ e with linkPart hL e = k,
    star lamGM • (torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) (.backward e (.nil _))

variable (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB m : ℂ)

/-- **The gauge–matter part of a link set is the sum of its hops**: `H_k = F_k + B_k`. Source:
arXiv:1607.08121, lines 433–446 and 1764–1797. -/
theorem parts_eq_twist {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    parts c hL elec helec lamE lamB lamGM m k =
      twist (forwardHop c hL lamGM k) (backwardHop c hL lamGM k) 1 := by
  refine (partHamiltonian_torusPart_linkHopping hL _ _ _ _ _ _ _ _ _ _ hk).trans ?_
  rw [partLinks, Finset.sum_map_toList, twist, one_smul, inv_one, one_smul, forwardHop,
    backwardHop, ← Finset.sum_add_distrib]
  rfl

/-- The hops forward of a set of links starting at vertices of parity `p` raise the number of
fermions of parity `p` by one. -/
theorem isLadder_forwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, linkPart hL e = k → plaquetteParity hL e.1 = p) :
    IsLadder (parityNumber c hL p) (1 : ℂ) (forwardHop c hL lamGM k) :=
  IsLadder.sum _ fun e he ↦ by
    have hp := hk e (Finset.mem_filter.mp he).2
    have hd : plaquetteParity hL ((squareTorus L).dst e) ≠ p := by
      rw [← hp]
      exact plaquetteParity_dst_ne hL e
    have hs : plaquetteParity hL ((squareTorus L).src e) = p := hp
    simpa [hs, hd] using (isLadder_parityNumber_fermionHopping c hL p
      (.forward e (.nil ((squareTorus L).dst e)))).smul lamGM

/-- The hops back of a set of links starting at vertices of parity `p` lower the number of
fermions of parity `p` by one. -/
theorem isLadder_backwardHop {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, linkPart hL e = k → plaquetteParity hL e.1 = p) :
    IsLadder (parityNumber c hL p) (-1 : ℂ) (backwardHop c hL lamGM k) :=
  IsLadder.sum _ fun e he ↦ by
    have hp := hk e (Finset.mem_filter.mp he).2
    have hd : plaquetteParity hL ((squareTorus L).dst e) ≠ p := by
      rw [← hp]
      exact plaquetteParity_dst_ne hL e
    have hs : plaquetteParity hL ((squareTorus L).src e) = p := hp
    simpa [hs, hd] using (isLadder_parityNumber_fermionHopping c hL p
      (.backward e (.nil ((squareTorus L).src e)))).smul (star lamGM)

/-- **The charge relations of appendix B hold on the model**: with `N_e`, `N_o` the numbers of
fermions at the even and odd vertices, `N_e F_k = F_k (N_e + 1)` and `N_e B_k = B_k (N_e - 1)`
for the even link sets, the same with `N_o` for the odd ones, and `N_e`, `N_o` commute. Source:
arXiv:1607.08121, lines 1764–1797. -/
theorem isChargedHopping :
    IsChargedHopping (parityNumber c hL 0) (parityNumber c hL 1) (forwardHop c hL lamGM)
      (backwardHop c hL lamGM) where
  even_F _ hk := isLadder_forwardHop c hL lamGM fun _ ↦ plaquetteParity_eq_zero_of_linkPart hL hk
  even_B _ hk := isLadder_backwardHop c hL lamGM fun _ ↦ plaquetteParity_eq_zero_of_linkPart hL hk
  odd_F _ hk := isLadder_forwardHop c hL lamGM fun _ ↦ plaquetteParity_eq_one_of_linkPart hL hk
  odd_B _ hk := isLadder_backwardHop c hL lamGM fun _ ↦ plaquetteParity_eq_one_of_linkPart hL hk
  commute := commute_parityNumber c hL 0 1

/-- **The total number of fermions commutes with the hopping** of every link set. Source:
arXiv:1607.08121, line 1803. -/
theorem commute_totalNumber_hops (k : DigitalPart) :
    Commute (parityNumber c hL 0 + parityNumber c hL 1) (forwardHop c hL lamGM k) ∧
      Commute (parityNumber c hL 0 + parityNumber c hL 1) (backwardHop c hL lamGM k) :=
  ⟨Commute.sum_right _ _ _ fun _ _ ↦
      (commute_totalNumber_fermionHopping c hL _).smul_right _,
    Commute.sum_right _ _ _ fun _ _ ↦ (commute_totalNumber_fermionHopping c hL _).smul_right _⟩

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **The gauge transformation `V = Π_x u_x^{n_x}`** of the fermions, for nonzero numbers `u_x`:
it multiplies every configuration by the product of `u_x` over its occupied vertices
(`LGT.FiniteGroupFermion.coe_phaseGaugeUnit`). Source: arXiv:1607.08121, lines 1812–1819. -/
def phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ)ˣ where
  val := (torusSystem c hL).jwStringOn (fun v ↦ powNumber ℂ (u v)) Finset.univ
  inv := (torusSystem c hL).jwStringOn (fun v ↦ powNumber ℂ (u v)⁻¹) Finset.univ
  val_inv := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [powNumber_mul_powNumber, mul_inv_cancel₀ (hu _), powNumber_one, jwStringOn_one]
  inv_val := by
    rw [jwStringOn_mul_jwStringOn]
    simp only [powNumber_mul_powNumber, inv_mul_cancel₀ (hu _), powNumber_one, jwStringOn_one]

omit [LinearOrder (ZMod L × ZMod L)] in
/-- **`V = Π_x u_x^{n_x}` is diagonal**: it is the diagonal matrix of the products of `u_x`
over the occupied vertices `x` of a configuration. -/
theorem coe_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (phaseGaugeUnit c hL u hu : Matrix (TorusConfig L G (MatterConfig L))
        (TorusConfig L G (MatterConfig L)) ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then u v else 1 :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

omit [LinearOrder (ZMod L × ZMod L)] in
/-- `V⁻¹` is the diagonal matrix of the products of `u_x⁻¹` over the occupied vertices. -/
theorem coe_phaseGaugeUnit_inv (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) :
    (↑(phaseGaugeUnit c hL u hu)⁻¹ : Matrix (TorusConfig L G (MatterConfig L))
        (TorusConfig L G (MatterConfig L)) ℂ) =
      Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
        ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then (u v)⁻¹ else 1 :=
  GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _

/-- `V` multiplies the hop from `x` to `y` by `u_x / u_y`. -/
theorem isPhased_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0)
    {x y : ZMod L × ZMod L} (path : (squareTorus L).Path x y) :
    IsPhased (phaseGaugeUnit c hL u hu : Matrix (TorusConfig L G (MatterConfig L))
        (TorusConfig L G (MatterConfig L)) ℂ) (u x / u y)
      ((torusSystem c hL).fermionHopping (fun _ ↦ parity ℂ) path) := by
  rw [div_eq_mul_inv]
  exact (torusSystem c hL).isPhased_jwStringOn_fermionHopping _ _ u (fun v ↦ (u v)⁻¹)
    (fun _ ↦ commute_powNumber_parity _) (fun _ _ ↦ isPhased_powNumber_create _)
    (fun v _ ↦ isPhased_powNumber_annihilate (inv_mul_cancel₀ (hu v))) path

/-- **`V = Π_x u_x^{n_x}` removes the twists `ζ_k = u_x / u_y`**: if the twist of the set of
every link from `x` to `y` is `u_x / u_y`, then `V F_k V⁻¹ = ζ_k F_k` and
`V B_k V⁻¹ = ζ_k⁻¹ B_k`. Source: arXiv:1607.08121, lines 1812–1819. -/
theorem isPhaseGauge (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) {ζ : DigitalPart → ℂ}
    (he : ∀ e, ζ (linkPart hL e) = u e.1 / u ((squareTorus L).dst e)) :
    IsPhaseGauge (phaseGaugeUnit c hL u hu) (forwardHop c hL lamGM) (backwardHop c hL lamGM)
      ζ := fun k _ ↦ by
  refine ⟨IsPhased.sum _ fun e hek ↦ ?_, IsPhased.sum _ fun e hek ↦ ?_⟩
  · rw [← (Finset.mem_filter.mp hek).2, he]
    exact (isPhased_phaseGaugeUnit c hL u hu _).smul _
  · rw [← (Finset.mem_filter.mp hek).2, he, inv_div]
    exact (isPhased_phaseGaugeUnit c hL u hu _).smul _

/-- **The gauge transformation of the corrected twists**: when `ζ^L = ζ'^L = 1`,
`V = Π_x u_x^{n_x}` with `u = LGT.Digital.phaseGauge` removes the twists
`LGT.Digital.phaseFactor ζ ζ'` of appendix B. Source: arXiv:1607.08121, lines 1805–1819. -/
theorem isPhaseGauge_phaseGauge {ζ ζ' : ℂ} (hζ : ζ ≠ 0) (hζ' : ζ' ≠ 0) (h : ζ ^ L = 1)
    (h' : ζ' ^ L = 1) :
    IsPhaseGauge (phaseGaugeUnit c hL (phaseGauge hL ζ ζ') (phaseGauge_ne_zero hL hζ hζ'))
      (forwardHop c hL lamGM) (backwardHop c hL lamGM) (phaseFactor ζ ζ') :=
  isPhaseGauge c hL lamGM _ _ (phaseFactor_linkPart_eq_div hL hζ hζ' h h')

/-- The phased gauge–matter step of a link set, written with the part `H_k` of the model:
`W'_k = e^{w' N} e^{z H_k} e^{w N}`. Source: arXiv:1607.08121, lines 1381–1397. -/
theorem phasedStep_eq (N : Matrix (TorusConfig L G (MatterConfig L))
      (TorusConfig L G (MatterConfig L)) ℂ) (z w w' : ℂ) {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    phasedStep N (forwardHop c hL lamGM) (backwardHop c hL lamGM) z w w' k =
      exp (w' • N) * exp (z • parts c hL elec helec lamE lamB lamGM m k) * exp (w • N) := by
  rw [phasedStep, parts_eq_twist c hL lamGM elec helec lamE lamB m hk]

/-- The untwisted step of a link set is the step `W_k = e^{z H_k}` of the model. -/
theorem twistedStep_one_eq (z : ℂ) {k : DigitalPart}
    (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    twistedStep (forwardHop c hL lamGM) (backwardHop c hL lamGM) z (fun _ ↦ 1) k =
      exp (z • parts c hL elec helec lamE lamB lamGM m k) := by
  rw [twistedStep, parts_eq_twist c hL lamGM elec helec lamE lamB m hk]

/-- **Appendix B on the model**: when `e^{-wL} = e^{-w'L} = 1`, the four gauge–matter steps with
their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` with `W'_k = e^{w' N_k} e^{z H_k} e^{w N_k}`
(`N_k` the number of fermions at the vertices of the parity of `k`), act on every `Y` with
`(N_e + N_o) Y = N Y` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with `V = Π_x u_x^{n_x}`
the gauge transformation of `LGT.Digital.phaseGauge`. For `w = -iθ`, `w' = -iθ'` and `z = -iτ`
the phase is `e^{-i(2θ+2θ')N}` and the condition is `e^{iLθ} = e^{iLθ'} = 1`: the phases have no
physical effect. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mul_eq_conj (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1)
    {Y : Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ} {N : ℂ}
    (hY : (parityNumber c hL 0 + parityNumber c hL 1) * Y = N • Y) :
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
              (Complex.exp_ne_zero _)))⁻¹.val * Y) := by
  have h := phase_product_mul_eq_conj (isChargedHopping c hL lamGM)
    (fun k _ ↦ commute_totalNumber_hops c hL lamGM k) hY z w w' _
    (isPhaseGauge_phaseGauge c hL lamGM (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) hw hw')
  simpa only [phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w'
      (k := oddHorizontal) (by simp),
    phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w' (k := oddVertical) (by simp),
    phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w' (k := evenHorizontal) (by simp),
    phasedStep_eq c hL lamGM elec helec lamE lamB m _ z w w' (k := evenVertical) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := oddHorizontal) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := oddVertical) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := evenHorizontal) (by simp),
    twistedStep_one_eq c hL lamGM elec helec lamE lamB m z (k := evenVertical) (by simp)] using h

/-- **Appendix B on a state of `N` fermions**: when `e^{-wL} = e^{-w'L} = 1`, the four
gauge–matter steps with their phases act on every state `ψ` supported on the configurations
with `N` occupied vertices as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V` is the
diagonal matrix of `Π_x u_x^{n_x}`, the product of `u_x` over the occupied vertices, with
`u = LGT.Digital.phaseGauge (e^{-w}) (e^{-w'})`. "Within our Hilbert space (since the total
number of fermions is conserved)" the middle phase is global, and the twists are gauged away.
Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mulVec_eq (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1) {N : ℕ} {ψ : TorusConfig L G (MatterConfig L) → ℂ}
    (hψ : ∀ q : TorusConfig L G (MatterConfig L), ψ q ≠ 0 →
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
        ((Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
              ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then
                phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v else 1) *
          (exp (z • parts c hL elec helec lamE lamB lamGM m oddHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m oddVertical) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenHorizontal) *
            exp (z • parts c hL elec helec lamE lamB lamGM m evenVertical)) *
          Matrix.diagonal fun q : TorusConfig L G (MatterConfig L) ↦
            ∏ v, if (q.2 : ZMod L × ZMod L → Bool) v then
              (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')) v)⁻¹
              else 1) *ᵥ ψ := by
  set Y : Matrix (TorusConfig L G (MatterConfig L)) (TorusConfig L G (MatterConfig L)) ℂ :=
    Matrix.of fun i _ ↦ ψ i
  have hcol : ∀ (A : Matrix (TorusConfig L G (MatterConfig L))
      (TorusConfig L G (MatterConfig L)) ℂ) (q : TorusConfig L G (MatterConfig L)),
      (A * Y) q q = (A *ᵥ ψ) q := fun A q ↦ by
    simp [Y, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hY : (parityNumber c hL 0 + parityNumber c hL 1) * Y = (N : ℂ) • Y := by
    ext i j
    rw [parityNumber_add_parityNumber, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [Y, Matrix.of_apply]
    by_cases h : ψ i = 0
    · simp [h]
    · rw [hψ i h]
  have h := phased_gaugeMatter_mul_eq_conj c hL lamGM elec helec lamE lamB m z w w' hw hw' hY
  funext q
  have hq := congrFun (congrFun h q) q
  rw [Matrix.smul_apply, hcol, hcol, coe_phaseGaugeUnit, coe_phaseGaugeUnit_inv] at hq
  rw [hq, Pi.smul_apply]

end FiniteGroupFermion

end LGT
