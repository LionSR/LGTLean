/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StringEnergy
import LGTLean.Reduction.Digital.PhaseCancellation

/-!
# The unphysical phases of the gauge–matter steps for fermions on the torus

Appendix B of arXiv:1607.08121 for any gauge system on the `L × L` torus, `L` even, whose sites
carry a number operator `n_x`. `LGTLean.Reduction.Digital.PhaseCancellation` takes the ladder and
phase relations of the hops as hypotheses; here they are derived from the relations
`[n_x, ψ†] = ψ†`, `[n_x, ψ] = -ψ`, `u^{n_x} ψ† = u ψ† u^{n_x}`, `u^{n_x} ψ = u⁻¹ ψ u^{n_x}` of one
site (`LGT.Digital.IsNumberGrading`). The models with one fermionic mode at every vertex and with
`N` colours differ only in the proof of these relations.

* The hops `F_k = λ Σ_e ψ†_x U_e ψ_y`, `B_k = λ' Σ_e ψ†_y U_e† ψ_x` of the four link sets add up
  to the gauge–matter part `H_k`, and satisfy the charge relations of appendix B with the numbers
  `N_e`, `N_o` of fermions at the even and odd vertices
  (`LGT.Digital.IsNumberGrading.isChargedHopping`).
* `V = Π_x u_x^{n_x}` (`LGT.Digital.IsNumberGrading.phaseGaugeUnit`) removes the twists `u_x / u_y`
  (`LGT.Digital.IsNumberGrading.isPhaseGauge`).
* When `e^{iLθ} = e^{iLθ'} = 1` the four steps with their phases act on every state of `N`
  fermions as `e^{-i(2θ+2θ')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`
  (`LGT.Digital.IsNumberGrading.phased_gaugeMatter_mul_eq_conj`; on state vectors with
  `LGT.Digital.mulVec_eq_smul_mulVec_of_mul_eq`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`, appendix B
(lines 1758–1819).

**Local fix (twisted phases)** and **Scope restriction (torus):** as in
`LGTLean.Reduction.Digital.PhaseCancellation`: the twists are the corrected ones
(`LGT.Digital.phaseFactor`), and the potential is removed by `V` when its holonomies `e^{iLθ}`,
`e^{iLθ'}` are trivial. Documented in `docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.Digital.IsNumberGrading` — the relations of the number operators of the sites.
* `LGT.Digital.parityNumber` — the numbers `N_e`, `N_o` of fermions.
* `LGT.Digital.forwardHop`, `LGT.Digital.backwardHop` — `F_k`, `B_k`.
-/

open Matrix NormedSpace

noncomputable section

namespace LGT

namespace Digital

open GaugeSystem DigitalPart

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {L : ℕ} {AL : (ZMod L × ZMod L) × Bool → Type*} {AM : ZMod L × ZMod L → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]

section Algebra

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (S : GaugeSystem (squareTorus L) D AL AM 𝒜)

/-- **The sites carry number operators**: `ν v` is the number `n_v` of fermions at the vertex `v`
and `P v z` its power `z^{n_v}`. They commute with the string element `τ v`; `ψ†` raises `n_v` by
one and `ψ` lowers it, so that `z^{n_v}` multiplies `ψ†` by `z` and `ψ` by `z⁻¹`. -/
structure IsNumberGrading (τ ν : ∀ v, AM v) (P : ∀ v, ℂ → AM v) : Prop where
  commute_string : ∀ v, Commute (ν v) (τ v)
  isLadder_ψdag : ∀ v a, IsLadder (ν v) (1 : ℂ) ((S.matter v).ψdag a)
  isLadder_ψ : ∀ v a, IsLadder (ν v) (-1 : ℂ) ((S.matter v).ψ a)
  pow_mul_pow : ∀ v z z', P v z * P v z' = P v (z * z')
  pow_one : ∀ v, P v 1 = 1
  commute_pow_string : ∀ v z, Commute (P v z) (τ v)
  isPhased_ψdag : ∀ v z a, IsPhased (P v z) z ((S.matter v).ψdag a)
  isPhased_ψ : ∀ v {z z'}, z' * z = 1 → ∀ a, IsPhased (P v z) z' ((S.matter v).ψ a)

variable [NeZero L] (hL : 2 ∣ L)

/-- **The number of fermions at the vertices of a parity**: `N_e = Σ_{x even} n_x` for `p = 0` and
`N_o = Σ_{x odd} n_x` for `p = 1`. Source: arXiv:1607.08121, lines 1768–1797. -/
def parityNumber (ν : ∀ v, AM v) (p : ZMod 2) : 𝒜 :=
  ∑ v with plaquetteParity hL v = p, S.matterEmb v (ν v)

/-- `N_e + N_o` is the number of fermions at all vertices. -/
theorem parityNumber_zero_add_one (ν : ∀ v, AM v) :
    parityNumber S hL ν 0 + parityNumber S hL ν 1 = ∑ v, S.matterEmb v (ν v) := by
  have h : (Finset.univ.filter fun v ↦ plaquetteParity hL v = 1) =
      Finset.univ.filter fun v ↦ ¬plaquetteParity hL v = 0 :=
    Finset.filter_congr fun v _ ↦ by
      rcases plaquetteParity_eq_zero_or_eq_one hL v with h | h <;> simp [h]
  rw [parityNumber, parityNumber, h, Finset.sum_filter_add_sum_filter_not]

/-- `N_e` and `N_o` commute. -/
theorem commute_parityNumber (ν : ∀ v, AM v) (p p' : ZMod 2) :
    Commute (parityNumber S hL ν p) (parityNumber S hL ν p') :=
  Commute.sum_left _ _ _ fun v _ ↦ Commute.sum_right _ _ _ fun v' _ ↦ by
    by_cases h : v = v'
    · subst h
      exact Commute.refl _
    · exact S.matter_commute h _ _

section Hops

variable [LinearOrder (ZMod L × ZMod L)] (τ : ∀ v, AM v) (lam lam' : ℂ)

/-- **The hops forward of a link set**, `F_k = λ Σ_e ψ†_x U_e ψ_y` over the links `e` of the set `k`
from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def forwardHop (k : DigitalPart) : 𝒜 :=
  ∑ e with linkPart hL e = k, lam • S.fermionHopping τ (.forward e (.nil _))

/-- **The hops back of a link set**, `B_k = λ' Σ_e ψ†_y U_e† ψ_x` over the links `e` of the set `k`
from `x` to `y`. Source: arXiv:1607.08121, lines 410–418 and 1764–1797. -/
def backwardHop (k : DigitalPart) : 𝒜 :=
  ∑ e with linkPart hL e = k, lam' • S.fermionHopping τ (.backward e (.nil _))

end Hops

namespace IsNumberGrading

variable {S} {τ ν : ∀ v, AM v} {P : ∀ v, ℂ → AM v} (h : IsNumberGrading S τ ν P)
include h

/-- **The gauge transformation `V = Π_x u_x^{n_x}`** of the fermions, for nonzero numbers `u_x`.
Source: arXiv:1607.08121, lines 1812–1819. -/
def phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0) : 𝒜ˣ where
  val := S.jwStringOn (fun v ↦ P v (u v)) Finset.univ
  inv := S.jwStringOn (fun v ↦ P v (u v)⁻¹) Finset.univ
  val_inv := by
    simp only [jwStringOn_mul_jwStringOn, h.pow_mul_pow, mul_inv_cancel₀ (hu _), h.pow_one,
      jwStringOn_one]
  inv_val := by
    simp only [jwStringOn_mul_jwStringOn, h.pow_mul_pow, inv_mul_cancel₀ (hu _), h.pow_one,
      jwStringOn_one]

variable [LinearOrder (ZMod L × ZMod L)]

/-- **A hop shifts the numbers of fermions of a parity**: the hop from `x` to `y` shifts the number
of fermions at the vertices of parity `p` by `[x has parity p] - [y has parity p]`. Source:
arXiv:1607.08121, lines 1768–1797. -/
theorem isLadder_parityNumber_fermionHopping (p : ZMod 2) {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    IsLadder (parityNumber S hL ν p)
      ((if plaquetteParity hL x = p then 1 else 0) +
        (if plaquetteParity hL y = p then -1 else 0) : ℂ) (S.fermionHopping τ path) := by
  simpa [parityNumber] using S.isLadder_sum_matterEmb_fermionHopping τ ν h.commute_string
    h.isLadder_ψdag h.isLadder_ψ (Finset.univ.filter fun v ↦ plaquetteParity hL v = p) path

/-- **The total number of fermions commutes with every hop.** Source: arXiv:1607.08121,
line 1803. -/
theorem commute_totalNumber_fermionHopping {x y : ZMod L × ZMod L}
    (path : (squareTorus L).Path x y) :
    Commute (parityNumber S hL ν 0 + parityNumber S hL ν 1) (S.fermionHopping τ path) := by
  refine IsLadder.commute (𝕜 := ℂ) ?_
  convert (h.isLadder_parityNumber_fermionHopping hL 0 path).add_left
    (h.isLadder_parityNumber_fermionHopping hL 1 path) using 1
  rcases plaquetteParity_eq_zero_or_eq_one hL x with hx | hx <;>
  rcases plaquetteParity_eq_zero_or_eq_one hL y with hy | hy <;>
  simp [hx, hy]

/-- The hops of a set of links starting at vertices of parity `p` raise (forward) and lower (back)
the number of fermions of parity `p` by one. -/
theorem isLadder_hops (lam lam' : ℂ) {k : DigitalPart} {p : ZMod 2}
    (hk : ∀ e, linkPart hL e = k → plaquetteParity hL e.1 = p) :
    IsLadder (parityNumber S hL ν p) (1 : ℂ) (forwardHop S hL τ lam k) ∧
      IsLadder (parityNumber S hL ν p) (-1 : ℂ) (backwardHop S hL τ lam' k) := by
  have hp : ∀ e ∈ Finset.univ.filter (linkPart hL · = k),
      plaquetteParity hL ((squareTorus L).src e) = p ∧
        plaquetteParity hL ((squareTorus L).dst e) ≠ p := fun e he ↦ by
    obtain rfl := hk e (Finset.mem_filter.mp he).2
    exact ⟨rfl, plaquetteParity_dst_ne hL e⟩
  refine ⟨IsLadder.sum _ fun e he ↦ ?_, IsLadder.sum _ fun e he ↦ ?_⟩
  · simpa [hp e he] using (h.isLadder_parityNumber_fermionHopping hL p
      (.forward e (.nil ((squareTorus L).dst e)))).smul lam
  · simpa [hp e he] using (h.isLadder_parityNumber_fermionHopping hL p
      (.backward e (.nil ((squareTorus L).src e)))).smul lam'

/-- **The total number of fermions commutes with the hopping** of every link set. Source:
arXiv:1607.08121, line 1803. -/
theorem commute_totalNumber_hops (lam lam' : ℂ) (k : DigitalPart) :
    Commute (parityNumber S hL ν 0 + parityNumber S hL ν 1) (forwardHop S hL τ lam k) ∧
      Commute (parityNumber S hL ν 0 + parityNumber S hL ν 1) (backwardHop S hL τ lam' k) :=
  ⟨Commute.sum_right _ _ _ fun _ _ ↦ (h.commute_totalNumber_fermionHopping hL _).smul_right _,
    Commute.sum_right _ _ _ fun _ _ ↦ (h.commute_totalNumber_fermionHopping hL _).smul_right _⟩

/-- `V = Π_x u_x^{n_x}` multiplies the hop from `x` to `y` by `u_x / u_y`. -/
theorem isPhased_phaseGaugeUnit (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0)
    {x y : ZMod L × ZMod L} (path : (squareTorus L).Path x y) :
    IsPhased (h.phaseGaugeUnit u hu : 𝒜) (u x / u y) (S.fermionHopping τ path) := by
  rw [div_eq_mul_inv]
  exact S.isPhased_jwStringOn_fermionHopping _ _ u (fun v ↦ (u v)⁻¹)
    (fun _ ↦ h.commute_pow_string _ _) (fun _ ↦ h.isPhased_ψdag _ _)
    (fun v ↦ h.isPhased_ψ v (inv_mul_cancel₀ (hu v))) path

end IsNumberGrading

end Algebra

section Normed

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] {S : GaugeSystem (squareTorus L) D AL AM 𝒜}
  [NeZero L] (hL : 2 ∣ L) [LinearOrder (ZMod L × ZMod L)]

/-- **The gauge–matter part of a link set is the sum of its hops**: `H_k = F_k + B_k`. Source:
arXiv:1607.08121, lines 433–446 and 1764–1797. -/
theorem partHamiltonian_eq_twist (τ : ∀ v, AM v)
    {K : S.KogutSusskind ((ZMod L × ZMod L) × Bool) (((ZMod L × ZMod L) × Bool) × Bool)}
    {lam lam' : ℂ} (hK : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass
      K.mass_mem K.plaquette K.plaquetteCoupling (fun _ ↦ lam) (fun _ ↦ lam'))
    {k : DigitalPart} (hk : k ∈ [evenHorizontal, evenVertical, oddHorizontal, oddVertical]) :
    K.partHamiltonian τ (torusPart hL) k =
      twist (forwardHop S hL τ lam k) (backwardHop S hL τ lam' k) 1 := by
  rw [hK, partHamiltonian_torusPart_linkHopping hL _ _ _ _ _ _ _ _ _ _ hk, partLinks,
    Finset.sum_map_toList, twist, one_smul, inv_one, one_smul, forwardHop, backwardHop,
    ← Finset.sum_add_distrib]
  rfl

namespace IsNumberGrading

variable {τ ν : ∀ v, AM v} {P : ∀ v, ℂ → AM v} (h : IsNumberGrading S τ ν P)
include h

/-- **The charge relations of appendix B**: with `N_e`, `N_o` the numbers of fermions at the even
and odd vertices, `N_e F_k = F_k (N_e + 1)` and `N_e B_k = B_k (N_e - 1)` for the even link sets,
the same with `N_o` for the odd ones, and `N_e`, `N_o` commute. Source: arXiv:1607.08121,
lines 1764–1797. -/
theorem isChargedHopping (lam lam' : ℂ) :
    IsChargedHopping (parityNumber S hL ν 0) (parityNumber S hL ν 1) (forwardHop S hL τ lam)
      (backwardHop S hL τ lam') where
  even_F _ hk := (h.isLadder_hops hL lam lam' fun _ ↦ plaquetteParity_eq_zero_of_linkPart hL hk).1
  even_B _ hk := (h.isLadder_hops hL lam lam' fun _ ↦ plaquetteParity_eq_zero_of_linkPart hL hk).2
  odd_F _ hk := (h.isLadder_hops hL lam lam' fun _ ↦ plaquetteParity_eq_one_of_linkPart hL hk).1
  odd_B _ hk := (h.isLadder_hops hL lam lam' fun _ ↦ plaquetteParity_eq_one_of_linkPart hL hk).2
  commute := commute_parityNumber S hL ν 0 1

/-- **`V = Π_x u_x^{n_x}` removes the twists `ζ_k = u_x / u_y`**: if the twist of the set of every
link from `x` to `y` is `u_x / u_y`, then `V F_k V⁻¹ = ζ_k F_k` and `V B_k V⁻¹ = ζ_k⁻¹ B_k`. Source:
arXiv:1607.08121, lines 1812–1819. -/
theorem isPhaseGauge (lam lam' : ℂ) (u : ZMod L × ZMod L → ℂ) (hu : ∀ x, u x ≠ 0)
    {ζ : DigitalPart → ℂ} (he : ∀ e, ζ (linkPart hL e) = u e.1 / u ((squareTorus L).dst e)) :
    IsPhaseGauge (h.phaseGaugeUnit u hu) (forwardHop S hL τ lam) (backwardHop S hL τ lam') ζ :=
  fun k _ ↦ by
  refine ⟨IsPhased.sum _ fun e hek ↦ ?_, IsPhased.sum _ fun e hek ↦ ?_⟩ <;>
    rw [← (Finset.mem_filter.mp hek).2, he]
  · exact (h.isPhased_phaseGaugeUnit u hu _).smul _
  · rw [inv_div]
    exact (h.isPhased_phaseGaugeUnit u hu _).smul _

variable [CompleteSpace 𝒜]
  {K : S.KogutSusskind ((ZMod L × ZMod L) × Bool) (((ZMod L × ZMod L) × Bool) × Bool)}
  {lam lam' : ℂ} (hK : K = KogutSusskind.linkHopping S K.electric K.electric_mem K.mass
    K.mass_mem K.plaquette K.plaquetteCoupling (fun _ ↦ lam) (fun _ ↦ lam'))
include hK

/-- **Appendix B on the torus**: when `e^{-wL} = e^{-w'L} = 1`, the four gauge–matter steps with
their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}` with `W'_k = e^{w' N_k} e^{z H_k} e^{w N_k}`
(`N_k` the number of fermions at the vertices of the parity of `k`), act on every `Y` with
`(N_e + N_o) Y = N Y` as `e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, with `V = Π_x u_x^{n_x}`
the gauge transformation of `LGT.Digital.phaseGauge`. For `w = -iθ`, `w' = -iθ'` and `z = -iτ`
the phase is `e^{-i(2θ+2θ')N}` and the condition is `e^{iLθ} = e^{iLθ'} = 1`: the phases have no
physical effect. Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mul_eq_conj (z w w' : ℂ) (hw : Complex.exp (-w) ^ L = 1)
    (hw' : Complex.exp (-w') ^ L = 1) {Y : 𝒜} {N : ℂ}
    (hY : (parityNumber S hL ν 0 + parityNumber S hL ν 1) * Y = N • Y) :
    exp (w' • parityNumber S hL ν 1) *
          exp (z • K.partHamiltonian τ (torusPart hL) oddHorizontal) *
          exp (w • parityNumber S hL ν 1) *
        (exp (w' • parityNumber S hL ν 1) *
          exp (z • K.partHamiltonian τ (torusPart hL) oddVertical) *
          exp (w • parityNumber S hL ν 1)) *
        (exp (w' • parityNumber S hL ν 0) *
          exp (z • K.partHamiltonian τ (torusPart hL) evenHorizontal) *
          exp (w • parityNumber S hL ν 0)) *
        (exp (w' • parityNumber S hL ν 0) *
          exp (z • K.partHamiltonian τ (torusPart hL) evenVertical) *
          exp (w • parityNumber S hL ν 0)) * Y =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((h.phaseGaugeUnit (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))).val *
          (exp (z • K.partHamiltonian τ (torusPart hL) oddHorizontal) *
            exp (z • K.partHamiltonian τ (torusPart hL) oddVertical) *
            exp (z • K.partHamiltonian τ (torusPart hL) evenHorizontal) *
            exp (z • K.partHamiltonian τ (torusPart hL) evenVertical)) *
          (h.phaseGaugeUnit (phaseGauge hL (Complex.exp (-w)) (Complex.exp (-w')))
            (phaseGauge_ne_zero hL (Complex.exp_ne_zero _)
              (Complex.exp_ne_zero _)))⁻¹.val * Y) := by
  have hc := phase_product_mul_eq_conj (h.isChargedHopping hL lam lam')
    (fun k _ ↦ h.commute_totalNumber_hops hL lam lam' k) hY z w w' _
    (h.isPhaseGauge hL lam lam' _ (phaseGauge_ne_zero hL (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _)) (phaseFactor_linkPart_eq_div hL (Complex.exp_ne_zero _)
      (Complex.exp_ne_zero _) hw hw'))
  simpa only [phasedStep, twistedStep, ← partHamiltonian_eq_twist hL τ hK
    (show oddHorizontal ∈ _ by simp), ← partHamiltonian_eq_twist hL τ hK
    (show oddVertical ∈ _ by simp), ← partHamiltonian_eq_twist hL τ hK
    (show evenHorizontal ∈ _ by simp), ← partHamiltonian_eq_twist hL τ hK
    (show evenVertical ∈ _ by simp)] using hc

end IsNumberGrading

end Normed

/-! ### States -/

/-- An identity `A Y = a B Y` for the matrices `Y` with `N Y = b Y` holds for the vectors `ψ` with
`N ψ = b ψ`: take for `Y` the matrix whose columns are `ψ`. -/
theorem mulVec_eq_smul_mulVec_of_mul_eq {m : Type*} [Fintype m] {A B N : Matrix m m ℂ} {a b : ℂ}
    (h : ∀ Y : Matrix m m ℂ, N * Y = b • Y → A * Y = a • (B * Y)) {ψ : m → ℂ}
    (hψ : N *ᵥ ψ = b • ψ) : A *ᵥ ψ = a • B *ᵥ ψ := by
  cases isEmpty_or_nonempty m
  · exact Subsingleton.elim _ _
  refine replicateCol_injective (ι := m) ?_
  simpa only [replicateCol_mulVec, replicateCol_smul] using
    h (replicateCol m ψ) (by rw [← replicateCol_mulVec, hψ, replicateCol_smul])

end Digital

end LGT
