/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.Colour
import LGTLean.Reduction.Digital.PhaseCancellationFermions

/-!
# The unphysical phases of the gauge–matter steps on the models

Appendix B of arXiv:1607.08121 shows that the phases `V_{W'}(θ) = e^{-iθ N_k}` that the
implementation adds to the gauge–matter steps have no physical effect. In
`LGTLean.Reduction.Digital.PhaseCancellationFermions` this is proved for fermions on a lattice
with a number operator at every site (`LGT.Digital.FermionNumber`). Here it is applied to
the two models of a finite group with staggered fermions: one mode at every vertex
(`LGT.FiniteGroupFermion.model`), and `N` colours in a representation `D : G →* Matrix n n ℂ` of
any dimension (`LGT.FiniteGroupFermion.Colour.model`).

* **The site.** On the two-state site the number is `n = ψ†ψ` and `u^n` multiplies the occupied
  state by `u` (`LGT.HardCoreBoson.powNumber`); on the Fock space of the colours the number is
  `|s| = Σ_m ψ†_m ψ_m` in the occupation basis (`LGT.FermionFock.powNumber`).
* **The configurations.** The total number `N_e + N_o` is the diagonal matrix of the number of
  occupied vertices or colours, and `V = Π_x u_x^{N_x}` that of `Π_x u_x^{n_x}`, respectively
  `Π_x u_x^{|s_x|}`.
* **Appendix B.** When the numbers `u_x` remove the twists of the links, the four gauge–matter steps
  with their phases, `W'_{oh} W'_{ov} W'_{eh} W'_{ev}`, act on every state of `N` fermions as
  `e^{-i(2θ+2θ')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`. On the open lattice of the source such
  numbers exist for all angles (`LGT.Digital.isPhasePotential_rectangle`), on the `L × L` torus when
  `e^{iLθ} = e^{iLθ'} = 1` (`LGT.Digital.isPhasePotential_torus`).

Source: Zohar, Farace, Reznik and Cirac, arXiv:1607.08121, `DigSimLong_Final.tex`: the phases
`V_{W'}(θ)` (lines 1290–1353), the steps `W'_k` of the complete sequence (lines 1379–1451), and
appendix B, `App:B` (lines 1758–1819).

**Local fix (twisted phases):** as in `LGTLean.Reduction.Digital.PhaseCancellation`, the twists
are the corrected ones (`LGT.Digital.phaseFactor`). **Scope restriction (finite groups):**
the models are those of `LGTLean.Models.FiniteGroupFermion.Digital`, with one fermionic mode at
every vertex, and `LGTLean.Models.FiniteGroupFermion.Colour`. Both are documented in
`docs/paper-gaps/zfrc16_stator_plaquette.tex`.

## Main definitions

* `LGT.FiniteGroupFermion.fermionNumber`, `LGT.FiniteGroupFermion.Colour.fermionNumber` — the
  numbers of fermions of the vertices.

## Main results

* `LGT.FiniteGroupFermion.phased_gaugeMatter_mulVec_eq`,
  `LGT.FiniteGroupFermion.Colour.phased_gaugeMatter_mulVec_eq` — **appendix B on the models**.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace FiniteGroupFermion

open GaugeSystem Digital

/-! ### One mode at every vertex -/

section OneMode

open AbelianFlux HardCoreBoson

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] (c : G →* ℂˣ) {V E P : Type*}
  [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E} (Γ : LinkSplitting Λ)

/-- The configurations of the matter of the lattice. -/
local notation "ℳ" => MatterConfig V

/-- **The number of fermions of a vertex** of the model, `n = ψ†ψ`, and its powers `u^n`. Source:
arXiv:1607.08121, lines 1764–1819. -/
def fermionNumber : FermionNumber (latticeSystem c Λ Γ.parity) (fun _ ↦ parity ℂ) where
  num _ := number ℂ
  pow _ := powNumber ℂ
  commute_num _ := commute_parity_number.symm
  isLadder_ψdag _ _ := isLadder_number_create
  isLadder_ψ _ _ := isLadder_number_annihilate
  pow_mul_pow _ := powNumber_mul_powNumber
  pow_one _ := powNumber_one
  commute_pow _ := commute_powNumber_parity
  isPhased_ψdag _ u _ := isPhased_powNumber_create u
  isPhased_ψ _ _ _ hu := isPhased_powNumber_annihilate (inv_mul_cancel₀ hu)

/-- **The total number of fermions is diagonal**: it is the diagonal matrix of the number of
occupied vertices of a configuration. Source: arXiv:1607.08121, lines 1799–1803. -/
theorem sum_matterEmb_number :
    ∑ v, (latticeSystem c Λ Γ.parity).matterEmb v ((fermionNumber c Γ).num v) =
      Matrix.diagonal fun q : SystemConfig E G (ℳ) ↦
        ((∑ v, ((q.2 : V → Bool) v).toNat : ℕ) : ℂ) := by
  have hv : ∀ v, (latticeSystem c Λ Γ.parity).matterEmb v ((fermionNumber c Γ).num v) =
      Matrix.diagonal fun q : SystemConfig E G (ℳ) ↦
        if (q.2 : V → Bool) v then 1 else 0 :=
    fun v ↦ GroupElement.matrixSystem_matterEmb_diagEnd _ _ v _
  rw [Finset.sum_congr rfl fun v _ ↦ hv v, ← diagonal_finsetSum]
  congr 1
  funext q
  simp only [Nat.cast_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by
    cases (q.2 : V → Bool) v <;> simp

variable [LinearOrder V] [Fintype P] (Ω : EvenOddSplitting P) (plaq : P → Σ x : V, Λ.Path x x)
  (lamGM : ℂ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink (charRep c)).invariants) (lamE lamB m : ℂ)

/-- **Appendix B on a state of `N` fermions**, on every lattice: when the numbers `u_x` remove the
twists of the links, the four gauge–matter steps with their phases act on every state `ψ`
supported on the configurations with `N` occupied vertices as
`e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V` is the diagonal matrix of
`Π_x u_x^{n_x}`, the product of `u_x` over the occupied vertices. "Within our Hilbert space (since
the total number of fermions is conserved)" the middle phase is global, and the twists are gauged
away. On the open lattice such numbers exist for all phases
(`LGT.Digital.isPhasePotential_rectangle`), on the torus when `e^{-wL} = e^{-w'L} = 1`
(`LGT.Digital.isPhasePotential_torus`).
Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mulVec_eq (z w w' : ℂ) {u : V → ℂ}
    (hu : Γ.IsPhasePotential (Complex.exp (-w)) (Complex.exp (-w')) u) {N : ℕ}
    {ψ : SystemConfig E G (ℳ) → ℂ}
    (hψ : ∀ q : SystemConfig E G (ℳ), ψ q ≠ 0 →
      ∑ v, ((q.2 : V → Bool) v).toNat = N) :
    phasedGaugeMatterProduct (parts c Γ Ω plaq elec helec lamE lamB lamGM m)
          ((fermionNumber c Γ).parityNumber Γ 0) ((fermionNumber c Γ).parityNumber Γ 1)
          z w w' *ᵥ ψ =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((Matrix.diagonal fun q : SystemConfig E G (ℳ) ↦
              ∏ v, if (q.2 : V → Bool) v then u v else 1) *
          gaugeMatterProduct (parts c Γ Ω plaq elec helec lamE lamB lamGM m) z *
          Matrix.diagonal fun q : SystemConfig E G (ℳ) ↦
            ∏ v, if (q.2 : V → Bool) v then (u v)⁻¹ else 1) *ᵥ ψ :=
  (fermionNumber c Γ).phasedGaugeMatterProduct_mulVec_eq _ _ _ _ _ _ _ _ _
    (sum_matterEmb_number c Γ)
    (W := fun u q ↦ ∏ v, if (q.2 : V → Bool) v then u v else 1)
    (fun _ ↦ GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _) z w w' hu hψ

end OneMode

/-! ### `N` colours at every vertex -/

namespace Colour

open FermionFock

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [LinearOrder n] (D : G →* Matrix n n ℂ) {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} (Γ : LinkSplitting Λ)

/-- **The number of fermions of a vertex**, the number `|s| = Σ_m ψ†_m ψ_m` of occupied colours,
and its powers `u^{|s|}`. Source: arXiv:1607.08121, lines 1764–1819. -/
def fermionNumber : FermionNumber (spinorSystem D Γ) (fun _ ↦ parityOp n) where
  num _ := numberOp n
  pow _ := powNumber n
  commute_num _ := commute_number_parity
  isLadder_ψdag v := isLadder_number_ψdag D (staggeredChar D Γ.parity v)
  isLadder_ψ v := isLadder_number_ψ D (staggeredChar D Γ.parity v)
  pow_mul_pow _ := powNumber_mul_powNumber
  pow_one _ := powNumber_one
  commute_pow _ := commute_powNumber_parity
  isPhased_ψdag v := isPhased_powNumber_ψdag D (staggeredChar D Γ.parity v)
  isPhased_ψ v _ a hu := isPhased_powNumber_ψ D (staggeredChar D Γ.parity v) (inv_mul_cancel₀ hu) a

/-- **The total number of fermions is diagonal**: it is the diagonal matrix of the total number
of occupied colours of a configuration. Source: arXiv:1607.08121, lines 1799–1803. -/
theorem sum_matterEmb_number :
    ∑ v, (spinorSystem D Γ).matterEmb v ((fermionNumber D Γ).num v) =
      Matrix.diagonal fun q : SystemConfig E G (MatterConfig V n) ↦
        ((∑ v, ((q.2 : V → Finset n) v).card : ℕ) : ℂ) := by
  have hv : ∀ v, (spinorSystem D Γ).matterEmb v ((fermionNumber D Γ).num v) =
      Matrix.diagonal fun q : SystemConfig E G (MatterConfig V n) ↦
        (((q.2 : V → Finset n) v).card : ℂ) :=
    fun v ↦ GroupElement.matrixSystem_matterEmb_diagEnd _ _ v _
  rw [Finset.sum_congr rfl fun v _ ↦ hv v, ← diagonal_finsetSum]
  congr 1
  funext q
  push_cast
  rfl

variable [LinearOrder V] [Fintype P] (Ω : EvenOddSplitting P) (plaq : P → Σ x : V, Λ.Path x x)
  (lamGM : ℂ) (elec : Module.End ℂ (G →₀ ℂ))
  (helec : elec ∈ (GroupElement.gaugeLink D).invariants) (lamE lamB m : ℂ)

/-- **Appendix B on a state of `N` fermions**, on every lattice: when the numbers `u_x` remove the
twists of the links, the four gauge–matter steps with their phases act on every state `ψ`
supported on the configurations with `N` occupied colours in all as
`e^{(2w+2w')N} V W_{oh} W_{ov} W_{eh} W_{ev} V⁻¹`, where `V` is the diagonal matrix of
`Π_x u_x^{|s_x|}`. "Within our Hilbert space (since the total number of fermions is conserved)" the
middle phase is global, and the twists are gauged away.
Source: arXiv:1607.08121, lines 1758–1819. -/
theorem phased_gaugeMatter_mulVec_eq (z w w' : ℂ) {u : V → ℂ}
    (hu : Γ.IsPhasePotential (Complex.exp (-w)) (Complex.exp (-w')) u) {N : ℕ}
    {ψ : SystemConfig E G (MatterConfig V n) → ℂ}
    (hψ : ∀ q : SystemConfig E G (MatterConfig V n), ψ q ≠ 0 →
      ∑ v, ((q.2 : V → Finset n) v).card = N) :
    phasedGaugeMatterProduct (parts D Γ Ω plaq elec helec lamE lamB lamGM m)
          ((fermionNumber D Γ).parityNumber Γ 0) ((fermionNumber D Γ).parityNumber Γ 1)
          z w w' *ᵥ ψ =
      Complex.exp ((2 * w + 2 * w') * N) •
        ((Matrix.diagonal fun q : SystemConfig E G (MatterConfig V n) ↦
              ∏ v, u v ^ ((q.2 : V → Finset n) v).card) *
          gaugeMatterProduct (parts D Γ Ω plaq elec helec lamE lamB lamGM m) z *
          Matrix.diagonal fun q : SystemConfig E G (MatterConfig V n) ↦
            ∏ v, (u v)⁻¹ ^ ((q.2 : V → Finset n) v).card) *ᵥ ψ :=
  (fermionNumber D Γ).phasedGaugeMatterProduct_mulVec_eq _ _ _ _ _ _ _ _ _
    (sum_matterEmb_number D Γ)
    (W := fun u q ↦ ∏ v, u v ^ ((q.2 : V → Finset n) v).card)
    (fun _ ↦ GroupElement.matrixSystem_jwStringOn_diagEnd _ _ _ _) z w w' hu hψ

end Colour

end FiniteGroupFermion

end LGT
