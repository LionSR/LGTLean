/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FermionElimination.HypercubicOrder
import LGTLean.Reduction.FermionElimination.Z2Gauss

/-!
# Elimination of fermionic matter: the Hamiltonian in any dimension

The transformed Kogut–Susskind Hamiltonian of Zohar and Cirac on the hypercubic torus `(ℤ_L)^d`,
`L ≥ 2`, for every `d`, in particular on the cubic lattice, for every gauge system, with the
order of the links of `LGT.FermionElimination.hypercubicOrder` (outgoing links in the order of
the directions, then incoming links). On the vacuum of the modes of type II,

* the electric and mass terms are unchanged;
* the plaquette term is multiplied by `ξ_p = P_a P_b ∏_M P`, with coefficient `1`, in every plane
  and for both orientations;
* the hopping along a link `e` becomes `-i t_e ξ_e η†_x U_e η_y` and against it
  `i t'_e ξ_e η†_y U_e† η_x`.

The sign factors are products of at most `3d - 2` and `4(d - 1)` operators `P` near the link and
the plaquette (`LGT.FermionElimination.length_hypercubicXi`,
`LGT.FermionElimination.length_hypercubicPlaquetteXi`): the transformed Hamiltonian contains no
fermions and is local in every dimension.

For a gauge group without an element represented by `-1`, such as `SU(3)`, the source adds a qubit
on every link (Section 4). The transformed Hamiltonian of the enlarged system is given in the same
form, with `P = X`, and the dual Gauss law `Z_a Z_b Z_c Z_d Ψ = Ψ` becomes
`Y_a Y_b Z_c Z_d (∏_M X) Ψ̃ = -Ψ̃` in every plane.

Source: Zohar and Cirac, arXiv:1805.05347, lines 275–302 (`H̃_M`, `H̃_E`, `H̃_hor`, `H̃_vert`,
`HBtr`), lines 364–411 (`Hhorvert2`, `Gauss3`), for the square lattice, and line 457: "it can be
generalized in a straightforward manner to other dimensions (including, in particular, `1+1` and
`3+1`, or any other dimension)". The source gives no formula for `d ≠ 2`.

## Main results

* `LGT.GaugeSystem.globalConj_fermionicHamiltonian_hypercubic` — the transformed Hamiltonian.
* `LGT.GaugeSystem.z2Extension_globalConj_fermionicHamiltonian_hypercubic` — the same with the
  auxiliary `ℤ₂` gauge field, for every gauge group.
* `LGT.GaugeSystem.z2Extension_gauss3_hypercubic_iff` — the transformed dual Gauss law.
-/

open Matrix
open scoped TensorProduct

noncomputable section

namespace LGT

namespace GaugeSystem

open FermionElimination Z2Extension

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {L d : ℕ} [NeZero L] [Fact (1 < L)] {AL : (Fin d → ZMod L) × Fin d → Type*}
  {AM : (Fin d → ZMod L) → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
  (GS : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜)

section Hamiltonian

variable {GS} {P : Type*} (K : GS.KogutSusskind P
    (((Fin d → ZMod L) × Fin d) ⊕ ((Fin d → ZMod L) × Fin d)))
  {x : P → Fin d → ZMod L} {μ ν : P → Fin d}

/-- **A Kogut–Susskind Hamiltonian on the hypercubic torus**: the closed paths of the magnetic
term are the plaquettes at `x p` in the directions `μ p ≠ ν p`, and the hopping terms run along
and against every link. Source: arXiv:1805.05347, `HB` (line 107) and `Hhorvert`, for `d = 2`. -/
structure KogutSusskind.IsHypercubic (x : P → Fin d → ZMod L) (μ ν : P → Fin d) : Prop where
  ne : ∀ p, μ p ≠ ν p
  plaquette : ∀ p, K.plaquette p = ⟨x p, hypercubicPlaquette (x p) (μ p) (ν p)⟩
  forward : ∀ e, K.hop (.inl e) = ⟨e.1, e.1 + Pi.single e.2 1,
    .forward (Λ := hypercubicTorus L d) e (.nil _)⟩
  backward : ∀ e, K.hop (.inr e) = ⟨e.1 + Pi.single e.2 1, e.1,
    .backward (Λ := hypercubicTorus L d) e (.nil _)⟩

variable {K} (hK : K.IsHypercubic x μ ν) [LinearOrder (Fin d → ZMod L)] [Fintype P]

include hK

/-- **The transformed Hamiltonian on the hypercubic torus, in every dimension.** For a gauge
system with Jordan–Wigner string elements `τ_v`, an element `z` with `z² = 1` and `D(z) = -1`,
and the vacuum projection `Ω` of the modes of type II, `𝒰 H 𝒰† Ω = H̃ Ω`: the electric and mass
terms are unchanged, the plaquette term is multiplied by `ξ_p` and the hopping terms are replaced
by those of the hard-core bosons `η = c ψ`, multiplied by `∓ i ξ_e`. Source: arXiv:1805.05347,
lines 275–302, for `d = 2`, and line 457. -/
theorem globalConj_fermionicHamiltonian_hypercubic (τ : ∀ v, AM v) (z : G)
    (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) (hz : z * z = 1) (hD : D z = -1)
    (hmass : ∀ v, Commute (τ v) (K.mass v)) :
    letI S := GS.eliminationSetup τ z (hypercubicOrder L d) (fun v ↦ (hJW v).mul_self) hz
    S.globalConj (physEmb 𝒜 _ _ (K.fermionicHamiltonian τ)) * S.vacuum =
      (∑ e, physEmb 𝒜 _ _ (GS.linkEmb e (K.electric e)) +
        (∑ v, physEmb 𝒜 _ _ (GS.matterEmb v (K.mass v)) +
          (∑ p, K.plaquetteCoupling p •
              (((hypercubicPlaquetteXi (x p) (min (μ p) (ν p)) (max (μ p) (ν p))).map S.P).prod *
                physEmb 𝒜 _ _ (GS.wilsonLoop (hypercubicPlaquette (x p) (μ p) (ν p)))) +
            (∑ e, (K.hopCoupling (.inl e) * -Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  GS.etaHopping τ (.forward (Λ := hypercubicTorus L d) e (.nil _))) +
              ∑ e, (K.hopCoupling (.inr e) * Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  GS.etaHopping τ (.backward (Λ := hypercubicTorus L d) e (.nil _))))))) *
        S.vacuum := by
  rw [GS.globalConj_fermionicHamiltonian τ z hD hJW K hmass (Setup.ffDag_mul_vacuum _),
    Fintype.sum_sum_type]
  refine congrArg (· * _) (congrArg _ (congrArg _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_))))
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hK.plaquette p, hypercubicOrder_pathCoeff_plaquette _ (hK.ne p),
      Setup.pathXi_hypercubicPlaquette _ _ (hK.ne p), mul_one]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hK.forward e, LinkOrder.pathCoeff_forward, Setup.pathXi_forward, hypercubicOrder_xiLinks]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hK.backward e, LinkOrder.pathCoeff_backward, Setup.pathXi_backward,
      hypercubicOrder_xiLinks]

/-- **The transformed Hamiltonian with the auxiliary `ℤ₂` gauge field on the hypercubic torus**,
for every gauge group and every representation, in particular for `SU(3)` on the cubic lattice:
as `LGT.GaugeSystem.globalConj_fermionicHamiltonian_hypercubic`, with `P_ℓ = X_ℓ` and every
Wilson loop and hopping term multiplied by the operators `Z` of the links of its path. Source:
arXiv:1805.05347, lines 364–408, for `d = 2`, and line 457. -/
theorem z2Extension_globalConj_fermionicHamiltonian_hypercubic {τ : ∀ v, AM v}
    (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q] [Algebra ℂ Q]
    (q : (Fin d → ZMod L) × Fin d → Qubit →ₐ[ℂ] Q)
    (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))
    (hmass : ∀ v, Commute (τ v) (K.mass v)) :
    letI S := GS.z2EliminationSetup hJW q hq (hypercubicOrder L d)
    S.globalConj (physEmb (𝒜 ⊗[ℂ] Q) _ _
        ((K.z2Extension hJW q hq hmass).fermionicHamiltonian τ)) * S.vacuum =
      (∑ e, auxLift 𝒜 Q _ _ (physEmb 𝒜 _ _ (GS.linkEmb e (K.electric e))) +
        (∑ v, auxLift 𝒜 Q _ _ (physEmb 𝒜 _ _ (GS.matterEmb v (K.mass v))) +
          (∑ p, K.plaquetteCoupling p •
              (((hypercubicPlaquetteXi (x p) (min (μ p) (ν p)) (max (μ p) (ν p))).map S.P).prod *
                (auxLift 𝒜 Q _ _ (physEmb 𝒜 _ _
                    (GS.wilsonLoop (hypercubicPlaquette (x p) (μ p) (ν p)))) *
                  physEmb (𝒜 ⊗[ℂ] Q) _ _
                    (1 ⊗ₜ zString q (hypercubicPlaquette (x p) (μ p) (ν p))))) +
            (∑ e, (K.hopCoupling (.inl e) * -Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  (auxLift 𝒜 Q _ _
                      (GS.etaHopping τ (.forward (Λ := hypercubicTorus L d) e (.nil _))) *
                    physEmb (𝒜 ⊗[ℂ] Q) _ _ (1 ⊗ₜ q e pauliZ))) +
              ∑ e, (K.hopCoupling (.inr e) * Complex.I) •
                (((hypercubicXi e).map S.P).prod *
                  (auxLift 𝒜 Q _ _
                      (GS.etaHopping τ (.backward (Λ := hypercubicTorus L d) e (.nil _))) *
                    physEmb (𝒜 ⊗[ℂ] Q) _ _ (1 ⊗ₜ q e pauliZ))))))) *
        S.vacuum := by
  rw [GS.z2Extension_globalConj_fermionicHamiltonian hJW q hq (hypercubicOrder L d) K hmass,
    Fintype.sum_sum_type]
  refine congrArg (· * _) (congrArg _ (congrArg _ (congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_))))
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hK.plaquette p, hypercubicOrder_pathCoeff_plaquette _ (hK.ne p),
      Setup.pathXi_hypercubicPlaquette _ _ (hK.ne p), mul_one]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hK.forward e, LinkOrder.pathCoeff_forward, Setup.pathXi_forward, hypercubicOrder_xiLinks,
      zString_forward, zString_nil, mul_one]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [hK.backward e, LinkOrder.pathCoeff_backward, Setup.pathXi_backward,
      hypercubicOrder_xiLinks, zString_backward, zString_nil, mul_one]

end Hamiltonian

/-- **The transformed dual Gauss law in every plane of the hypercubic torus**: for the plaquette
at `x` in the directions `μ < ν`, with links `a = (x, μ)`, `b = (x + μ̂, ν)`, `c = (x + ν̂, μ)`,
`d = (x, ν)`, and `Ψ` in the vacuum of the modes of type II, `Z_a Z_b Z_c Z_d Ψ = Ψ` holds if and
only if `Y_a Y_b Z_c Z_d (∏_M X) Ψ̃ = -Ψ̃` for `Ψ̃ = 𝒰 Ψ`, with `M` the links of
`LGT.FermionElimination.hypercubicPlaquetteM`; for `d = 2` these are `e`, `f`. Source:
arXiv:1805.05347, `Gauss3` (lines 399–403) and lines 407–411, for `d = 2`, and line 457. -/
theorem z2Extension_gauss3_hypercubic_iff {τ : ∀ v, AM v}
    (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q] [Algebra ℂ Q]
    (q : (Fin d → ZMod L) × Fin d → Qubit →ₐ[ℂ] Q)
    (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b)) (x : Fin d → ZMod L)
    {μ ν : Fin d} (h : μ < ν)
    {Ψ : AuxAlgebra (𝒜 ⊗[ℂ] Q) (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)}
    (hΨ : ∀ ℓ, (GS.z2EliminationSetup hJW q hq (hypercubicOrder L d)).ffDag ℓ * Ψ = Ψ) :
    physEmb (𝒜 ⊗[ℂ] Q) (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
        (1 ⊗ₜ (q (x, μ) pauliY * q (x + Pi.single μ 1, ν) pauliY *
        q (x + Pi.single ν 1, μ) pauliZ * q (x, ν) pauliZ *
        ((hypercubicPlaquetteM x μ ν).map fun e ↦ q e pauliX).prod)) *
        (↑(GS.z2EliminationSetup hJW q hq (hypercubicOrder L d)).globalUnit * Ψ) =
        -(↑(GS.z2EliminationSetup hJW q hq (hypercubicOrder L d)).globalUnit * Ψ) ↔
      physEmb (𝒜 ⊗[ℂ] Q) (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
        (1 ⊗ₜ zString q (hypercubicPlaquette x μ ν)) * Ψ = Ψ := by
  obtain ⟨hab, ha, hb, hc, hd⟩ := hypercubicPlaquetteM_notMem x h
  have hz : zString q (hypercubicPlaquette x μ ν) = q (x, μ) pauliZ *
      (q (x + Pi.single μ 1, ν) pauliZ * (q (x + Pi.single ν 1, μ) pauliZ * q (x, ν) pauliZ)) := by
    rw [zString_eq_list_prod, linkList_hypercubicPlaquette]
    simp
  set S := GS.z2EliminationSetup hJW q hq (hypercubicOrder L d)
  have hξ : S.pathXi (hypercubicPlaquette x μ ν) = S.P (x, μ) * S.P (x + Pi.single μ 1, ν) *
      ((hypercubicPlaquetteM x μ ν).map S.P).prod := by
    rw [Setup.pathXi_hypercubicPlaquette _ x h.ne, min_eq_left h.le, max_eq_right h.le,
      hypercubicPlaquetteXi]
    simp only [List.map_cons, List.prod_cons, mul_assoc]
  rw [← GS.z2Extension_gauss3_transformed_iff hJW q hq _ _ hΨ,
    smul_pathXi_mul_zString _ q hq (GS.z2EliminationSetup_P hJW q hq _) hab ha hb hc hd _
      (hypercubicOrder_pathCoeff_plaquette x h.ne) hξ hz, neg_eq_iff_eq_neg]

end GaugeSystem

end LGT

end
