/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.CompactGroupFermion.Hypercubic
import LGTLean.Reduction.CompactGroupRotation

/-!
# One transformation after every step for a compact group on the hypercubic torus

The bound of `LGTLean.Reduction.CompactGroupRotation` on `(ℤ/L)^d`, `L ≥ 2`, for the Hamiltonian of
`LGTLean.Models.CompactGroupFermion.Hypercubic`: the balls of radius `R₀ - 1` have at most
`(2 R₀ - 1)^d` vertices, so the unitary after every step is
`R = Π_v (P_v + e^{-2πi a_v / M} (1 - P_v))` with `M = 2^{(2 R₀ - 1)^d}`. Neither `M` nor the length
of the step depends on `L`.

Source: arXiv:2006.16248 (`main-arxiv.tex`), lines 722–852, for the scheme with the group `U(1)`.
The statement is not in the source.

## Main results

* `LGT.GaugeSystem.IsUnitaryFermionSystem.exists_rotation_protection_hypercubic`.
-/

open Finset MeasureTheory NormedSpace
open scoped NNReal

noncomputable section

namespace LGT

namespace GaugeSystem

open ManyBody ManyBody.Potential PeriodicAverage FiniteGroupFermion

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {L d : ℕ} [NeZero L]
  [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)] {D : G →* Matrix n n ℂ}
  {AL : (Fin d → ZMod L) × Fin d → Type*} {AM : (Fin d → ZMod L) → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {𝒜 : Type*}
  [CStarAlgebra 𝒜] {S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜} {τ : ∀ v, AM v}
  (hS : S.IsUnitaryFermionSystem τ) {elec : ∀ e, AL e}
  {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {t : (Fin d → ZMod L) × Fin d → ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] (hc : S.IsContinuousAction)
  [ContinuousMul G] [ν.IsMulLeftInvariant]

/-- The Kogut–Susskind structure on the hypercubic torus. -/
local notation "𝕂(" lamB ")" =>
  KogutSusskind.linkHopping S elec helec mass hmass hypercubicOrientedPlaquette
    (hypercubicCoupling lamB) t fun e ↦ star (t e)

/-- **One unitary after every step protects the gauge invariance of a compact group, abelian or not,
on the hypercubic torus, for an exponentially long time.** For every `R₀ ≥ 1` there are integers
`1 ≤ a_v ≤ 2^{(2 R₀ - 1)^d - 1}` such that, with `M = 2^{(2 R₀ - 1)^d}` and
`R = Π_v e^{-(2πi / M) a_v (1 - P_v)}`, for `ln 2 / 2 ≤ κ' < κ₀` and steps `x` with
`κ' (R₀ + 1) λ₁ / ln 2 ≤ 2 π / (M x)`, the circuit `𝒞 = R e^{-ix(H₀ + Σ_j W_j)}` satisfies
`‖𝒞^{-k} P_v 𝒞^k - P_v‖ ≤ 2 ((M x λ₁ / 2 π) e^{κ₀ - κ'} + 10 k x J(κ₀) e^{-κ' (R₀ + 1)})`
at every vertex and for every number `k` of steps. The constants do not depend on `L`. -/
theorem IsUnitaryFermionSystem.exists_rotation_protection_hypercubic
    (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
    (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v)))
    {J : Type*} [Fintype J] {T : J → Finset (Fin d → ZMod L)} {W : J → 𝒜}
    (hW : ∀ j, IsSelfAdjoint (W j)) {b r : ℕ} {ε μ t₀ δ : ℝ≥0} (lamB : ℂ)
    (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
    (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε) (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ)
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ) (hτm : ∀ v, Commute (τ v) (mass v))
    (hWT : ∀ j, W j ∈ (hS.net ν hc).region (T j))
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ a : (Fin d → ZMod L) → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ 2 ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' x : ℝ}, 0 < x → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r
          (Fintype.card n) ε μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' ≤
          2 * Real.pi / ((2 ^ (2 * R - 1) ^ d : ℕ) * x) →
        ∀ (v : Fin d → ZMod L) (k : ℕ),
        letI 𝒞 := chargeUnitary (fun v ↦ 1 - S.haarGaussProjector ν v) a (2 ^ (2 * R - 1) ^ d)
          univ * exp ((-x) • (Complex.I • ((𝕂(lamB)).fermionicHamiltonian τ + ∑ j, W j)))
        ‖star (𝒞 ^ k) * S.haarGaussProjector ν v * 𝒞 ^ k - S.haarGaussProjector ν v‖ ≤
          2 * (energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
              ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' / (2 * Real.pi / ((2 ^ (2 * R - 1) ^ d : ℕ) * x)) *
                Real.exp (κ₀ - κ') +
            10 * (k * x) * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
              ‖lamB‖₊ t₀ δ κ₀ * Real.exp (-(κ' * (R + 1)))) :=
  hS.exists_rotation_protection ν hc hel hma (isOrientationReversal_hypercubic S lamB) hW
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hτm hWT (hypercubicNeighbours L d)
    (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2)
    (fun q ↦ isConnectedIn_hypercubicPlaquette q.1 q.2.val.1 q.2.val.2) hΓT hR
    (fun x ↦ (card_graphBall_hypercubicNeighbours_le x (R - 1)).trans
      (Nat.pow_le_pow_left (by lia) d))

end GaugeSystem

end LGT
