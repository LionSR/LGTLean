/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.GaussProtectionHypercubic
import LGTLean.Reduction.CompactGroupProtection

/-!
# The protection of the Gauss law of a compact group on the hypercubic torus

The bounds of `LGTLean.Reduction.CompactGroupProtection` on `(ℤ/L)^d`, `L ≥ 2`, for the
Hamiltonian
```
H₀ = Σ_e h_e + Σ_v m_v + Σ_□ (λ_B Tr U_□ + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)
```
of a compact gauge group, abelian or not, with truncated links and a representation of dimension
`d_U`. A vertex is the end of `2 d` links and lies on `4 d (d - 1)` oriented plaquettes of at most
four vertices, so that the strength at a vertex is
```
J(κ) = 2 d e^{2 κ} (ε + 2 t d_U) + e^κ μ + 4 d (d - 1) e^{4 κ} |λ_B| d_U + b e^{r κ} δ,
```
for every `L` and every truncation of the links. The electric energy enters through its norm `ε` on
one link.

Source: arXiv:2007.00668, lines 148–280, for commuting generators, with a numerical example in
one dimension.

## Main results

* `LGT.GaugeSystem.isOrientationReversal_hypercubic` — the plaquettes in both orientations, for any
  gauge system.
* `LGT.GaugeSystem.IsUnitaryFermionSystem.penalty_hypercubic`.
* `LGT.GaugeSystem.IsUnitaryFermionSystem.exists_isEffectiveHamiltonian_penalty_hypercubic`.
* `LGT.GaugeSystem.IsUnitaryFermionSystem.exists_linear_protection_hypercubic`.
-/

open Finset MeasureTheory
open scoped NNReal

noncomputable section

namespace LGT

namespace GaugeSystem

open ManyBody ManyBody.Potential PeriodicAverage FiniteGroupFermion

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {L d : ℕ} [NeZero L]
  [LinearOrder (Fin d → ZMod L)] {D : G →* Matrix n n ℂ} {AL : (Fin d → ZMod L) × Fin d → Type*}
  {AM : (Fin d → ZMod L) → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra ℂ (AM v)]

omit [NeZero L] in
/-- **The two orientations of the plaquettes of the hypercubic torus are listed together**, for any
gauge system. -/
theorem isOrientationReversal_hypercubic {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    (S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜) (lamB : ℂ) :
    S.IsOrientationReversal hypercubicOrientedPlaquette (hypercubicCoupling lamB)
      hypercubicPlaquetteSwap where
  involutive := involutive_hypercubicPlaquetteSwap
  coupling := hypercubicCoupling_swap lamB
  vertices q := vertices_hypercubicPlaquette_swap q.1 q.2.val.1 q.2.val.2
  wilsonLoop q := by
    have hrev : ∀ {x x' y y' : Fin d → ZMod L} (hx : x = x') (hy : y = y')
        (p : (hypercubicTorus L d).Path x y),
        S.wilsonLine (p.cast hx hy).reverse = S.wilsonLine p.reverse := by
      rintro x _ y _ rfl rfl p
      rfl
    rw [GaugeSystem.wilsonLoop, GaugeSystem.wilsonLoop]
    congr 1
    change S.wilsonLine (hypercubicPlaquette q.1 q.2.val.2 q.2.val.1) =
      S.wilsonLine (hypercubicPlaquette q.1 q.2.val.1 q.2.val.2).reverse
    simp only [hypercubicPlaquette, wilsonLine_reverse_forward, wilsonLine_reverse_backward, hrev,
      wilsonLine_forward, wilsonLine_backward, wilsonLine_cast, wilsonLine_nil,
      Lattice.Path.reverse_nil, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]

namespace IsUnitaryFermionSystem

variable {𝒜 : Type*} [CStarAlgebra 𝒜] {S : GaugeSystem (hypercubicTorus L d) D AL AM 𝒜}
  {τ : ∀ v, AM v} (hS : S.IsUnitaryFermionSystem τ) {elec : ∀ e, AL e}
  {helec : ∀ e, elec e ∈ (S.link e).invariants} {mass : ∀ v, AM v}
  {hmass : ∀ v, mass v ∈ (S.matter v).invariants} {t : (Fin d → ZMod L) × Fin d → ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] (hc : S.IsContinuousAction)
  [ContinuousMul G] [ν.IsMulLeftInvariant]
  (hel : ∀ e, IsSelfAdjoint (S.linkEmb e (elec e)))
  (hma : ∀ v, IsSelfAdjoint (S.matterEmb v (mass v)))
  {J : Type*} [Fintype J] {T : J → Finset (Fin d → ZMod L)} {W : J → 𝒜}
  (hW : ∀ j, IsSelfAdjoint (W j)) {b r : ℕ} {ε μ t₀ δ : ℝ≥0} (lamB : ℂ)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e, ‖S.linkEmb e (elec e)‖ ≤ ε)
  (hμ : ∀ v, ‖S.matterEmb v (mass v)‖ ≤ μ) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)

/-- The Kogut–Susskind structure on the hypercubic torus. -/
local notation "𝕂" =>
  KogutSusskind.linkHopping S elec helec mass hmass hypercubicOrientedPlaquette
    (hypercubicCoupling lamB) t fun e ↦ star (t e)

include hS hc hel hma hW hb hr hε hμ ht hδ

/-- **The penalty `λ Σ_v (1 - P_v)` of a compact gauge group on the hypercubic torus**: the number
`N` of violated Gauss laws satisfies `‖τ_x(N) - N‖ ≤ 2 L^d J(0) / λ` for all times under
`λ N + H₀ + Σ_j W_j`, with
`J(0) = 2 d (ε + 2 t d_U) + μ + 4 d (d - 1) |λ_B| d_U + b δ`. -/
theorem penalty_hypercubic (hT : ∀ j, (T j).Nonempty) {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    ‖flow (lam • ∑ v, (1 - S.haarGaussProjector ν v) + ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) x
        (∑ v, (1 - S.haarGaussProjector ν v)) - ∑ v, (1 - S.haarGaussProjector ν v)‖ ≤
      (L : ℝ) ^ d * (2 * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
        ‖lamB‖₊ t₀ δ 0 / lam) := by
  have h1 := hS.penalty ν hc (helec := helec) (hmass := hmass) hel hma
    (isOrientationReversal_hypercubic S lamB) hW
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hT hl x
  have h2 : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  rwa [h2] at h1

variable (hτm : ∀ v, Commute (τ v) (mass v)) (hWT : ∀ j, W j ∈ (hS.net ν hc).region (T j))
include hτm hWT

/-- **The effective Hamiltonian of the penalty of a compact gauge group on the hypercubic torus**:
for `m ≥ 1` and `λ ≥ m λ₁`, `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`, with a unitary `Y`,
`Y (λ N + H₀ + Σ_j W_j) Y* = λ N + D̂ + V̂`. No constant depends on `L`. -/
theorem exists_isEffectiveHamiltonian_penalty_hypercubic (hT : ∀ j, (T j).Nonempty)
    {κ₀ κ' lam : ℝ} {m : ℕ} (hl : 0 < lam) (hκ' : 0 ≤ κ') (hκ : κ' < κ₀) (hm : 0 < m)
    (hlam : m * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
      ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' ≤ lam) :
    ∃ Y D' V' K₂, IsSecondOrderEffectiveHamiltonian (hS.net ν hc)
      (∑ v, (1 - S.haarGaussProjector ν v))
      (Sum.elim (𝕂).vertexSupport T) (Sum.elim ((𝕂).fermionicTerm τ) W) lam κ₀ κ'
      (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ ‖lamB‖₊ t₀ δ κ₀) m
      Y D' V' K₂ :=
  hS.exists_isEffectiveHamiltonian_penalty ν hc hel hma (isOrientationReversal_hypercubic S lamB)
    hW (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hτm hWT hT hl hκ' hκ hm hlam

/-- **The linear protection of a compact gauge group, abelian or not, on the hypercubic torus**:
for every `R ≥ 1` there are integers `1 ≤ c_v ≤ 2^{(2 R - 1)^d - 1}` such that, for
`ln 2 / 2 ≤ κ' < κ₀` and `λ ≥ κ' (R + 1) λ₁ / ln 2`, under `λ Σ_v c_v (1 - P_v) + H₀ + Σ_j W_j`
`‖τ_x(P_v) - P_v‖ ≤ 2 ((λ₁ / λ) e^{κ₀ - κ'} + 10 |x| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. The constants do not depend on `L`. -/
theorem exists_linear_protection_hypercubic [Fact (1 < L)]
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ a : (Fin d → ZMod L) → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ 2 ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r
          (Fintype.card n) ε μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : Fin d → ZMod L) (x : ℝ),
        ‖flow (lam • ∑ u, (a u : ℝ) • (1 - S.haarGaussProjector ν u) +
            ((𝕂).fermionicHamiltonian τ + ∑ j, W j)) x (S.haarGaussProjector ν v) -
            S.haarGaussProjector ν v‖ ≤
          2 * (energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
              ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r (Fintype.card n) ε μ
              ‖lamB‖₊ t₀ δ κ₀ * Real.exp (-(κ' * (R + 1)))) :=
  hS.exists_linear_protection ν hc hel hma (isOrientationReversal_hypercubic S lamB) hW
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hτm hWT (hypercubicNeighbours L d)
    (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2)
    (fun q ↦ isConnectedIn_hypercubicPlaquette q.1 q.2.val.1 q.2.val.2) hΓT hR
    (fun x ↦ (card_graphBall_hypercubicNeighbours_le x (R - 1)).trans
      (Nat.pow_le_pow_left (by lia) d))

end IsUnitaryFermionSystem

end GaugeSystem

end LGT
