/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.FiniteGroupFermion.GaussProtectionHypercubic
import LGTLean.Models.TruncatedU1.GaussProtection

/-!
# The protection of the Gauss law of a truncated `U(1)` theory on the hypercubic torus

The bounds of `LGTLean.Models.TruncatedU1.GaussProtection` on `(ℤ/L)^d`, `L ≥ 2`. A vertex is the
end of `2 d` links and lies on `4 d (d - 1)` oriented plaquettes of at most four vertices, and the
balls of radius `R - 1` of the graph of `LGT.hypercubicNeighbours` have at most `(2 R - 1)^d`
vertices. For links with fluxes bounded by `f`,
```
J(κ) = 2 d e^{2 κ} (ε + 2 t) + e^κ μ + 4 d (d - 1) e^{4 κ} |λ_B| + b e^{r κ} δ
```
and the coefficients of the linear protection are integers between `1` and
`(4 d f + 2)^{(2 R - 1)^d - 1}`. No constant depends on `L`. For the Kogut–Susskind Hamiltonian
truncated to the fluxes `-f, …, f` the electric term is `(e² / 2) E²`, so that `ε = e² f² / 2`
(`exists_linear_protection_truncated`).

Scope: as in `LGTLean.Models.TruncatedU1.GaussProtection`, the flux takes finitely many values.

Source: arXiv:2007.00668, lines 60–254, in one dimension; the Hamiltonian is that of
arXiv:1409.3085v2, lines 343–390 and 569–573.

## Main results

* `LGT.TruncatedU1.isOrientationReversal_hypercubic`.
* `LGT.TruncatedU1.penalty_hypercubic`, `LGT.TruncatedU1.exists_linear_protection_hypercubic`.
* `LGT.TruncatedU1.exists_linear_protection_truncated`.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace TruncatedU1

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem HardCoreBoson FiniteGroupFermion

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {G : Type*} [Group G] {c : G →* ℂˣ} {L d : ℕ} [NeZero L] [Fact (1 < L)]
  [LinearOrder (Fin d → ZMod L)] {X : (Fin d → ZMod L) × Fin d → Type*} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] {F : ∀ e, FluxLink ℂ (X e)} {s : (Fin d → ZMod L) → ℤ}

omit [Fact (1 < L)] in
variable (c F s) in
/-- The two orientations of the plaquettes of the hypercubic torus are listed together. -/
theorem isOrientationReversal_hypercubic (lamB : ℂ) :
    IsOrientationReversal c (hypercubicTorus L d) F s hypercubicOrientedPlaquette
      (hypercubicCoupling lamB) hypercubicPlaquetteSwap where
  involutive := involutive_hypercubicPlaquetteSwap
  coupling := hypercubicCoupling_swap lamB
  vertices q := vertices_hypercubicPlaquette_swap q.1 q.2.val.1 q.2.val.2
  wilsonLoop q := by
    have hrev : ∀ {x x' y y' : Fin d → ZMod L} (hx : x = x') (hy : y = y')
        (p : (hypercubicTorus L d).Path x y),
        (system c (hypercubicTorus L d) F s).wilsonLine (p.cast hx hy).reverse =
          (system c (hypercubicTorus L d) F s).wilsonLine p.reverse := by
      rintro x _ y _ rfl rfl p
      rfl
    rw [GaugeSystem.wilsonLoop, GaugeSystem.wilsonLoop]
    congr 1
    change (system c (hypercubicTorus L d) F s).wilsonLine
        (hypercubicPlaquette q.1 q.2.val.2 q.2.val.1) =
      (system c (hypercubicTorus L d) F s).wilsonLine
        (hypercubicPlaquette q.1 q.2.val.1 q.2.val.2).reverse
    simp only [hypercubicPlaquette, wilsonLine_reverse_forward, wilsonLine_reverse_backward, hrev,
      wilsonLine_forward, wilsonLine_backward, wilsonLine_cast, wilsonLine_nil,
      Lattice.Path.reverse_nil, Matrix.mul_assoc, Matrix.mul_one, Matrix.one_mul]

section General

variable {J : Type*} [Fintype J] {T : J → Finset (Fin d → ZMod L)} {b r : ℕ}
  {h : ∀ e, X e → ℝ} {m : (Fin d → ZMod L) → ℝ} {t : (Fin d → ZMod L) × Fin d → ℂ}
  (hF : ∀ e, (F e).IsContractive)
  {W : J → Matrix ((∀ e, X e) × ((Fin d → ZMod L) → Bool)) ((∀ e, X e) ×
    ((Fin d → ZMod L) → Bool)) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {ε μ t₀ δ : ℝ≥0} (lamB : ℂ)
  (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hε : ∀ e x, |h e x| ≤ ε)
  (hμ : ∀ v, |m v| ≤ μ) (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)

variable (c F s h m t) in
/-- **The Hamiltonian of the truncated theory on the hypercubic torus.** -/
def hypercubicModel : (system c (hypercubicTorus L d) F s).KogutSusskind
    (HypercubicPlaquetteIndex L d) (((Fin d → ZMod L) × Fin d) × Bool) :=
  model c (hypercubicTorus L d) F s h m hypercubicOrientedPlaquette (hypercubicCoupling lamB) t

include hF hW hb hr hε hμ ht hδ

omit [Fact (1 < L)] in
/-- **The penalty `λ Σ_v Q_v²` on the hypercubic torus**:
`‖τ_x(Σ_v Q_v²) - Σ_v Q_v²‖ ≤ 2 L^d J(0) / λ` for all times under
`λ Σ_v Q_v² + H₀ + Σ_j W_j`, with `J(0) = 2 d (ε + 2 t) + μ + 4 d (d - 1) |λ_B| + b δ`. -/
theorem penalty_hypercubic (hT : ∀ j, (T j).Nonempty) {lam : ℝ} (hl : 0 < lam) (x : ℝ) :
    ‖flow (lam • ∑ v, gaussOp c (hypercubicTorus L d) F s v *
            gaussOp c (hypercubicTorus L d) F s v +
          ((hypercubicModel c F s h m t lamB).fermionicHamiltonian (fun _ ↦ parity ℂ) +
            ∑ j, W j)) x
        (∑ v, gaussOp c (hypercubicTorus L d) F s v * gaussOp c (hypercubicTorus L d) F s v) -
        ∑ v, gaussOp c (hypercubicTorus L d) F s v * gaussOp c (hypercubicTorus L d) F s v‖ ≤
      (L : ℝ) ^ d * (2 * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1 ε μ ‖lamB‖₊ t₀ δ 0 /
        lam) := by
  have h1 := penalty (isOrientationReversal_hypercubic c F s lamB) hF hW
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hT hl x
  have h2 : (Fintype.card (Fin d → ZMod L) : ℝ) = (L : ℝ) ^ d := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast
    rfl
  rwa [h2] at h1

/-- **The linear protection of a truncated `U(1)` theory on the hypercubic torus**: if the fluxes
are bounded by `f`, for every `R ≥ 1` there are integers
`1 ≤ c_v ≤ (4 d f + 2)^{(2 R - 1)^d - 1}` such that, for `ln 2 / 2 ≤ κ' < κ₀` and
`λ ≥ κ' (R + 1) λ₁ / ln 2`, under `λ Σ_v c_v Q_v + H₀ + Σ_j W_j`
`‖τ_x(Q_v) - Q_v‖ ≤ 2 ‖Q_v‖ ((λ₁ / λ) e^{κ₀ - κ'} + 10 |x| J(κ₀) e^{-κ' (R + 1)})`
at every vertex and for all times. The constants do not depend on `L`. -/
theorem exists_linear_protection_hypercubic {f : ℕ} (hf : ∀ e x, |(F e).flux x| ≤ f)
    (hWT : ∀ j, W j ∈ (net c (hypercubicTorus L d) F s).region (T j))
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ a : (Fin d → ZMod L) → ℤ,
      (∀ v, 1 ≤ a v ∧ a v ≤ (4 * d * f + 2) ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r
          1 ε μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : Fin d → ZMod L) (x : ℝ),
        ‖flow (lam • ∑ u, (a u : ℝ) • gaussOp c (hypercubicTorus L d) F s u +
            ((hypercubicModel c F s h m t lamB).fermionicHamiltonian (fun _ ↦ parity ℂ) +
              ∑ j, W j)) x
            (gaussOp c (hypercubicTorus L d) F s v) - gaussOp c (hypercubicTorus L d) F s v‖ ≤
          2 * ‖gaussOp c (hypercubicTorus L d) F s v‖ *
            (energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1 ε μ ‖lamB‖₊ t₀ δ κ₀)
              κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1 ε μ ‖lamB‖₊ t₀ δ κ₀ *
              Real.exp (-(κ' * (R + 1)))) := by
  have h1 := exists_linear_protection (isOrientationReversal_hypercubic c F s lamB) hF hW
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2)
    hb hr hε hμ (norm_hypercubicCoupling lamB) ht hδ hypercubic_src_ne_dst hf hWT
    (hypercubicNeighbours L d) (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2)
    (fun q ↦ isConnectedIn_hypercubicPlaquette q.1 q.2.val.1 q.2.val.2) hΓT hR
    (N := (2 * R - 1) ^ d) (fun x ↦ (card_graphBall_hypercubicNeighbours_le x (R - 1)).trans
      (Nat.pow_le_pow_left (by lia) d))
  have h2 : (2 * (2 * d : ℕ) * f + 2 : ℤ) = 4 * d * f + 2 := by
    push_cast
    ring
  rwa [h2] at h1

end General

/-! ### The Kogut–Susskind Hamiltonian of `U(1)` with a cutoff of the flux -/

/-- **The linear protection of the Kogut–Susskind Hamiltonian of `U(1)`, truncated to the fluxes
`-f, …, f`, on the hypercubic torus.** The Hamiltonian is
`H₀ = (e²/2) Σ_e E_e² + Σ_v m_v n_v + Σ_□ (λ_B U_□ + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`, with
`|m_v| ≤ μ` and `|t_e| ≤ t`, any static background charges `s_v`, and `Σ_j W_j` a self-adjoint
perturbation of terms of norm at most `δ`, supported on connected sets of at most `r` vertices, at
most `b` of them at a vertex. For every `R ≥ 1` there are integers
`1 ≤ c_v ≤ (4 d f + 2)^{(2 R - 1)^d - 1}` such that, for `ln 2 / 2 ≤ κ' < κ₀` and
`λ ≥ κ' (R + 1) λ₁ / ln 2`, under `λ Σ_v c_v Q_v + H₀ + Σ_j W_j`, at every vertex and for all times,
`‖τ_x(Q_v) - Q_v‖ ≤`
`2 (2 d f + |s_v| + 1) ((λ₁ / λ) e^{κ₀ - κ'} + 10 |x| J(κ₀) e^{-κ' (R + 1)})`, where
`J(κ) = 2 d e^{2 κ} (e² f² / 2 + 2 t) + e^κ μ + 4 d (d - 1) e^{4 κ} |λ_B| + b e^{r κ} δ` and
`λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')`. -/
theorem exists_linear_protection_truncated (f : ℕ) (s : (Fin d → ZMod L) → ℤ) {J : Type*}
    [Fintype J] {T : J → Finset (Fin d → ZMod L)} {b r : ℕ} {m : (Fin d → ZMod L) → ℝ}
    {t : (Fin d → ZMod L) × Fin d → ℂ}
    {W : J → Matrix (((Fin d → ZMod L) × Fin d → Icc (-f : ℤ) f) × ((Fin d → ZMod L) → Bool))
      (((Fin d → ZMod L) × Fin d → Icc (-f : ℤ) f) × ((Fin d → ZMod L) → Bool)) ℂ}
    (hW : ∀ j, IsSelfAdjoint (W j)) {e₀ μ t₀ δ : ℝ≥0} (lamB : ℂ)
    (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r) (hμ : ∀ v, |m v| ≤ μ)
    (ht : ∀ e, ‖t e‖ ≤ t₀) (hδ : ∀ j, ‖W j‖ ≤ δ)
    (hWT : ∀ j, W j ∈ (net Circle.toUnits (hypercubicTorus L d)
      (fun _ ↦ FluxLink.truncated f) s).region (T j))
    (hΓT : ∀ j, IsConnectedIn (hypercubicNeighbours L d) (T j)) {R : ℕ} (hR : 1 ≤ R) :
    ∃ a : (Fin d → ZMod L) → ℤ,
      (∀ v, 1 ≤ a v ∧ a v ≤ (4 * d * f + 2) ^ ((2 * R - 1) ^ d - 1)) ∧
      ∀ {κ₀ κ' lam : ℝ}, 0 < lam → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r
          1 (e₀ ^ 2 / 2 * f ^ 2 : ℝ≥0) μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' ≤ lam →
        ∀ (v : Fin d → ZMod L) (x : ℝ),
        ‖flow (lam • ∑ u, (a u : ℝ) • gaussOp Circle.toUnits (hypercubicTorus L d)
              (fun _ ↦ FluxLink.truncated f) s u +
            ((hypercubicModel Circle.toUnits (fun _ ↦ FluxLink.truncated f) s
              (fun _ l ↦ (e₀ : ℝ) ^ 2 / 2 * (l.val : ℝ) ^ 2) m t lamB).fermionicHamiltonian
                (fun _ ↦ parity ℂ) + ∑ j, W j)) x
            (gaussOp Circle.toUnits (hypercubicTorus L d) (fun _ ↦ FluxLink.truncated f) s v) -
            gaussOp Circle.toUnits (hypercubicTorus L d) (fun _ ↦ FluxLink.truncated f) s v‖ ≤
          2 * (2 * d * f + |(s v : ℝ)| + 1) *
            (energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1
              (e₀ ^ 2 / 2 * f ^ 2 : ℝ≥0) μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' / lam * Real.exp (κ₀ - κ') +
            10 * |x| * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1
              (e₀ ^ 2 / 2 * f ^ 2 : ℝ≥0) μ ‖lamB‖₊ t₀ δ κ₀ * Real.exp (-(κ' * (R + 1)))) := by
  obtain ⟨a, ha, h1⟩ := exists_linear_protection_hypercubic (c := Circle.toUnits)
    (F := fun _ ↦ FluxLink.truncated f) (s := s)
    (h := fun _ l ↦ (e₀ : ℝ) ^ 2 / 2 * (l.val : ℝ) ^ 2) (ε := e₀ ^ 2 / 2 * f ^ 2)
    (fun _ ↦ FluxLink.isContractive_truncated f) hW lamB hb hr (fun _ l ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
      push_cast
      have h2 : |(l.val : ℝ)| ≤ f := by exact_mod_cast FluxLink.abs_flux_truncated_le f l
      gcongr) hμ ht hδ (fun _ ↦ FluxLink.abs_flux_truncated_le f) hWT hΓT hR
  refine ⟨a, ha, fun {κ₀ κ' lam} hl hκ' hκ hlam v x ↦ (h1 hl hκ' hκ hlam v x).trans ?_⟩
  have h2 := norm_gaussOp_le Circle.toUnits (hypercubicTorus L d) (fun _ ↦ FluxLink.truncated f) s
    hypercubic_src_ne_dst (fun _ ↦ FluxLink.abs_flux_truncated_le f)
    (card_filter_mem_linkEnds_hypercubic v)
  push_cast at h2
  have hJ := couplingStrength_nonneg (2 * d) (4 * (d * d - d)) 4 b r 1 (e₀ ^ 2 / 2 * f ^ 2) μ
    ‖lamB‖₊ t₀ δ κ₀
  have hE : 0 ≤ energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1
      (e₀ ^ 2 / 2 * f ^ 2 : ℝ≥0) μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' :=
    div_nonneg (by positivity) (by linarith)
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  linarith

end TruncatedU1

end LGT
