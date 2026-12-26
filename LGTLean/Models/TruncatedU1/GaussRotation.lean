/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TruncatedU1.GaussProtectionHypercubic
import LGTLean.Reduction.GaussRotationProtection

/-!
# One gauge transformation after every step of a truncated `U(1)` theory

For the Hamiltonian `H₀ + Σ_j W_j` of `LGTLean.Models.TruncatedU1.GaussProtection`, a truncated
`U(1)` lattice gauge theory with hard-core matter and an arbitrary local self-adjoint perturbation,
the circuit
```
(R e^{-iε(H₀ + Σ_j W_j)})^k ,   R = Π_v e^{-(2 π i / M) a_v Q_v} ,
```
with one gauge transformation `R` after every step of the length `ε`, conserves the Gauss law `Q_v`
at every vertex for a time that is exponential in the size `R₀` of the regions on which `R`
separates the values of the Gauss laws. With at most `g` links at a vertex, fluxes bounded by `f`
and at most `N` vertices in a ball of radius `R₀ - 1`, the period is `M = (2 g f + 2)^N`.

On the hypercubic torus `(ℤ/L)^d` with the fluxes `-f, …, f`, `M = (4 d f + 2)^{(2 R₀ - 1)^d}`, and
no constant depends on `L` (`LGT.TruncatedU1.exists_rotation_protection_truncated`). The rotation
at a vertex is the product of a phase of the charge there and of phases of the fluxes on the links
that end there; all rotations act in one step.

Scope: as in `LGTLean.Models.TruncatedU1.GaussProtection`, the flux takes finitely many values;
see `docs/paper-gaps/truncated_u1_protection.tex`.

Source: Tran, Su, Carney and Taylor, arXiv:2006.16248 (`main-arxiv.tex`), lines 722–852, for the
scheme on the Schwinger model with links truncated to `2 Λ` fluxes, whose link variable is cyclic.
The Hamiltonian is that of Zohar and Burrello, arXiv:1409.3085v2, with the truncation of
lines 569–573, where the link variable vanishes at the largest flux.

## Main results

* `LGT.TruncatedU1.exists_rotation_protection` — any finite lattice.
* `LGT.TruncatedU1.exists_rotation_protection_truncated` — the hypercubic torus.
-/

open Finset Matrix NormedSpace
open scoped Matrix.Norms.L2Operator NNReal

noncomputable section

namespace LGT

namespace TruncatedU1

open ManyBody ManyBody.Potential PeriodicAverage GaugeSystem HardCoreBoson FiniteGroupFermion

section Any

variable {G : Type*} [Group G] {c : G →* ℂˣ} {V E : Type*} [Fintype V] [LinearOrder V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E} {X : E → Type*} [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)]
  {F : ∀ e, FluxLink ℂ (X e)} {s : V → ℤ} {P : Type*} [Fintype P] {h : ∀ e, X e → ℝ} {m : V → ℝ}
  {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {t : E → ℂ} {ρ : P → P}
  (hρ : (system c Λ F s).IsOrientationReversal plaq β ρ) (hF : ∀ e, (F e).IsContractive)
  {J : Type*} [Fintype J] {T : J → Finset V}
  {W : J → Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ}
  (hW : ∀ j, IsSelfAdjoint (W j)) {g p l b r : ℕ} {ε μ β₀ t₀ δ : ℝ≥0}
  (hg : ∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) (hp : ∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p)
  (hsz : ∀ q, #(plaq q).2.vertices ≤ l) (hb : ∀ x, #{j | x ∈ T j} ≤ b) (hr : ∀ j, #(T j) ≤ r)
  (hε : ∀ e x, |h e x| ≤ ε) (hμ : ∀ v, |m v| ≤ μ) (hβ : ∀ q, ‖β q‖ ≤ β₀) (ht : ∀ e, ‖t e‖ ≤ t₀)
  (hδ : ∀ j, ‖W j‖ ≤ δ)
include hρ hF hW hg hp hsz hb hr hε hμ hβ ht hδ

/-- **A digital simulation of a truncated `U(1)` theory with one gauge transformation after every
step.** Let `Γ` be a graph on the vertices whose balls of radius `R₀ - 1` have at most `N` vertices
and in which the ends of every link are adjacent and the plaquettes and the supports `T_j` of the
perturbation are connected. There are integers `1 ≤ a_v ≤ (2 g f + 2)^{N - 1}` such that, with
`M = (2 g f + 2)^N`, for `ln 2 / 2 ≤ κ' < κ₀`, `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')` and steps `x`
with `κ' (R₀ + 1) λ₁ / ln 2 ≤ 2 π / (M x)`, the circuit `𝒞 = R e^{-ix(H₀ + Σ_j W_j)}`,
`R = Π_v e^{-(2πi / M) a_v Q_v}`, satisfies
`‖𝒞^{-k} Q_v 𝒞^k - Q_v‖`
`≤ 2 ‖Q_v‖ ((M x λ₁ / 2 π) e^{κ₀ - κ'} + 10 k x J(κ₀) e^{-κ' (R₀ + 1)})`
at every vertex and for every number `k` of steps. -/
theorem exists_rotation_protection (hloop : ∀ e, Λ.src e ≠ Λ.dst e) {f : ℕ}
    (hf : ∀ e x, |(F e).flux x| ≤ f) (hWT : ∀ j, W j ∈ (net c Λ F s).region (T j))
    (Γ : SimpleGraph V) (hΓl : ∀ e, Γ.Adj (Λ.src e) (Λ.dst e))
    (hΓp : ∀ q, IsConnectedIn Γ (plaq q).2.vertices) (hΓT : ∀ j, IsConnectedIn Γ (T j)) {R N : ℕ}
    (hR : 1 ≤ R) (hN : ∀ x, #(graphBall Γ x (R - 1)) ≤ N) :
    ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * f + 2) ^ (N - 1)) ∧
      ∀ {κ₀ κ' x : ℝ}, 0 < x → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 *
          energyScale (couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀) κ₀ κ' ≤
          2 * Real.pi / (((2 * g * f + 2) ^ N : ℕ) * x) →
        ∀ (v : V) (k : ℕ),
        ‖star ((chargeUnitary (gaussOp c Λ F s) a ((2 * g * f + 2) ^ N) univ *
              exp ((-x) • (Complex.I • ((model c Λ F s h m plaq β t).fermionicHamiltonian
                (fun _ ↦ parity ℂ) + ∑ j, W j)))) ^ k) * gaussOp c Λ F s v *
            (chargeUnitary (gaussOp c Λ F s) a ((2 * g * f + 2) ^ N) univ *
              exp ((-x) • (Complex.I • ((model c Λ F s h m plaq β t).fermionicHamiltonian
                (fun _ ↦ parity ℂ) + ∑ j, W j)))) ^ k - gaussOp c Λ F s v‖ ≤
          2 * ‖gaussOp c Λ F s v‖ *
            (energyScale (couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀) κ₀ κ' /
                (2 * Real.pi / (((2 * g * f + 2) ^ N : ℕ) * x)) * Real.exp (κ₀ - κ') +
              10 * (k * x) * couplingStrength g p l b r 1 ε μ β₀ t₀ δ κ₀ *
                Real.exp (-(κ' * (R + 1)))) := by
  have h1 := KogutSusskind.exists_rotation_protection
    (termBounds c Λ F s h m plaq β t hF T W hg hp hsz hb hr hε hμ hβ ht hδ)
    (fun _ ↦ parity_mul_self) (isGaussLaw_gaussOp c Λ F s) (isSelfAdjoint_gaussOp c Λ F s)
    (hasIntegerSpectrum_gaussOp c Λ F s) (m := 2 * g * f + 2) (by lia)
    (fun u μ hμ ν hν ↦ by
      have h2 := abs_sub_lt_width c Λ F s hloop hf hg u μ hμ ν hν
      push_cast at h2 ⊢
      exact h2) (star_gather_model hρ) hW
    (KogutSusskind.fermionicTerm_mem_vertexNet _ (fun v ↦ isJWString_parity c (s v))
      (fun v ↦ (commute_parity_number (𝕜 := ℂ)).smul_right _) (isGaussLaw_gaussOp c Λ F s)) hWT Γ
    (by
      rintro (e | v | q | i)
      · exact isConnectedIn_pair (hΓl e)
      · exact isConnectedIn_singleton Γ v
      · exact hΓp q
      · change IsConnectedIn Γ ((model c Λ F s h m plaq β t).hop i).2.2.vertices
        rw [vertices_hop_model]
        exact isConnectedIn_pair (hΓl i.1)) hΓT hR hN
  simp only [strength_termBounds] at h1
  obtain ⟨a, ha, h2⟩ := h1
  exact ⟨a, fun v ↦ ⟨(ha v).1, (ha v).2.trans_eq (by push_cast; rfl)⟩, h2⟩

end Any

section Hypercubic

/- The equality of the vertices is decided by their linear order, as in the general statement. -/
attribute [local instance high] LinearOrder.toDecidableEq

variable {L d : ℕ} [NeZero L] [Fact (1 < L)] [LinearOrder (Fin d → ZMod L)]

/-- **A digital simulation of the Kogut–Susskind Hamiltonian of `U(1)`, truncated to the fluxes
`-f, …, f`, on the hypercubic torus, with one gauge transformation after every step.** Let
`H₀ = (e²/2) Σ_e E_e² + Σ_v m_v n_v + Σ_□ (λ_B U_□ + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`, and let
`Σ_j W_j` be the perturbation of `exists_linear_protection_truncated`. For every `R₀ ≥ 1` there are
integers `1 ≤ a_v ≤ (4 d f + 2)^{(2 R₀ - 1)^d - 1}` such that, with
`M = (4 d f + 2)^{(2 R₀ - 1)^d}`, for `ln 2 / 2 ≤ κ' < κ₀` and steps `x` with
`κ' (R₀ + 1) λ₁ / ln 2 ≤ 2 π / (M x)`, the circuit
`𝒞 = R e^{-ix(H₀ + Σ_j W_j)}`, `R = Π_v e^{-(2πi / M) a_v Q_v}`, satisfies
`‖𝒞^{-k} Q_v 𝒞^k - Q_v‖`
`≤ 2 ‖Q_v‖ ((M x λ₁ / 2 π) e^{κ₀ - κ'} + 10 k x J(κ₀) e^{-κ' (R₀ + 1)})`
at every vertex and for all `k`, where `λ₁ = 60 π e^{-κ'} J(κ₀) / (κ₀ - κ')` and
`J(κ) = 2 d e^{2 κ} (e² f² / 2 + 2 t) + e^κ μ + 4 d (d - 1) e^{4 κ} |λ_B| + b e^{r κ} δ`. No
constant depends on `L`. -/
theorem exists_rotation_protection_truncated (f : ℕ) (s : (Fin d → ZMod L) → ℤ) {J : Type*}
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
      ∀ {κ₀ κ' x : ℝ}, 0 < x → Real.log 2 ≤ 2 * κ' → κ' < κ₀ →
        κ' * (R + 1) / Real.log 2 * energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r
          1 (e₀ ^ 2 / 2 * f ^ 2 : ℝ≥0) μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' ≤
          2 * Real.pi / (((4 * d * f + 2) ^ (2 * R - 1) ^ d : ℕ) * x) →
        ∀ (v : Fin d → ZMod L) (k : ℕ),
        letI Q := gaussOp Circle.toUnits (hypercubicTorus L d) (fun _ ↦ FluxLink.truncated f) s
        letI 𝒞 := chargeUnitary Q a ((4 * d * f + 2) ^ (2 * R - 1) ^ d) univ *
          exp ((-x) • (Complex.I •
            ((hypercubicModel Circle.toUnits (fun _ ↦ FluxLink.truncated f) s
              (fun _ l ↦ (e₀ : ℝ) ^ 2 / 2 * (l.val : ℝ) ^ 2) m t lamB).fermionicHamiltonian
                (fun _ ↦ parity ℂ) + ∑ j, W j)))
        ‖star (𝒞 ^ k) * Q v * 𝒞 ^ k - Q v‖ ≤
          2 * ‖Q v‖ *
            (energyScale (couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1
                (e₀ ^ 2 / 2 * f ^ 2 : ℝ≥0) μ ‖lamB‖₊ t₀ δ κ₀) κ₀ κ' /
                (2 * Real.pi / (((4 * d * f + 2) ^ (2 * R - 1) ^ d : ℕ) * x)) *
                Real.exp (κ₀ - κ') +
              10 * (k * x) * couplingStrength (2 * d) (4 * (d * d - d)) 4 b r 1
                (e₀ ^ 2 / 2 * f ^ 2 : ℝ≥0) μ ‖lamB‖₊ t₀ δ κ₀ * Real.exp (-(κ' * (R + 1)))) := by
  have h1 := exists_rotation_protection (c := Circle.toUnits)
    (F := fun _ ↦ FluxLink.truncated f)
    (h := fun _ l ↦ (e₀ : ℝ) ^ 2 / 2 * (l.val : ℝ) ^ 2) (ε := e₀ ^ 2 / 2 * f ^ 2) (m := m)
    (GaugeSystem.isOrientationReversal_hypercubic
      (system Circle.toUnits (hypercubicTorus L d) (fun _ ↦ FluxLink.truncated f) s) lamB)
    (fun _ ↦ FluxLink.isContractive_truncated f) hW
    (fun x ↦ card_filter_mem_linkEnds_hypercubic x)
    (fun x ↦ card_filter_mem_vertices_hypercubicPlaquette x)
    (fun q ↦ card_vertices_hypercubicPlaquette_le q.1 q.2.val.1 q.2.val.2) hb hr
    (fun _ l ↦ by
      rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
      push_cast
      have h2 : |(l.val : ℝ)| ≤ f := by exact_mod_cast FluxLink.abs_flux_truncated_le f l
      gcongr) hμ (norm_hypercubicCoupling lamB) ht hδ hypercubic_src_ne_dst
    (fun _ ↦ FluxLink.abs_flux_truncated_le f) hWT (hypercubicNeighbours L d)
    (fun e ↦ hypercubicNeighbours_adj_single e.1 e.2)
    (fun q ↦ isConnectedIn_hypercubicPlaquette q.1 q.2.val.1 q.2.val.2) hΓT hR
    (N := (2 * R - 1) ^ d) (fun x ↦ (card_graphBall_hypercubicNeighbours_le x (R - 1)).trans
      (Nat.pow_le_pow_left (by lia) d))
  have h2 : 2 * (2 * d) * f + 2 = 4 * d * f + 2 := by ring
  have h3 : (2 * (2 * d : ℕ) * f + 2 : ℤ) = 4 * d * f + 2 := by
    push_cast
    ring
  rwa [h2, h3] at h1

end Hypercubic

end TruncatedU1

end LGT
