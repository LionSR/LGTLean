/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TruncatedU1.GaussProtection
import LGTLean.Reduction.GaussPenaltyPowers

/-!
# Quantum link models on any lattice: protection for times of any power of the strength

For a truncated `U(1)` lattice gauge theory or a quantum link model with fermions on any finite
lattice (`LGTLean/Models/TruncatedU1/Defs.lean`), with an arbitrary local gauge-breaking
perturbation `Σ_j W_j`, the linear protection `λ Σ_v c_v Q_v` with bounded integer coefficients
conserves every Gauss law `Q_v` for times that are small against `λ^k`
(`LGT.TruncatedU1.exists_power_protection`):
```
‖τ_x(Q_v) - Q_v‖ ≤ 2 C ‖Q_v‖ (λ^{s/q} / λ + |x| / λ^k).
```
Here the terms have at most `s` vertices, and `C` depends on `k`, `q` and the couplings, not on the
number of vertices. The coefficients satisfy `1 ≤ c_v ≤ (2 g f + 2)^{N - 1}`, where `N` bounds the
number of vertices in the balls of radius `R - 1` of the lattice, `R + 1 ≥ q k + s`. For the
hypercubic lattice in `d` dimensions `N` is of the order `(q k)^d`.

This is `LGT.TruncatedU1.exists_linear_protection` with a decay rate that grows as `(ln λ) / q`
(`LGT.exists_decay_rate`). Links of every spin are included, as `LGT.FluxLink` with the flux
`-S, …, S` shifted to integers.

## Main results

* `LGT.TruncatedU1.exists_power_protection`.
-/

open Finset ManyBody ManyBody.Potential NormedSpace LGT.PeriodicAverage
open scoped NNReal Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-- The strength of the couplings grows at most as `e^{s κ}` with the decay rate, if the terms have
at most `s` vertices. -/
theorem couplingStrength_add_one_le {g p l b r u s : ℕ} (h2 : 2 ≤ s) (hl : l ≤ s) (hr : r ≤ s)
    (ε μ β t δ : ℝ≥0) {κ : ℝ} (hκ : 0 ≤ κ) : couplingStrength g p l b r u ε μ β t δ (κ + 1) ≤
      couplingStrength g p l b r u ε μ β t δ 1 * Real.exp (s * κ) := by
  have h : ∀ {a : ℕ}, a ≤ s → Real.exp ((κ + 1) * a) ≤ Real.exp (1 * a) * Real.exp (s * κ) :=
    fun {a} ha ↦ by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : (a : ℝ) ≤ s := by exact_mod_cast ha
      nlinarith
  have h1 := h h2
  have h3 := h (a := 1) (by omega)
  push_cast at h1 h3
  rw [mul_one, mul_one] at h3
  have h4 := h hl
  have h5 := h hr
  unfold couplingStrength
  calc _ ≤ g * (Real.exp (1 * 2) * Real.exp (s * κ) * (ε + 2 * (t * u))) +
        Real.exp 1 * Real.exp (s * κ) * μ +
        p * (Real.exp (1 * l) * Real.exp (s * κ) * (β * u)) +
        b * (Real.exp (1 * r) * Real.exp (s * κ) * δ) := by gcongr
    _ = _ := by ring

namespace TruncatedU1

open GaugeSystem HardCoreBoson

/-- **Protection of the Gauss laws of a quantum link model for times of the order `λ^k`, on any
lattice and uniformly in the volume.** Fix the numbers `g`, `p`, `l`, `b`, `r` and the bounds `ε`,
`μ`, `β₀`, `t₀`, `δ` of the couplings of `LGT.TruncatedU1.exists_linear_protection`, let all terms
have at most `n` vertices, `2, l, r ≤ n`, and let `q ≥ 2 n` and `R + 1 ≥ q k + n`. There are `C` and
`λ₀` such that on every lattice with links of integer flux `|E| ≤ f` and contractive link variables,
for every graph `Γ` on the vertices whose balls of radius `R - 1` have at most `N` vertices and in
which the terms are connected, there are integers `1 ≤ a_v ≤ (2 g f + 2)^{N - 1}` with
`‖τ_x(Q_v) - Q_v‖ ≤ 2 C ‖Q_v‖ (λ^{n/q} / λ + |x| / λ^k)` under `λ Σ_v a_v Q_v + H₀ + Σ_j W_j`, for
all `λ ≥ λ₀`, every vertex and all times. -/
theorem exists_power_protection {k q n R : ℕ} (hq0 : 1 ≤ q) (hq : 2 * n ≤ q)
    (hR : q * k + n ≤ R + 1) (hR1 : 1 ≤ R) {g p l b r : ℕ} (hn : 2 ≤ n) (hl : l ≤ n) (hr' : r ≤ n)
    (ε μ β₀ t₀ δ : ℝ≥0) :
    ∃ C lam₀ : ℝ, 0 ≤ C ∧ 1 ≤ lam₀ ∧ ∀ {𝔾 : Type*} [Group 𝔾] {c : 𝔾 →* ℂˣ} {V E : Type*}
      [Fintype V] [LinearOrder V] [Fintype E] [DecidableEq E] {Λ : Lattice V E} {X : E → Type*}
      [∀ e, Fintype (X e)] [∀ e, DecidableEq (X e)] {F : ∀ e, FluxLink ℂ (X e)} {s : V → ℤ}
      {P : Type*} [Fintype P] {h : ∀ e, X e → ℝ} {m : V → ℝ} {plaq : P → Σ x : V, Λ.Path x x}
      {β : P → ℂ} {t : E → ℂ} {ρ : P → P}, (system c Λ F s).IsOrientationReversal plaq β ρ →
      (∀ e, (F e).IsContractive) → ∀ {J : Type*} [Fintype J] {T : J → Finset V}
      {W : J → Matrix ((∀ e, X e) × (V → Bool)) ((∀ e, X e) × (V → Bool)) ℂ},
      (∀ j, IsSelfAdjoint (W j)) → (∀ x, #{e | x ∈ Λ.linkEnds e} ≤ g) →
      (∀ x, #{q | x ∈ (plaq q).2.vertices} ≤ p) → (∀ q, #(plaq q).2.vertices ≤ l) →
      (∀ x, #{j | x ∈ T j} ≤ b) → (∀ j, #(T j) ≤ r) → (∀ e x, |h e x| ≤ ε) → (∀ v, |m v| ≤ μ) →
      (∀ q, ‖β q‖ ≤ β₀) → (∀ e, ‖t e‖ ≤ t₀) → (∀ j, ‖W j‖ ≤ δ) →
      (∀ e, Λ.src e ≠ Λ.dst e) → ∀ {f : ℕ}, (∀ e x, |(F e).flux x| ≤ f) →
      (∀ j, W j ∈ (net c Λ F s).region (T j)) → ∀ (Γ : SimpleGraph V),
      (∀ e, Γ.Adj (Λ.src e) (Λ.dst e)) → (∀ q, IsConnectedIn Γ (plaq q).2.vertices) →
      (∀ j, IsConnectedIn Γ (T j)) → ∀ {N : ℕ}, (∀ x, #(graphBall Γ x (R - 1)) ≤ N) →
      ∃ a : V → ℤ, (∀ v, 1 ≤ a v ∧ a v ≤ (2 * g * f + 2) ^ (N - 1)) ∧
        ∀ lam, lam₀ ≤ lam → ∀ (v : V) (x : ℝ),
        ‖flow (lam • ∑ u, (a u : ℝ) • gaussOp c Λ F s u +
            ((model c Λ F s h m plaq β t).fermionicHamiltonian (fun _ ↦ parity ℂ) + ∑ j, W j)) x
            (gaussOp c Λ F s v) - gaussOp c Λ F s v‖ ≤
          2 * C * ‖gaussOp c Λ F s v‖ * (lam ^ (n / q : ℝ) / lam + |x| / lam ^ k) := by
  obtain ⟨C, lam₀, hC, hlam₀, hdecay⟩ := exists_decay_rate hq0 hq hR
    (couplingStrength_nonneg g p l b r 1 ε μ β₀ t₀ δ 1)
  refine ⟨C, lam₀, hC, hlam₀, ?_⟩
  intro 𝔾 _ c V E _ _ _ _ Λ X _ _ F s P _ h m plaq β t ρ hρ hF J _ T W hW hg hp hsz hb hr hε hμ hβ
    ht hδ hloop f hf hWT Γ hΓl hΓp hΓT N hN
  obtain ⟨a, ha, h1⟩ := exists_linear_protection hρ hF hW hg hp hsz hb hr hε hμ hβ ht hδ hloop hf
    hWT Γ hΓl hΓp hΓT hR1 hN
  refine ⟨a, ha, fun lam hlam v x ↦ ?_⟩
  obtain ⟨κ, hκ, h2⟩ := hdecay lam hlam
  have hκ0 : 0 ≤ κ := by linarith [Real.log_pos one_lt_two]
  obtain ⟨h3, h4⟩ := h2 _ (couplingStrength_nonneg g p l b r 1 ε μ β₀ t₀ δ (κ + 1))
    (couplingStrength_add_one_le hn hl hr' ε μ β₀ t₀ δ hκ0)
  refine (h1 (one_pos.trans_le (hlam₀.trans hlam)) hκ (lt_add_one κ) h3 v x).trans ?_
  calc _ ≤ 2 * ‖gaussOp c Λ F s v‖ * (C * (lam ^ (n / q : ℝ) / lam + |x| / lam ^ k)) := by
        gcongr
        exact h4 x
    _ = _ := by ring

end TruncatedU1

end LGT

end
