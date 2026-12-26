/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkEnergyBridge

/-!
# Quark matter in `SU(N)` at strong coupling: the vacuum, the onset and the staircase

The model is that of `LGTLean/Examples/BaryonOnset.lean` for `SU(N)`, `N ≥ 3`, on the torus
`V = (ℤ/L)^d`, `4 d ∣ L`: staggered quarks of mass `M`, hopping amplitudes with `|t_e| = τ`,
coefficients `β_p` that depend only on the plane of the plaquette, `τ, |β_p| ≤ θ`, without
truncation of the links. `E(N₁)` is the lowest energy of the gauge-invariant states with `N₁` quarks
(`LGT.YangMills.quarkEnergy`), `σ = a C_F`, `Δ = min(σ, M)`, `n₀ = N |V| / 2`, and

`μ₂ = M + 2 d τ² / (2 M + σ)`, `W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`.

`LGT.YangMills.exists_quark_matter_phases`: there are `x₀, C₀ > 0`, which depend on `N` and `d`
only, such that for `θ ≤ x₀ Δ` and `δ = 160 e N d θ`

* for `|μ| ≤ M - δ` the Hamiltonian `H - μ 𝒩` has a unique ground state, gauge invariant, and a
  gap of at least `min(σ, M - |μ|) - δ / 5`; for `|μ| < M - δ` it has exactly `n₀` quarks;
* for `μ ≥ M + δ` there is also a unique gauge-invariant ground state with a gap of at least
  `min(σ, μ - M) - δ / 5`; for `μ > M + δ` it
  has exactly `N |V| = 2 n₀` quarks;
* there is `μ_c` with `|μ_c - μ₂| ≤ C₀ θ⁴ / Δ³` such that with `x_j = μ_c + (2 d W / N) j` and
  `M_k = n₀ (1 + k / (2 d))` the number `N₁` of quarks with the lowest `E(N₁) - μ N₁` satisfies, for
  `k = 0, …, 2 d` and all `μ`,

  `N₁ - M_k ≤ C₀ θ⁵ |V| / (Δ⁴ (x_k - μ))` if `μ < x_k`,

  `M_k - N₁ ≤ C₀ θ⁵ |V| / (Δ⁴ (μ - x_{k-1}))` if `μ > x_{k-1}`.

So the density of the quarks leaves its value for half filling at `μ = x_0 = μ_c`, near `μ₂`, and
goes to that of the filled lattice at `x_{2d-1}` in `2 d` equal steps. For `|μ - M| < δ` nothing is
said on uniqueness or on a gap.
-/

open ManyBody MeasureTheory
open Matrix (specialUnitaryGroup)
open scoped TensorProduct

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
  (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {L d : ℕ} [NeZero L] [Fact (1 < L)] {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
  {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
  {t : (Fin d → ZMod L) × Fin d → ℂ}

/-- **The lowest energy with `N₁` quarks in the two pictures**, for `SU(N)` on the torus. -/
theorem quarkEnergy_eq_sInf [Nontrivial (Fin N)] {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) (r : (Fin d → ZMod L) ↪ ℕ) (N₁ : ℕ) :
    letI := rankOrder r
    quarkEnergy hT μ a₀ m β t N₁ = sInf (quarkEnergies b ev o (hypercubicTorus L d)
        (hypercubicSquares L d) β t a₀ m r N₁) ∧
      (numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ ↔
        (quarkEnergies b ev o (hypercubicTorus L d) (hypercubicSquares L d) β t a₀ m r
          N₁).Nonempty) := by
  let _ := rankOrder r
  have hb := hq.isLinkBasis
  obtain ⟨u₀, -, ⟨f, hUl⟩, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have h := minMaxValueOn_numberSector_eq_sInf (o := o) (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) (β := β) (t := t) (a₀ := a₀) (m := m) hT
    (fun g ↦ (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2)
    (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2)
    specialUnitaryHom_mem_unitaryGroup hUl hb.casimir_eq (fun k ↦ by
      by_cases hk : k = o
      · rw [hk, hb.ev_vacuum]
      · exact hC.le.trans (hb.le_ev k hk)) hb.finite r N₁
  refine ⟨Eq.trans ?_ h.1, h.2⟩
  rw [quarkEnergy, minMaxValue, rayleighBounds_eq _ μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hb.haarInner_eq]
  rfl

attribute [local instance high] LinearOrder.toDecidableEq

include hT μ in
/-- There are at most `N |V|` quarks. -/
theorem le_of_numberSector_ne_bot [μ.IsOpenPosMeasure] (hN : 3 ≤ N)
    [i : LinearOrder (Fin d → ZMod L)] {N₁ : ℕ}
    (h : numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥) :
    N₁ ≤ N * Fintype.card (Fin d → ZMod L) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  obtain ⟨r, rfl⟩ := @exists_rankOrder_eq (Fin d → ZMod L) _ Fintype.decidablePiFintype i
  let _ := rankOrder r
  obtain ⟨e, ψ, hψ, hψ1, -⟩ :=
    (quarkEnergy_eq_sInf hT μ (a₀ := 0) (m := m) (β := 0) (t := 0) hq r N₁).2.1 h
  obtain ⟨k, hk⟩ : ∃ k, ψ k ≠ 0 := by
    by_contra! h0
    have h1 : ψ = 0 := lp.ext (funext h0)
    rw [h1, norm_zero] at hψ1
    exact zero_ne_one hψ1
  have h1 : MatterSites.totalNumber Finset.card k = N₁ := by
    by_contra h0
    exact hk (hψ.2 k h0)
  rw [← h1, MatterSites.totalNumber]
  refine (Finset.sum_le_card_nsmul _ _ N fun v _ ↦ ?_).trans (by simp [mul_comm])
  simpa using (k (.inr v)).2.card_le_univ

/-- The slopes of the energy at the corners: `x_j = μ_c + (2 d W / N) j`. -/
def stairPosition (N d : ℕ) (σ M τ μc j : ℝ) : ℝ :=
  μc + 2 * d * (repulsion (Fin N) σ (2 * M) * τ ^ 4) / N * j

/-- **The corners of the lowest energy** as a function of the number of the quarks, with the model
of the site picture that gives `μ_c = M + κ₁ / N`. -/
theorem exists_quarkEnergy_corners_model {κ : Type}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) (hN : 3 ≤ N) {d : ℕ} (hd : 1 ≤ d) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L] [Fact (1 < L)], 4 * d ∣ L →
      ∀ (r : (Fin d → ZMod L) ↪ ℕ) {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L d M m →
      (∀ p, ‖β p‖ ≤ θ) → (∀ p p', p.2 = p'.2 → β p = β p') → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      letI := rankOrder r
      ∃ u s κ₁, IsTorusModel T b ev o r a₀ M θ τ m β t u s κ₁ ∧
        |M + κ₁ / N - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ k ≤ 2 * d, ∃ M₁ : ℕ,
          (M₁ : ℝ) = N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d)) ∧
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m M₁ ≠ ⊥ ∧
          ∀ N₁ : ℕ, numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
            ∀ j : ℝ, j = k - 1 ∨ j = k →
            quarkEnergy hT μ a₀ m β t M₁ +
                stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ (M + κ₁ / N) j * (N₁ - M₁) -
              C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 *
                Fintype.card (Fin d → ZMod L) ≤ quarkEnergy hT μ a₀ m β t N₁ := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨x₀, C₀, hx₀, hC₀, H⟩ := hq.exists_corners hN hd
  refine ⟨x₀, C₀, hx₀, hC₀, ?_⟩
  intro L _ _ hL r a₀ M θ τ m β t ha₀ hM hθ hm hβ hβt ht hτ hle
  let _ := rankOrder r
  obtain ⟨u, s, κ₁, hmod, hμc, H⟩ := H hL r ha₀ hM hθ hm hβ hβt ht hτ hle
  refine ⟨u, s, κ₁, hmod, hμc, fun k hk ↦ ?_⟩
  obtain ⟨M₁, hM₁, e₀, he₀, H⟩ := H k hk
  have h1 := quarkEnergy_eq_sInf hT μ (a₀ := a₀) (m := m) (β := β) (t := t) hq r
  refine ⟨M₁, hM₁, (h1 M₁).2.2 ⟨e₀, he₀⟩, fun N₁ hN₁ j hj ↦ ?_⟩
  have h2 : quarkEnergy hT μ a₀ m β t M₁ ≤ e₀ := by
    rw [(h1 M₁).1]
    refine csInf_le ⟨_, fun e he ↦ H M₁ e he _ (.inr rfl)⟩ he₀
  rw [(h1 N₁).1]
  refine le_csInf ((h1 N₁).2.1 hN₁) fun e he ↦ le_trans ?_ (H N₁ e he j hj)
  rw [stairPosition]
  linarith

/-- **The corners of the lowest energy** as a function of the number of the quarks. -/
theorem exists_quarkEnergy_corners [μ.IsOpenPosMeasure] (hN : 3 ≤ N) {d : ℕ} (hd : 1 ≤ d) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L] [Fact (1 < L)]
      [LinearOrder (Fin d → ZMod L)], 4 * d ∣ L →
      ∀ {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L d M m →
      (∀ p, ‖β p‖ ≤ θ) → (∀ p p', p.2 = p'.2 → β p = β p') → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∃ μc : ℝ, |μc - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ k ≤ 2 * d, ∃ M₁ : ℕ,
          (M₁ : ℝ) = N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d)) ∧
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m M₁ ≠ ⊥ ∧
          ∀ N₁ : ℕ, numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
            ∀ j : ℝ, j = k - 1 ∨ j = k →
            quarkEnergy hT μ a₀ m β t M₁ +
                stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc j * (N₁ - M₁) -
              C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 *
                Fintype.card (Fin d → ZMod L) ≤ quarkEnergy hT μ a₀ m β t N₁ := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  obtain ⟨x₀, C₀, hx₀, hC₀, H⟩ := exists_quarkEnergy_corners_model hT μ hq hN hd
  refine ⟨x₀, C₀, hx₀, hC₀, ?_⟩
  intro L _ _ i hL a₀ M θ τ m β t ha₀ hM hθ hm hβ hβt ht hτ hle
  obtain ⟨r, rfl⟩ := @exists_rankOrder_eq (Fin d → ZMod L) _ Fintype.decidablePiFintype i
  obtain ⟨u, s, κ₁, -, h1, h2⟩ := H hL r ha₀ hM hθ hm hβ hβt ht hτ hle
  exact ⟨M + κ₁ / N, h1, h2⟩

/-- **The vacuum, the onset and the staircase of quark matter in `SU(N)`, `N ≥ 3`, at strong
coupling**, see the module docstring: the unique gapped ground states at half filling for
`|s| ≤ M - δ` and of the filled lattice for `s ≥ M + δ`, `δ = 160 e N d θ`, and the numbers `N₁` of
the quarks that minimize `E(N₁) - s N₁` for all chemical potentials `s`. -/
theorem exists_quark_matter_phases [μ.IsOpenPosMeasure] (hN : 3 ≤ N) {d : ℕ} (hd : 1 ≤ d) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L] [Fact (1 < L)]
      [LinearOrder (Fin d → ZMod L)], 4 * d ∣ L →
      ∀ {a₀ M θ τ : ℝ} {m : (Fin d → ZMod L) → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L d M m →
      (∀ p, ‖β p‖ ≤ θ) → (∀ p p', p.2 = p'.2 → β p = β p') → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      -- the gapped vacua
      (∀ s, |s| ≤ M - 160 * Real.exp 1 * N * d * θ →
        HasGappedVacuum (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ continuous_specialUnitaryHom
          (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) fun x ↦ m x - s)
          (min (a₀ * fundamentalCasimir (Fin N)) (M - |s|) -
            32 * Real.exp 1 * N * d * θ)) ∧
      (∀ s, M + 160 * Real.exp 1 * N * d * θ ≤ s →
        HasGappedVacuum (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ continuous_specialUnitaryHom
          (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
            (fun _ ↦ a₀) fun x ↦ m x - s)
          (min (a₀ * fundamentalCasimir (Fin N)) (s - M) -
            32 * Real.exp 1 * N * d * θ)) ∧
      -- the numbers of the quarks
      ∃ μc : ℝ, |μc - (M + 2 * d * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ (s : ℝ) (N₁ : ℕ),
          numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
          (∀ N₂ : ℕ, numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₂ ≠ ⊥ →
            quarkEnergy hT μ a₀ m β t N₁ - s * N₁ ≤ quarkEnergy hT μ a₀ m β t N₂ - s * N₂) →
          (|s| < M - 160 * Real.exp 1 * N * d * θ →
            2 * N₁ = N * Fintype.card (Fin d → ZMod L)) ∧
          (M + 160 * Real.exp 1 * N * d * θ < s → N₁ = N * Fintype.card (Fin d → ZMod L)) ∧
          ∀ k ≤ 2 * d,
            (s < stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc k →
              (N₁ : ℝ) - N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d)) ≤
                C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 *
                  Fintype.card (Fin d → ZMod L) /
                    (stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc k - s)) ∧
            (stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc (k - 1) < s →
              N * Fintype.card (Fin d → ZMod L) / 2 * (1 + k / (2 * d)) - (N₁ : ℝ) ≤
                C₀ * θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 *
                  Fintype.card (Fin d → ZMod L) /
                    (s - stairPosition N d (a₀ * fundamentalCasimir (Fin N)) M τ μc (k - 1))) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨x₀, C₀, hx₀, hC₀, H⟩ := exists_quarkEnergy_corners hT μ hN hd
  have hK : 0 < 160 * Real.exp 1 * N * d := by
    have h1 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have h2 : (0 : ℝ) < d := by exact_mod_cast hd
    positivity
  refine ⟨min x₀ (1 / (2 * (160 * Real.exp 1 * N * d))), C₀, lt_min hx₀ (by positivity), hC₀, ?_⟩
  intro L _ _ _ hL a₀ M θ τ m β t ha₀ hM hθ hm hβ hβt ht hτ hle
  set σ := a₀ * fundamentalCasimir (Fin N) with hσ
  have hσ0 : 0 < σ := mul_pos ha₀ fundamentalCasimir_pos
  have hΔ : 0 < min σ M := lt_min hσ0 hM
  have hδ : 160 * Real.exp 1 * N * d * θ ≤ min σ M / 2 := by
    have h1 := hle.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hΔ.le)
    have h2 := mul_le_mul_of_nonneg_left h1 hK.le
    refine h2.trans (le_of_eq ?_)
    field_simp
  have ht' : ∀ e, ‖t e‖ ≤ θ := fun e ↦ (ht e).le.trans hτ
  have hcard : (Fintype.card (Fin N) : ℝ) = N := by rw [Fintype.card_fin]
  have hσ' : 160 * Real.exp 1 * Fintype.card (Fin N) * d * θ ≤ σ := by
    rw [hcard]; linarith [min_le_left σ M]
  have hM' : 160 * Real.exp 1 * Fintype.card (Fin N) * d * θ < M := by
    rw [hcard]; linarith [min_le_right σ M]
  have h₁ := fun s hs ↦ (hasGappedVacuum_chemicalPotential hT μ (s := s) hd hθ hm hβ ht' hσ' hs).2
  have h₂ := fun s hs ↦
    (hasGappedVacuum_chemicalPotential_filled hT μ (s := s) hd hθ hm hβ ht' hσ' hs).2
  rw [hcard] at h₁ h₂
  refine ⟨h₁, h₂, ?_⟩
  obtain ⟨μc, hμc, H⟩ := H hL ha₀ hM hθ hm hβ hβt ht hτ
    (hle.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hΔ.le))
  refine ⟨μc, hμc, fun s N₁ hN₁ hmin ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_, fun k hk ↦ ?_⟩⟩
  · obtain ⟨n₀, h0, h1, -⟩ := H 0 (Nat.zero_le _)
    have h2 : 2 * n₀ = N * Fintype.card (Fin d → ZMod L) := by
      have h3 : (2 * n₀ : ℝ) = N * Fintype.card (Fin d → ZMod L) := by rw [h0]; push_cast; ring
      exact_mod_cast h3
    by_contra hne
    have h3 := quarkEnergy_half_lt hT μ (N₀ := n₀) (N₁ := N₁) (s := s) hd hθ hm hβ ht' hσ' hM'
      (by rwa [Fintype.card_fin]) (fun h ↦ hne (by rw [h, h2])) hN₁ (by rwa [hcard])
    exact absurd (hmin n₀ h1) (not_le.2 h3)
  · obtain ⟨n₁, h0, h1, -⟩ := H (2 * d) le_rfl
    have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have h2 : n₁ = Fintype.card (Fin N) * Fintype.card (Fin d → ZMod L) := by
      have h3 : (n₁ : ℝ) = Fintype.card (Fin N) * Fintype.card (Fin d → ZMod L) := by
        rw [h0, hcard]; push_cast; field_simp; ring
      exact_mod_cast h3
    have hle₁ : N₁ ≤ Fintype.card (Fin N) * Fintype.card (Fin d → ZMod L) :=
      by
      rw [Fintype.card_fin]
      exact le_of_numberSector_ne_bot hT μ hN hN₁
    by_contra hne
    rw [← Fintype.card_fin N] at hne
    have h3 := quarkEnergy_filled_lt hT μ (N₁ := N₁) (s := s) hd hθ hm hβ ht' hσ' hM'
      (lt_of_le_of_ne hle₁ hne) hN₁ (by rwa [hcard])
    have h4 := hmin n₁ h1
    rw [h2] at h4
    push_cast at h4
    linarith
  · obtain ⟨M₁, h0, h1, h2⟩ := H k hk
    have h3 := hmin M₁ h1
    rw [← h0]
    constructor
    · intro hs
      rw [le_div_iff₀ (sub_pos.2 hs)]
      linarith [h2 N₁ hN₁ k (.inr rfl)]
    · intro hs
      rw [le_div_iff₀ (sub_pos.2 hs)]
      linarith [h2 N₁ hN₁ (k - 1) (.inl rfl)]

end YangMills

end LGT

end
