/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.QuarkMatterCrystal
import LGTLean.Examples.SiteLowStates

/-!
# The spectrum of the crystal of quark matter in one dimension

The model is that of `LGTLean/Examples/QuarkMatterCrystal.lean`: `SU(N)`, `N ≥ 3`, on the ring
`ℤ/L`, `4 ∣ L`, with staggered quarks of mass `M`, without truncation of the links, and
`σ = a C_F`, `Δ = min(σ, M)`, `W = (2 N / (σ + 2 M)³ + N / (σ (σ + 2 M)²)) τ⁴`.

`LGT.YangMills.exists_crystal_spectrum`: for every `ε > 0` there are `x₀, C₀ > 0`, which depend on
`N` and `ε` only, such that for `θ ≤ x₀ Δ`, `6 L e^{-L/4} < 1 - ε` and hopping amplitudes that are
invariant under the translation by two sites there is `μ_c` with
`|μ_c - M - 2 τ² / (2 M + σ)| ≤ C₀ θ⁴ / Δ³` and the following property. Let `h = N (μ - μ_c)` be in
the window `ε' W ≤ h ≤ (2 - ε') W`, `θ⁵ / Δ⁴ ≤ x₀ ε' W`, and `D₀ = min(h, 2 W - h)`. Then

* **the closed Hamiltonian `H - μ 𝒩` on the Hilbert space of the gauge-invariant states, for all
  numbers of quarks together, has exactly two eigenvalues, counted with multiplicity, below
  `E₀ + (1 - ε) D₀`**; they lie in `[E₀, E₀ + 6 L e^{-L/4} D₀]`, and the rest of the spectrum is in
  `[E₀ + (1 - ε) D₀, ∞)`;
* with the lowest energies `E(N₁)` of the states with `N₁` quarks,
  `E₀ ≤ E(Q) - μ Q ≤ E₀ + 6 L e^{-L/4} D₀` for `Q = 3 N L / 4`, and
  `E(N₁) - μ N₁ ≥ E₀ + (1 - ε) D₀` for all other `N₁`. So in the window the number of quarks in the
  ground state is exactly `3 N L / 4`.

The order of the two states is in `LGT.YangMills.IsQuarkLinkBasis.exists_crystal`, in the site
picture. The theorem is at strong coupling and a fixed lattice spacing; nothing is claimed on the
continuum limit.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct InnerProductSpace

noncomputable section

attribute [-instance] LGT.DualWeights.instMeasurableSpaceSU

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites FermionFock

variable {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialUnitaryHom (Fin N))}
  (hT : IsColourBasis T) (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

attribute [local instance high] LinearOrder.toDecidableEq

/-- **From several low states in the site picture to the Hamiltonian** with the chemical potential
`s'`, on the torus. -/
theorem IsQuarkLinkBasis.hasLowEigenspace_torus [μ.IsOpenPosMeasure] [Nontrivial (Fin N)]
    {κ : Type} {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    (hq : IsQuarkLinkBasis μ T b ev o) {L d : ℕ} [NeZero L] [Fact (1 < L)]
    (r : (Fin d → ZMod L) ↪ ℕ) {a₀ : ℝ} {m : (Fin d → ZMod L) → ℝ}
    {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
    {t : (Fin d → ZMod L) × Fin d → ℂ} (ha₀ : 0 < a₀) {s' E₀ δ Δ : ℝ} (hΔ : 0 ≤ Δ) {Q k : ℕ}
    (hk : 0 < k)
    {Ψ : Fin k → ConfigL2 ((Fin d → ZMod L) × Fin d ⊕ (Fin d → ZMod L)) (κ × Finset (Fin N))}
    {E' : Fin k → ℝ}
    (hQ : ∀ i, Ψ i ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d)
      (Finset.card : Finset (Fin N) → ℕ) Q)
    (hΨ : letI : DecidableEq (Fin d → ZMod L) := Fintype.decidablePiFintype
      IsGappedGroundSpaceOn (physicalSubspace b (basis (Fin N)) (hypercubicTorus L d)
        (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
      (MatterLattice.latticeEnergy ev (fun _ ↦ a₀) fun v S ↦ (m v - s') * S.card)
      (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ψ E' E₀ δ Δ) :
    letI := rankOrder r
    HasLowEigenspace (closedOperator (fun _ : Fin d → ZMod L ↦ basis (Fin N)) μ
        continuous_specialUnitaryHom
        (massiveHamiltonian (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t (fun _ ↦ a₀)
          fun x ↦ m x - s')
        (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L d) hT β (hypercubicSquares L d) t
          (fun _ ↦ a₀) fun x ↦ m x - s')) k E₀ δ Δ ∧
      (E₀ ≤ quarkEnergy hT μ a₀ m β t Q - s' * Q ∧
        quarkEnergy hT μ a₀ m β t Q - s' * Q ≤ E₀ + δ) ∧
      ∀ N₁ : ℕ, N₁ ≠ Q →
        numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L d) m N₁ ≠ ⊥ →
        E₀ + Δ ≤ quarkEnergy hT μ a₀ m β t N₁ - s' * N₁ := by
  let _ := rankOrder r
  have hE := quarkEnergy_eq_sInf hT μ (a₀ := a₀) (m := m) (β := β) (t := t) hq r
  obtain ⟨u₀, hb, ⟨f, hUl⟩, -⟩ := hq
  have hC : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hdet : ∀ g, (specialUnitaryHom (Fin N) g).det = 1 := fun g ↦
    (Matrix.mem_specialUnitaryGroup_iff.1 g.property).2
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hev : ∀ k, 0 ≤ ev k := fun k ↦ by
    by_cases hk : k = o
    · rw [hk, hb.ev_vacuum]
    · exact hC.le.trans (hb.le_ev k hk)
  have hlow : ∀ {N₁ : ℕ} {e : ℝ}, e ∈ quarkEnergies b ev o (hypercubicTorus L d)
      (hypercubicSquares L d) β t a₀ m r N₁ → _ := fun he ↦
    le_of_mem_quarkEnergies_of_groundSpace (Q := Q) hΨ hΔ hT hl hr hU hUl hb.casimir_eq hev
      hb.finite he
  have hmem := mem_quarkEnergies_of_groundSpace (r := r) hΨ hQ ⟨0, hk⟩
  refine ⟨hasLowEigenspace_of_isGappedGroundSpaceOn μ hC.le hb ha₀ hT hdet hUl r hk hΔ hΨ,
    ⟨?_, ?_⟩, fun N₁ hN₁ hne ↦ ?_⟩
  · rw [(hE Q).1]
    have h1 := le_csInf ⟨_, hmem⟩ fun e he ↦ (hlow he).1
    linarith
  · rw [(hE Q).1]
    have h1 := csInf_le ⟨_, fun e he ↦ (hlow he).1⟩ hmem
    linarith [hΨ.energy_le ⟨0, hk⟩]
  · rw [(hE N₁).1]
    have h1 := le_csInf ((hE N₁).2.1 hne) fun e he ↦ (hlow he).2 hQ hN₁
    linarith

/-- **The spectrum of the crystal of quark matter in one dimension**, for `SU(N)`, `N ≥ 3`, on the
Hilbert space of the gauge-invariant states. See the module docstring. -/
theorem exists_crystal_spectrum [μ.IsOpenPosMeasure] (hN : 3 ≤ N) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ C₀ : ℝ, 0 < x₀ ∧ 0 < C₀ ∧ ∀ {L : ℕ} [NeZero L] [Fact (1 < L)]
      [LinearOrder (Fin 1 → ZMod L)], 4 ∣ L → 6 * L * Real.exp (-(L / 4)) < 1 - ε →
      ∀ {a₀ M θ τ : ℝ} {m : (Fin 1 → ZMod L) → ℝ}
        (β : (Fin 1 → ZMod L) × {μν : Fin 1 × Fin 1 // μν.1 < μν.2} → ℂ)
        {t : (Fin 1 → ZMod L) × Fin 1 → ℂ},
      0 < a₀ → 0 < M → 0 < θ → IsStaggeredMass L 1 M m → (∀ e, ‖t e‖ = τ) → τ ≤ θ →
      (∀ v j, t (v + (fun _ ↦ 2), j) = t (v, j)) →
      θ ≤ x₀ * min (a₀ * fundamentalCasimir (Fin N)) M →
      ∃ μc : ℝ, |μc - (M + 2 * τ ^ 2 / (2 * M + a₀ * fundamentalCasimir (Fin N)))| ≤
          C₀ * θ ^ 4 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 3 ∧
        ∀ {s h W ε' : ℝ}, h = N * (s - μc) →
        W = repulsion (Fin N) (a₀ * fundamentalCasimir (Fin N)) (2 * M) * τ ^ 4 →
        ε' * W ≤ h → h ≤ (2 - ε') * W →
        θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 ≤ x₀ * (ε' * W) →
        0 < min h (2 * W - h) ∧ ∃ (E₀ : ℝ) (Q : ℕ), 4 * Q = 3 * N * L ∧
          HasLowEigenspace (closedOperator (fun _ : Fin 1 → ZMod L ↦ basis (Fin N)) μ
              continuous_specialUnitaryHom
              (massiveHamiltonian (Λ := hypercubicTorus L 1) hT β (hypercubicSquares L 1) t
                (fun _ ↦ a₀) fun x ↦ m x - s)
              (massiveHamiltonian_mem_physical (Λ := hypercubicTorus L 1) hT β
                (hypercubicSquares L 1) t (fun _ ↦ a₀) fun x ↦ m x - s)) 2 E₀
            (6 * L * Real.exp (-(L / 4)) * min h (2 * W - h)) ((1 - ε) * min h (2 * W - h)) ∧
          (E₀ ≤ quarkEnergy hT μ a₀ m β t Q - s * Q ∧ quarkEnergy hT μ a₀ m β t Q - s * Q ≤
            E₀ + 6 * L * Real.exp (-(L / 4)) * min h (2 * W - h)) ∧
          ∀ N₁ : ℕ, N₁ ≠ Q →
            numberSector (specialUnitaryHom (Fin N)) (hypercubicTorus L 1) m N₁ ≠ ⊥ →
            E₀ + (1 - ε) * min h (2 * W - h) ≤ quarkEnergy hT μ a₀ m β t N₁ - s * N₁ := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨κ, b, ev, o, hq⟩ := exists_quarkModel_specialUnitary hN μ hT
  obtain ⟨x₀, C₀, hx₀, hC₀, H⟩ := hq.exists_crystal hN hT hε
  refine ⟨x₀, C₀, hx₀, hC₀, ?_⟩
  intro L _ _ i hL hLε a₀ M θ τ m β t ha₀ hM hθ hm ht hτ htr hle
  obtain ⟨r, rfl⟩ := @exists_rankOrder_eq (Fin 1 → ZMod L) _ Fintype.decidablePiFintype i
  let _ := rankOrder r
  obtain ⟨μc, hμc, H₁⟩ := H hL hLε r β ha₀ hM hθ hm ht hτ htr hle
  refine ⟨μc, hμc, fun {s h W ε'} hh hW hlow hup hrep ↦ ?_⟩
  have hΔ : 0 < min (a₀ * fundamentalCasimir (Fin N)) M :=
    lt_min (mul_pos ha₀ fundamentalCasimir_pos) hM
  have hpos : 0 < min h (2 * W - h) := by
    have h1 : 0 < θ ^ 5 / min (a₀ * fundamentalCasimir (Fin N)) M ^ 4 := by positivity
    have h2 := pos_of_mul_pos_right (h1.trans_le hrep) hx₀.le
    exact lt_min (by linarith) (by linarith)
  obtain ⟨Ψ, E', E₀, hΨ, ⟨Q, hQ, hΨQ⟩, -⟩ := H₁ hh hW hlow hup hrep
  have hε1 : 0 < 1 - ε := lt_of_le_of_lt (by positivity) hLε
  exact ⟨hpos, E₀, Q, hQ, hq.hasLowEigenspace_torus hT μ r ha₀ (mul_pos hε1 hpos).le two_pos hΨQ
    hΨ⟩

end YangMills

end LGT

end
