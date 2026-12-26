/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ElectricDeconfinement
import LGTLean.Examples.ThermalDisorderTorus
import LGTLean.Models.YangMills.StaticCharges

/-!
# The deconfinement transition of the electric Hamiltonian of `SU(N)`

The pure `SU(N)` theory, `N ≥ 2`, on the torus `(ℤ/L)^d`, `d ≥ 2`, with the Hamiltonian
`H = a Σ_e E_e²`, `a > 0`, without a cutoff of the links and **without the magnetic term**. The free
energy of a static quark at `x` and an antiquark at `y` is `F(x, y) = -T log (Z_{xy} / Z)`. There
are `0 < s₀`, `0 < y₀` that depend on `N` and `d` only
(`LGT.YangMills.exists_electric_transition`):

* **confinement at low temperature**: for `a/T ≥ y₀` and every `L`,
  `|Z_{xy}| ≤ 4 N² 2^{-|x-y|} Z`, so `F` grows at least linearly, with the slope `T log 2`;
* **deconfinement at high temperature**: for `a/T ≤ s₀` and all large `L`, `4 ∣ L`,
  `Z_{xy} ≥ (N²/2) Z` for ALL vertices `x`, `y`, so `F ≤ -T log (N²/2)` at every distance.

So the behaviour of `F` at large distances changes between the temperatures `a/y₀` and `a/s₀`. That
there is one critical temperature, and the order of the transition, are not proved.

The centre of the group is what the low temperature phase needs. The electric Hamiltonian is the
Kogut–Susskind Hamiltonian at infinite coupling in units of the electric energy. There is no
statement on the theory with the magnetic term, or on the continuum limit.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.TransferMatrix

noncomputable section

namespace LGT

namespace YangMills

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c₀)
  (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

include hT hTh in
/-- **Linear confinement at low temperature for the electric Hamiltonian of `SU(N)`**, `N ≥ 2`, on
the torus `(ℤ/L)^d`: for every `0 < q ≤ 1` there is `y₀ > 0` such that for `β₀ a ≥ y₀` and every
  `L`,
`|Z_{xy}| ≤ 4 N² q^{|x-y|} Z`, with the distance `|x-y|` of the torus. -/
theorem exists_electric_confinement [Nontrivial n] (hc : 0 < c₀) (d : ℕ) {q : ℝ} (hq : 0 < q)
    (hq1 : q ≤ 1) :
    ∃ y₀ : ℝ, 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L] {P η : Type*} [Fintype P]
      {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
      {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
      IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
      0 < a → 0 < β₀ → y₀ ≤ β₀ * a →
        0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
          ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
        ∀ x y : Fin d → ZMod L, ‖staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y‖ ≤
          4 * (Fintype.card n : ℝ) ^ 2 * q ^ latticeDist y x *
            (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
              ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re := by
  obtain ⟨ω, z₀, hω, hz₀⟩ : ∃ (ω : ℂ) (z₀ : specialUnitaryGroup n ℂ), ω ≠ 1 ∧
      specialUnitaryHom n z₀ = ω • 1 := by
    obtain ⟨z₀, -, ω, h1, -, h2⟩ := exists_mem_center_specialUnitaryGroup n
    exact ⟨ω, z₀, h1, h2⟩
  obtain ⟨y₀, hy₀, h⟩ := exists_norm_staticPartition_electric_le hb hT hTh Subtype.val_injective hc
    hz₀ hω (2 * d) hq hq1
  refine ⟨y₀, hy₀, fun L _ P η _ plaq a β₀ ψ lam p z hth ha hβ₀ hs ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h (fun v ↦ by
    convert card_filter_incident_hypercubicTorus_le v using 4 <;> exact eq_comm)
    hth (fun _ ↦ ha) hβ₀ fun _ ↦ hs
  exact ⟨h1, fun x y ↦ h2 x y (latticeDist y) (latticeDist_self y) (latticeDist_link y)⟩

include hT hTh in
/-- **The deconfinement transition of the electric Hamiltonian of `SU(N)`.** Let `N ≥ 2`, `d ≥ 2`,
and `H = a Σ_e E_e²`, `a > 0`, on the torus `(ℤ/L)^d`, without a cutoff of the links. There are
`s₀, y₀ > 0` such that at the inverse temperature `β₀`

1. for `β₀ a ≥ y₀` and every `L`: `|Z_{xy}| ≤ 4 N² 2^{-|x-y|} Z` for all vertices;
2. for `β₀ a = s ≤ s₀` and all `L ≥ L₀(s)` with `4 ∣ L`: `Z_{xy} ≥ (N²/2) Z` for all vertices.

In both cases `Z > 0`. -/
theorem exists_electric_transition [Nontrivial n] (hc : 0 < c₀) {d : ℕ} (hd : 2 ≤ d) :
    ∃ s₀ y₀ : ℝ, 0 < s₀ ∧ 0 < y₀ ∧
      (∀ (L : ℕ) [NeZero L] {P η : Type*} [Fintype P]
        {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
        {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
        IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
        0 < a → 0 < β₀ → y₀ ≤ β₀ * a →
          0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
            ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
          ∀ x y : Fin d → ZMod L, ‖staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y‖ ≤
            4 * (Fintype.card n : ℝ) ^ 2 * (1 / 2) ^ latticeDist y x *
              (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
                ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re) ∧
      ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
        ∀ {P η : Type*} [Fintype P]
          {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
          {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
          IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
          0 < a → 0 < β₀ → β₀ * a = s → ∀ x y : Fin d → ZMod L,
            0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
              ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
            (Fintype.card n : ℝ) ^ 2 * (1 - 1 / 2) *
                (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
                  ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ≤
              (staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y).re := by
  obtain ⟨y₀, hy₀, h1⟩ := exists_electric_confinement hb hT hTh hc d (q := 1 / 2) (by norm_num)
    (by norm_num)
  obtain ⟨s₀, hs₀, h2⟩ := exists_electric_deconfinement hb hT hTh hd (ε := 1 / 2) (by norm_num)
  exact ⟨s₀, y₀, hs₀, hy₀, h1, h2⟩

end YangMills

end LGT
