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
energy of a static quark at `x` and an antiquark at `y` is `F(x, y) = -T log (Z_{xy} / Z)`. Let
`c₀ > 0` be a lower bound of the nonzero electric energies `E²` of a link; the largest one is
`C_F = (N² - 1)/(2N)` (`LGT.RepFunctions.hasLinkGap_specialUnitary`). There are
`s₀, C > 0`, independent of `L`, `a` and `T` (`LGT.YangMills.exists_electric_transition`):

* **confinement at low temperature**: if `C e^{-a c₀/T} ≤ 1`, then for every `L`
  `|Z_{xy}| ≤ 4 N² (C e^{-a c₀/T})^{|x-y|} Z`. So, if `Z_{xy} > 0`,
  `F(x, y) ≥ (a c₀ - T log C) |x-y| - T log (4 N²)`, which grows linearly for `T < a c₀ / log C`
  (`LGT.YangMills.exists_le_staticFreeEnergy_electric`);
* **deconfinement at high temperature**: for `a/T ≤ s₀` and all large `L`, `4 ∣ L`,
  `Z_{xy} ≥ (N²/2) Z` for ALL vertices `x`, `y`, so `F ≤ -T log (N²/2)` at every distance
  (`LGT.YangMills.exists_staticFreeEnergy_electric_le`).

The Gibbs state exists at every temperature on every finite lattice
(`LGT.YangMills.isPureThermal_ketL2`), and `Z`, `Z_{xy}` do not depend on the eigenvectors.

That there is one critical temperature, and the order of the transition, are not proved. The
electric Hamiltonian is the Kogut–Susskind Hamiltonian at infinite coupling in units of the electric
energy. There is no statement on the theory with the magnetic term, or on the continuum limit.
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
the torus `(ℤ/L)^d`: there is `C > 0`, which depends on `N` and `d` only, such that for
`C e^{-β₀ a c₀} ≤ 1` and every `L`, `|Z_{xy}| ≤ 4 N² (C e^{-β₀ a c₀})^{|x-y|} Z`, with the distance
`|x-y|` of the torus. -/
theorem exists_electric_confinement [Nontrivial n] (hc : 0 < c₀) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] {P η : Type*} [Fintype P]
      {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
      {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
      IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
      0 < a → 0 < β₀ →
      C * Real.exp (-(β₀ * a * c₀)) ≤ 1 →
        0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
          ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
        ∀ x y : Fin d → ZMod L, ‖staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y‖ ≤
          4 * (Fintype.card n : ℝ) ^ 2 * (C * Real.exp (-(β₀ * a * c₀))) ^ latticeDist y x *
            (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
          ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re := by
  obtain ⟨z₀, -, ω, hω, -, hz₀⟩ := exists_mem_center_specialUnitaryGroup n
  obtain ⟨C, hC, h⟩ := exists_norm_staticPartition_electric_le hb hT hTh Subtype.val_injective hc
    hz₀ hω (2 * d)
  refine ⟨C, hC, fun L _ P η _ plaq a β₀ ψ lam p z hth ha hβ₀ hs ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h (fun v ↦ by
    convert card_filter_incident_hypercubicTorus_le v using 4 <;> exact eq_comm)
    hth (fun _ ↦ ha) hβ₀ (fun _ ↦ le_rfl) hs
  exact ⟨h1, fun x y ↦ h2 x y (latticeDist y) (latticeDist_self y) (latticeDist_link y)⟩

include hT hTh in
/-- **The free energy of static charges grows linearly at low temperature**, for the electric
Hamiltonian of `SU(N)`, `N ≥ 2`, on the torus `(ℤ/L)^d`: with a constant `C > 0` that depends on `N`
and `d` only, and `T = 1/β₀`, `C e^{-a c₀/T} ≤ 1`,

`F(x, y) ≥ (a c₀ - T log C) |x-y| - T log (4 N²)`

for all vertices with `Z_{xy} > 0`. -/
theorem exists_le_staticFreeEnergy_electric [Nontrivial n] (hc : 0 < c₀) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] {P η : Type*} [Fintype P]
      {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
      {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
      IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
      0 < a → 0 < β₀ →
      C * Real.exp (-(β₀ * a * c₀)) ≤ 1 → ∀ x y : Fin d → ZMod L,
        0 < (staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y).re →
          (a * c₀ - 1 / β₀ * Real.log C) * latticeDist y x -
              1 / β₀ * Real.log (4 * (Fintype.card n : ℝ) ^ 2) ≤
            staticFreeEnergy ν b (hypercubicTorus L d) β₀ ψ lam x y := by
  obtain ⟨C, hC, h⟩ := exists_electric_confinement hb hT hTh hc d
  refine ⟨C, hC, fun L _ P η _ plaq a β₀ ψ lam p z hth ha hβ₀ hs x y hxy ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h L hth ha hβ₀ hs
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  refine le_trans (le_of_eq ?_) (le_staticFreeEnergy_of_le (μ := ν) hβ₀
    (by positivity : 0 < 4 * (Fintype.card n : ℝ) ^ 2)
    (mul_pos hC (Real.exp_pos (-(β₀ * a * c₀)))) h1 hxy (h2 x y))
  rw [one_div (C * _), Real.log_inv, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

include hT hTh in
/-- **The deconfinement transition of the electric Hamiltonian of `SU(N)`.** Let `N ≥ 2`, `d ≥ 2`,
and `H = a Σ_e E_e²`, `a > 0`, on the torus `(ℤ/L)^d`, without a cutoff of the links, with the gap
`c₀` of the electric energy of a link. There are `s₀, C > 0` such that

1. the Gibbs state exists for every `L` and every inverse temperature `β₀ > 0`;
2. if `C e^{-β₀ a c₀} ≤ 1`, then for every `L`: `|Z_{xy}| ≤ 4 N² (C e^{-β₀ a c₀})^{|x-y|} Z` for all
   vertices;
3. if `β₀ a = s ≤ s₀`, then for all `L ≥ L₀(s)` with `4 ∣ L`: `Z_{xy} ≥ (N²/2) Z` for all vertices.

In both cases `Z > 0`. -/
theorem exists_electric_transition [Nontrivial n] (hc : 0 < c₀) {d : ℕ} (hd : 2 ≤ d) :
    ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 < C ∧
      (∀ (L : ℕ) [NeZero L] {P : Type*} [Fintype P]
        (plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x) {a β₀ : ℝ}, 0 < a →
        0 < β₀ → ∃ (ψ : ((Fin d → ZMod L) × Fin d → κ) → ConfigL2 ((Fin d → ZMod L) × Fin d) κ)
          (lam p : ((Fin d → ZMod L) × Fin d → κ) → ℝ) (z : ℝ),
          IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z) ∧
      (∀ (L : ℕ) [NeZero L] {P η : Type*} [Fintype P]
      {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
      {ψ : η → ConfigL2 ((Fin d → ZMod L) × Fin d) κ} {lam p : η → ℝ} {z : ℝ},
      IsPureThermal hb (hypercubicTorus L d) plaq (fun _ ↦ a) (fun _ ↦ 0) β₀ ψ lam p z →
      0 < a → 0 < β₀ →
        C * Real.exp (-(β₀ * a * c₀)) ≤ 1 →
          0 < (∫ g, loopPartition b (hypercubicTorus L d) β₀ ψ lam g
          ∂Measure.pi fun _ : Fin d → ZMod L ↦ ν).re ∧
          ∀ x y : Fin d → ZMod L, ‖staticPartition ν b (hypercubicTorus L d) β₀ ψ lam x y‖ ≤
            4 * (Fintype.card n : ℝ) ^ 2 * (C * Real.exp (-(β₀ * a * c₀))) ^ latticeDist y x *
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
  obtain ⟨C, hC, h1⟩ := exists_electric_confinement hb hT hTh hc d
  obtain ⟨s₀, hs₀, h2⟩ := exists_electric_deconfinement hb hT hTh hd (ε := 1 / 2) (by norm_num)
  exact ⟨s₀, C, hs₀, hC, fun L _ P _ plaq a β₀ ha hβ₀ ↦
    ⟨_, _, _, _, isPureThermal_ketL2 hT (fun _ ↦ ha) hβ₀⟩, h1, h2⟩

end YangMills

end LGT
