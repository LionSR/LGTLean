/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ElectricTransition
import LGTLean.Examples.GaugeInvariantEigenbasis
import LGTLean.Examples.MagneticDeconfinement
import LGTLean.Realization.HypercubicWindings

/-!
# Confinement and deconfinement on the gauge-invariant states of `SU(N)`

The two phases of `LGTLean/Examples/ElectricTransition.lean` in terms of the energies of the
gauge-invariant states. Let `H = a Σ_e E_e²` for `SU(N)` on the torus `(ℤ/L)^d`, `d ≥ 2`, without a
cutoff of the links. Let `ω'_i` be the energies of the gauge-invariant states and `ω_j` those of the
gauge-invariant states with a static quark at `x` and a static antiquark at `y ≠ x`. The free energy
of the charges is `F(x, y) = -T log (Σ_j e^{-ω_j / T} / Σ_i e^{-ω'_i / T})`.

**High temperature.** For every `ε > 0` there is `s₀ > 0` such that for `β₀ a ≤ s₀` and all
large `L` with `4 ∣ L`

`Σ_j e^{-β₀ ω_j} ≥ N² (1 - ε) Σ_i e^{-β₀ ω'_i}`

for ALL `x ≠ y` (`LGT.YangMills.exists_electric_deconfinement_gaugeInvariant`). So the free energy
of the two charges is at most `-T log (N² (1 - ε))` at every distance and in every volume.

**Low temperature.** Let `N ≥ 2` and let `c₀ > 0` be a lower bound of the nonzero electric energies
of a link. There is `C > 0` such that for `C e^{-a c₀ / T} ≤ 1`, every `L` and all `x ≠ y`

`F(x, y) ≥ (a c₀ - T log C) |x - y| - T log (4 N²)`

(`LGT.YangMills.exists_electric_confinement_gaugeInvariant`). The condition `Z_{xy} > 0` of
`LGT.YangMills.exists_le_staticFreeEnergy_electric` is not needed: it holds on the torus.

Both families of eigenvectors exist (`LGT.YangMills.IsLinkBasis.exists_isInvariantEigenbasis`), and
the statement does not depend on their choice, since it holds for all of them.

**Scope.** There is no magnetic term. Nothing is said on the temperatures between the two regimes or
on the continuum limit.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.QuantumDouble
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

variable {n : Type*} [Fintype n] [DecidableEq n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev
    o c₀) (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

include hb hT hTh in
/-- **Deconfinement at high temperature for the electric Hamiltonian of `SU(N)`, on the
gauge-invariant states.** Let `d ≥ 2`, `N ≥ 1` and `0 < ε < 1`. There is `s₀ > 0` such that for
`0 < s ≤ s₀` and all large `L` with `4 ∣ L` the following holds for `H = a Σ_e E_e²`, `a > 0`, on
the torus `(ℤ/L)^d` at the inverse temperature `β₀ = s / a`, without a cutoff of the links. Let
`ω₀ i` be the energies in an orthonormal basis of the gauge-invariant states, and `ω j` those with a
static quark at `x` and a static antiquark at `y ≠ x`. The two sums of `e^{-β₀ ω}` converge, the
first is positive, `Σ_j e^{-β₀ ω_j} ≥ N² (1 - ε) Σ_i e^{-β₀ ω₀_i}`, and the free energy of the
charges is at most `-T log (N² (1 - ε))`. -/
theorem exists_electric_deconfinement_gaugeInvariant [Nonempty n] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ s, 0 < s → s ≤ s₀ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {P J₀ J : Type*} [Fintype P]
        {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
        {x y : Fin d → ZMod L}
        {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {ω₀ : J₀ → ℝ} {ω : J → ℝ}, 0 < a → 0 < β₀ → β₀ * a = s → x ≠ y →
        IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
          (noMatter _ (specialUnitaryHom n)) ev plaq (fun _ ↦ a) (fun _ ↦ 0) φ₀ ω₀ →
        IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
          (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev plaq (fun _ ↦ a)
            (fun _ ↦ 0) φ ω →
        (Summable fun i ↦ Real.exp (-(β₀ * ω₀ i))) ∧ (Summable fun j ↦ Real.exp (-(β₀ * ω j))) ∧
          0 < ∑' i, Real.exp (-(β₀ * ω₀ i)) ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑' i, Real.exp (-(β₀ * ω₀ i)) ≤
            ∑' j, Real.exp (-(β₀ * ω j)) ∧
          -(1 / β₀) * Real.log ((∑' j, Real.exp (-(β₀ * ω j))) /
              ∑' i, Real.exp (-(β₀ * ω₀ i))) ≤
            -(1 / β₀) * Real.log ((Fintype.card n : ℝ) ^ 2 * (1 - ε)) := by
  obtain ⟨s₀, hs₀, h⟩ := exists_electric_deconfinement hb hT hTh hd hε
  refine ⟨s₀, hs₀, fun s hs hss ↦ ?_⟩
  obtain ⟨L₀, hL₀⟩ := h s hs hss
  refine ⟨L₀, fun L _ hL h4 P J₀ J _ plaq a β₀ x y φ₀ φ ω₀ ω ha hβ₀ hsa hxy hφ₀ hφ ↦ ?_⟩
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d) plaq
    (fun _ ↦ ha) (fun _ ↦ 0) hβ₀
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  obtain ⟨h1, h2⟩ := hL₀ L hL h4 hth ha hβ₀ hsa x y
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
  have := hφ.nonempty_quarkPair hb hxy l
  have h3 := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2
  have h5 := (pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)).2.2
  rw [← h3.tsum_eq] at h1 h2
  rw [← h5.tsum_eq] at h2
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  refine ⟨h3.summable, h5.summable, h1, h2, mul_le_mul_of_nonpos_left
    (Real.log_le_log (mul_pos (by positivity) (by linarith)) ((le_div_iff₀ h1).2 h2)) ?_⟩
  rw [neg_nonpos]
  positivity

include hb hT hTh in
/-- **Linear confinement at low temperature for the electric Hamiltonian of `SU(N)`, on the
gauge-invariant states**, `N ≥ 2`, on the torus `(ℤ/L)^d`, without a cutoff of the links. There is
`C > 0` such that for `H = a Σ_e E_e²`, `C e^{-β₀ a c₀} ≤ 1`, `T = 1/β₀`, every `L` and all `x ≠ y`,
the free energy of a static quark at `x` and a static antiquark at `y`, computed from the energies
`ω j` and `ω₀ i` of the gauge-invariant states with and without the charges, is at least
`(a c₀ - T log C) |x - y| - T log (4 N²)`. -/
theorem exists_electric_confinement_gaugeInvariant [Nontrivial n] (hc : 0 < c₀) (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) [NeZero L] {P J₀ J : Type*} [Fintype P]
        {plaq : P → Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x} {a β₀ : ℝ}
        {x y : Fin d → ZMod L}
        {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {ω₀ : J₀ → ℝ} {ω : J → ℝ}, 0 < a → 0 < β₀ → C * Real.exp (-(β₀ * a * c₀)) ≤ 1 → x ≠ y →
        IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
          (noMatter _ (specialUnitaryHom n)) ev plaq (fun _ ↦ a) (fun _ ↦ 0) φ₀ ω₀ →
        IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
          (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev plaq (fun _ ↦ a)
            (fun _ ↦ 0) φ ω →
        (a * c₀ - 1 / β₀ * Real.log C) * latticeDist y x -
            1 / β₀ * Real.log (4 * (Fintype.card n : ℝ) ^ 2) ≤
          -(1 / β₀) * Real.log ((∑' j, Real.exp (-(β₀ * ω j))) /
            ∑' i, Real.exp (-(β₀ * ω₀ i))) := by
  obtain ⟨C, hC, h⟩ := exists_le_staticFreeEnergy_electric hb hT hTh hc d
  refine ⟨C, hC, fun L _ P J₀ J _ plaq a β₀ x y φ₀ φ ω₀ ω ha hβ₀ hs hxy hφ₀ hφ ↦ ?_⟩
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d) plaq
    (fun _ ↦ ha) (fun _ ↦ 0) hβ₀
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  rw [← hth.staticFreeEnergy_eq hxy l hφ₀ hφ]
  exact h L hth ha hβ₀ hs x y (hth.staticPartition_pos hT hc (fun _ ↦ ha) hxy l).1

end YangMills

end LGT

end
