/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeInvariantEigenbasis
import LGTLean.Examples.MagneticDeconfinement
import LGTLean.Realization.HypercubicWindings

/-!
# Deconfinement for the Kogut–Susskind Hamiltonian of `SU(N)`, on the gauge-invariant states

The theorem of `LGTLean/Examples/MagneticDeconfinement.lean` in terms of energies. Let

`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β ≤ 0`,

for `SU(N)` on the torus `(ℤ/L)^d`, `d ≥ 2`, without a cutoff of the links. Let `ω'_i` be the
energies of the gauge-invariant states and `ω_j` those of the gauge-invariant states with a static
quark at `x` and a static antiquark at `y ≠ x`. For every `ε > 0` there is a temperature
`T₀(a, β)` such that for every `T ≥ T₀` and all large `L` with `4 ∣ L`

`Σ_j e^{-ω_j / T} ≥ N² (1 - ε) Σ_i e^{-ω'_i / T}`

for ALL `x ≠ y` (`LGT.YangMills.exists_magnetic_deconfinement_gaugeInvariant`). So the free energy
of the two charges, `F(x, y) = -T log (Σ_j e^{-ω_j / T} / Σ_i e^{-ω'_i / T})`, is at most
`-T log (N² (1 - ε))` at every distance and in every volume. Both families of eigenvectors exist
(`LGT.YangMills.IsLinkBasis.exists_isInvariantEigenbasis`), and the statement holds for all of them.

**Scope.** The temperature is high in units of the lattice couplings, and `L₀` depends on `T`.
Nothing is said on low temperatures with the magnetic term, or on the continuum limit.
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions LGT.QuantumDouble
open scoped lp

noncomputable section

namespace LGT

namespace YangMills

variable {n : Type*} [Fintype n] [LinearOrder n]
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  {ν : Measure (specialUnitaryGroup n ℂ)} [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)}
  {κ : Type*} {b : Module.Basis κ ℂ (Space (specialUnitaryHom n))} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  (hb : IsLinkBasis ν continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev
    o c₀) (hc₀ : 0 ≤ c₀) (hT : IsColourBasis T) (hTh : ∀ i, (T i).val.IsHermitian)

include hb hc₀ hT hTh in
/-- **Deconfinement at high temperature for the Kogut–Susskind Hamiltonian of `SU(N)`, on the
gauge-invariant states.** Let `d ≥ 2`, `N ≥ 1`, `0 < ε < 1`, `a > 0` and `β ≤ 0`, of any size. There
is `T₀ > 0` such that for every `τ ≥ T₀` and all large `L` with `4 ∣ L` the following holds for
`H = a Σ_e E_e² + β Σ_p (tr U_p + h.c.)` on the torus `(ℤ/L)^d` at the temperature `τ`, without a
cutoff of the links. Let `ω₀ i` be the energies in an orthonormal basis of the gauge-invariant
states, and `ω j` those with a static quark at `x` and a static antiquark at `y ≠ x`. The two sums
of `e^{-ω/τ}` converge, the first is positive, `Σ_j e^{-ω_j/τ} ≥ N² (1 - ε) Σ_i e^{-ω₀_i/τ}`, and
the free energy of the charges is at most `-τ log (N² (1 - ε))`. -/
theorem exists_magnetic_deconfinement_gaugeInvariant [Nonempty n] {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) {a β : ℝ} (ha : 0 < a) (hβ : β ≤ 0) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ τ, T₀ ≤ τ → ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L → 4 ∣ L →
      ∀ {J₀ J : Type*} {x y : Fin d → ZMod L}
        {φ₀ : J₀ → ℓ²(((Fin d → ZMod L) → Unit) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × ((Fin d → ZMod L) × Fin d → κ), ℂ)}
        {ω₀ : J₀ → ℝ} {ω : J → ℝ}, x ≠ y →
        IsInvariantEigenbasis (noMatterBasis _) b (hypercubicTorus L d)
          (noMatter _ (specialUnitaryHom n)) ev (hypercubicSquares L d) (fun _ ↦ a)
            (fun _ ↦ (β : ℂ)) φ₀ ω₀ →
        IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b
          (hypercubicTorus L d) (quarkPair (specialUnitaryHom n) x y) ev (hypercubicSquares L d)
            (fun _ ↦ a) (fun _ ↦ (β : ℂ)) φ ω →
        (Summable fun i ↦ Real.exp (-(τ⁻¹ * ω₀ i))) ∧ (Summable fun j ↦ Real.exp (-(τ⁻¹ * ω j))) ∧
          0 < ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ∧
          (Fintype.card n : ℝ) ^ 2 * (1 - ε) * ∑' i, Real.exp (-(τ⁻¹ * ω₀ i)) ≤
            ∑' j, Real.exp (-(τ⁻¹ * ω j)) ∧
          -τ * Real.log ((∑' j, Real.exp (-(τ⁻¹ * ω j))) / ∑' i, Real.exp (-(τ⁻¹ * ω₀ i))) ≤
            -τ * Real.log ((Fintype.card n : ℝ) ^ 2 * (1 - ε)) := by
  obtain ⟨T₀, hT₀, h⟩ := exists_deconfinement_temperature hb hc₀ hT hTh hd hε ha hβ
  refine ⟨T₀, hT₀, fun τ hτ ↦ ?_⟩
  have hτ0 : 0 < τ := hT₀.trans_le hτ
  obtain ⟨L₀, hL₀⟩ := h τ hτ
  refine ⟨L₀, fun L _ hL h4 J₀ J x y φ₀ φ ω₀ ω hxy hφ₀ hφ ↦ ?_⟩
  obtain ⟨η, ψ, lam, p, z, hth⟩ := hb.exists_isPureThermal hT (hypercubicTorus L d)
    (hypercubicSquares L d) (fun _ ↦ ha) (fun _ ↦ (β : ℂ)) (inv_pos.2 hτ0)
  obtain ⟨l⟩ := hypercubicTorus_connected (L := L) x y
  obtain ⟨h1, h2⟩ := hL₀ L hL h4 hth x y
  have := hφ₀.nonempty hb pureVacuum_ne_zero (pureVacuum_mem_physical _)
  have := hφ.nonempty_quarkPair hb hxy l
  have h3 := (pos_of_hasSum_exp (hth.hasSum_exp_gaugeInvariant hφ₀)).2.2
  have h5 := (pos_of_hasSum_exp (hth.hasSum_exp_quarkPair hxy hφ)).2.2
  rw [← h3.tsum_eq] at h1 h2
  rw [← h5.tsum_eq] at h2
  have hN : (0 : ℝ) < Fintype.card n := Nat.cast_pos.2 Fintype.card_pos
  exact ⟨h3.summable, h5.summable, h1, h2, mul_le_mul_of_nonpos_left
    (Real.log_le_log (mul_pos (by positivity) (by linarith)) ((le_div_iff₀ h1).2 h2))
    (by linarith)⟩

end YangMills

end LGT

end
