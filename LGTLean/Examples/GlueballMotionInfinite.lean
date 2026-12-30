/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMotion
import LGTLean.Models.YangMills.GlueballIsolated
import LGTLean.Models.YangMills.GlueballTraceLimit

/-!
# Momentum dependence in infinite volume

For the dispersion problem of `mission.yaml`, take `N ≥ 3`, `D ≥ 2` and a
uniform real magnetic coefficient of either sign. The trace expansion,
including the quadratic zero of the error, passes to the limit along
reciprocal lattices. The resulting matrices describe the energy spectrum
of the gauge-invariant infinite lattice through the first band.

The assertion about the infinite-volume Hamiltonian concerns its energy
spectrum. No claim about its spectral multiplicities is made.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Limit

variable {N D : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ]
    {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))}
    {ι : Type*} {d : ι → Type*}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))} {C : ι → ℝ}
    {o : Σ J, d J × d J}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))}
    {a x K g K' : ℝ} {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}

/-- **The same dispersion estimate holds in infinite volume.** -/
theorem IsLinkBasis.HasGlueballMotionOnTori.limit
    (h : hb.HasGlueballMotionOnTori D a x K g)
    (hM : hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g K' M) :
    HasGlueballMotion N a x K M := by
  choose m Ψ E Φ t hm ht htr _ using fun i : ℕ ↦ h (i + 5) (by omega)
  have he (k : Fin D → ℝ) :
      |(M (fun ν ↦ k ν)).trace.re - (M 0).trace.re -
          glueballTraceCoefficient N D * (x ^ 2 / a) * momentumWeight k| ≤
        glueballTraceError D * K * (|x| ^ 3 / a ^ 2) * momentumWeight k ∧
      glueballTraceCoefficient N D / 2 * (x ^ 2 / a) * momentumWeight k ≤
        (M (fun ν ↦ k ν)).trace.re - (M 0).trace.re := by
    obtain ⟨k', -, hk, hl⟩ := hM.exists_tendsto_trace_sub
      (tendsto_add_atTop_nat 5) (fun i ↦ by omega) ht k
    have hw := (continuous_momentumWeight.tendsto k).comp hk
    exact ⟨le_of_tendsto_of_tendsto' (hl.sub (tendsto_const_nhds.mul hw)).abs
      (tendsto_const_nhds.mul hw) (fun i ↦ (htr i).expansion (k' i)),
      le_of_tendsto_of_tendsto' (tendsto_const_nhds.mul hw) hl (fun i ↦ (htr i).lower (k' i))⟩
  exact ⟨fun k ↦ (he k).1, (htr 0).pos, fun k ↦ (he k).2⟩

end Limit

/-- **Dispersion of the first band in infinite volume for SU(N).**
The same constants work on every torus and on the infinite lattice.
The trace is strictly larger than its value at rest whenever a component
of the momentum is nonzero modulo `2π`. The roots at real momentum are
real, belong to the physical energy spectrum, and exhaust it between
zero and `a (4 C_F + g/2)`. -/
theorem exists_glueball_motion_infinite {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          hb.HasGlueballMotionOnTori D a x K g ∧
          ∃ M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ,
            hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g (blochConstant K D) M ∧
            HasGlueballMotion N a x K M ∧
            (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun ν ↦ k ν), z.im = 0 ∧
              ‖z - ((4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ)‖ ≤
                a * min (min 1 (fundamentalCasimir (Fin N))) (g / 4)) ∧
            ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
                (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2),
              (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun ν ↦ k ν),
                z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
              ∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
                z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun ν ↦ k ν)) ∨
                  ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin N) + g / 2) ≤ e := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_motion hN μ R hT hD
  obtain ⟨x₁, hx₁, Hx⟩ := exists_infinite_spectrum_of_bands (hb := hb)
    (Q := Directions D × Bool) (dir := Prod.fst) (ori := Prod.snd)
    hR hT fundamentalCasimir_pos hK hg
  refine ⟨b, C, o, hb, hR, min x₀ x₁, K, g, lt_min hx₀ hx₁, hK, hg, ?_⟩
  intro a x ha hx hxa
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxa
  have ht := H ha hx hxa.1
  obtain ⟨M, hM, hbound, hs, hspec, hout⟩ := Hx (β := (x : ℂ)) ha (abs_pos.2 hx) hxa.2
    (by simp) fun L _ hL ↦ by
      obtain ⟨m, Ψ, E, Φ, t, -, h, -, -⟩ := ht L hL
      exact ⟨m, Ψ, E, Φ, t, _, h⟩
  exact ⟨ht, M, hM, ht.limit hM, hbound, hs, hspec, hout⟩

end LGT.YangMills
