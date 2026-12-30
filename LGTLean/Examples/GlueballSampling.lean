/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballContinuousEdge
import LGTLean.Reduction.PacketSampling

/-!
# Orthogonal time samples of a physical SU(N) glueball

Take a packet uniformly distributed in energy on a subinterval of the
continuum starting at the mass. Its time translates at step `2π / w`
are orthonormal, where `w` is the width. The width available at the
mass is bounded below explicitly at order `x² / a`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- At sufficiently small nonzero coupling with `N ≥ 4`, or sufficiently
small positive coupling with `N = 3`, a single normalized physical packet
realizes both orthogonal sampling and the sharp linear approximation rate
of `OneParticleBand.HasIntervalSamples`. The links are untruncated. -/
theorem exists_glueball_sampling {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → (N = 3 → 0 < x) → |x| ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
          (fundamentalCasimir (Fin N)) a (-(x : ℂ)) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
          (E : (Fin D → ℝ) → ℝ)
          (F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ)
          (B : hb.GlueballRepresentation Prod.fst Prod.snd hs |x| K g M),
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (orientedLower N D a x)
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          let m := E 0
          let u := E (fun _ ↦ Real.pi)
          0 < m ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ e ∈ Set.Icc m u, (e : ℂ) ∈ S) ∧
          0 < 2 * D * orientedLower N D a x ∧ 2 * D * orientedLower N D a x ≤ u - m ∧
          OneParticleBand.HasIntervalSamples (A := fun k : Fin D → ℝ ↦ M fun i ↦ k i)
            B F m u := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_continuous_edge hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, ?_⟩
  intro a x ha hx hx' hxa
  obtain ⟨hs, M, E, F, B, -, hF, h, hm, -, hl, hs₀, he, -⟩ := H ha hx hx' hxa
  refine ⟨hs, M, E, F, B, hF, h, hm, hl, hs₀, ?_, ?_, he.hasIntervalSamples hF⟩
  · have := h.lower_pos
    have : 0 < D := by omega
    positivity
  have hw : momentumWeight (fun _ : Fin D ↦ Real.pi) = 2 * D := by
    simp [momentumWeight, mul_comm]
    ring
  simpa only [hw, mul_comm (orientedLower N D a x)] using h.lower (fun _ ↦ Real.pi)

end LGT.YangMills
