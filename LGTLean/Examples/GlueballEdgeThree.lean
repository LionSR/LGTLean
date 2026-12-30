/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballEdge
import LGTLean.Examples.GlueballMassThree

/-!
# The integrated density of states at the SU(3) mass

The three-colour case of `exists_glueball_edge` has positive `x`
for a plaquette coefficient `-x`. We retain the original normalization.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The lower edge for SU(3).** For every dimension `D ≥ 2`
and small positive `x/a` with coefficient `-x` for each trace
and its conjugate, the integrated density of states in the
first band has the sharp power law at the physical mass.
One period cube has measure `(2π)^D` per level. -/
theorem exists_glueball_edge_three (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → 0 < x → x ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D
          (fundamentalCasimir (Fin 3)) a (-(x : ℂ)) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
          (E : (Fin D → ℝ) → ℝ)
          (F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (-(x : ℂ)) a x K g (blochConstant K D) M ∧
          (∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
            (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (m + 1) → ℝ)
            (Φ : (Fin D → ZMod L) × Directions D × Bool →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
              ((Fin D → ZMod L) × Directions D × Bool) ℂ),
            hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t (fun _ ↦ 1)) ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
            ‖z - ((4 * a * fundamentalCasimir (Fin 3) : ℝ) : ℂ)‖ ≤
              a * min (min 1 (fundamentalCasimir (Fin 3))) (g / 4)) ∧
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (x ^ 2 / a / (576 * neighbourConstantThree D))
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          let m := E 0
          let u := E (fun _ ↦ Real.pi)
          0 < m ∧ m < u ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ e ∈ Set.Icc m u, (e : ℂ) ∈ S) ∧
          (∀ k i, (F k i : ℂ) ∈ S) ∧
          (∀ z ∈ S, z = 0 ∨ (∃ k i, (F k i : ℂ) = z) ∨
            ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin 3) + g / 2) ≤ e) ∧
          (blochEnergyMeasure F).restrict (Set.Iio u) ≪ volume ∧
          0 < blochEdgeVolume E ∧
          Tendsto (fun r : ℝ ↦ (blochEnergyMeasure F).real (Set.Iic (m + r ^ 2)) / r ^ D)
            (𝓝[>] 0) (𝓝 (blochEdgeVolume E)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_edge (N := 3) le_rfl μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  have h := H ha hx.ne' (fun _ ↦ hx) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h
  exact h

end LGT.YangMills
