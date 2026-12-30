/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCompleteness
import LGTLean.Examples.GlueballReturn
import LGTLean.Reduction.PacketLaws

/-!
# Energy measurements and return in the first SU(N) glueball band

Here the states are vectors of the untruncated infinite-volume theory.
The density of states characterizes all possible energy distributions
of a single normalized packet. Its common flat energies account for
the entire point spectrum in the isolation window. The sum of the
recurring amplitudes in an orthonormal cell misses at least one unit.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **One-glueball packets for either sign of the magnetic coefficient.**
For `N ≥ 3` and `D ≥ 2` the state distributions are exactly the probability
measures absolutely continuous with respect to Lebesgue measure on the
physical band together with atoms at the common flat energies.
For each packet only its mass on these atoms can recur. -/
theorem exists_glueball_packet_laws {N : ℕ} (hN : 3 ≤ N)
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
          ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
               (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2))
            (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
            (F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ)
            (B : hb.GlueballRepresentation Prod.fst Prod.snd hs |x| K g M),
            hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g (blochConstant K D) M ∧
            (∀ z X, B.translation z (hb.localVacuumVector hs X) =
              hb.localVacuumVector hs (localShift z X)) ∧
            let A := fun k : Fin D → ℝ ↦ M fun i ↦ k i
            let Z := flatEnergies A
            let S := {e : ℝ | (e : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
              0 < e ∧ e < a * (4 * fundamentalCasimir (Fin N) + g / 2)}
            ∃ hF : IsOrderedBlochSpectrum A F,
              blochEnergies A = S ∧ Z.Finite ∧
              (∀ s : Set ℝ, MeasurableSet s → (blochEnergyMeasure F s = 0 ↔
                volume (s ∩ S) = 0 ∧ Disjoint s Z)) ∧
              OneParticleBand.HasPacketLaws (B := M) B hF
                (hb.preserves_gaugeInvariantSector hT hs) ∧ hF.flatCount < D * (D - 1) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, -, hg, H⟩ :=
    exists_glueball_measure_class hN μ R hT hD
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨y, hy, Hy⟩ := exists_coupling_bound N D (Fintype.card (Directions D × Bool))
    hc hK (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1)) hg
    (le_max_right 1 (blochConstant K D))
  refine ⟨b, C, o, hb, hR, min x₀ y, K, g, lt_min hx₀ hy, hK, hg, ?_⟩
  intro a x ha hx hxa
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxa
  obtain ⟨hs, M, F, ht, hM, hm, -, hF, hs₀, hz, hν, -⟩ := H ha hx hxa.1
  obtain ⟨-, hsm, hgap, -, hd⟩ := Hy (β := (x : ℂ)) ha (abs_pos.mpr hx) hxa.2 (by simp)
  choose m Ψ E Φ t _ h _ _ using fun i : ℕ ↦ ht (i + 5) (by omega)
  obtain ⟨B, htr⟩ := hM.exists_glueballRepresentation hR hT (tendsto_add_atTop_nat 5)
    (fun i ↦ by omega) h hs hg hK.le (abs_nonneg x) hsm hgap hd
  exact ⟨hs, M, F, B, hM, htr, hF, hs₀, hz, hν,
    OneParticleBand.hasPacketLaws (B := M) B hF hM.differentiableOn
      (hb.preserves_gaugeInvariantSector hT hs),
    hm.flatCount_lt hN hD ha hx hF⟩

end LGT.YangMills
