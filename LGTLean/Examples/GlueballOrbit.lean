/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballPackets
import LGTLean.Reduction.PacketOrbit

/-!
# Linear growth of the approximation dimension in a glueball cell

Use the orthonormal cell packets of the first infinite-volume band.
The norm error is uniform over the observation interval. The subspace
can lie in the entire vacuum Hilbert space. The statement concerns the
orthonormal Bloch coordinates and makes no identification of these
packets with individual Wilson loops.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **Cost of the first glueball cell.** At either sign of a sufficiently
small nonzero magnetic coefficient, at least one normalized cell packet
requires dimension growing linearly in time for each positive squared error
below `1 / (D (D - 1))`. More precisely, the common flat multiplicity
bounds how many cell packets could escape the stated positive rates. -/
theorem exists_glueball_cell_rates {N : ℕ} (hN : 3 ≤ N)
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
            ∃ hF : IsOrderedBlochSpectrum A F, hF.flatCount < D * (D - 1) ∧
              ∃ J : Finset (Directions D × Bool), D * (D - 1) - hF.flatCount ≤ J.card ∧
                ∀ q ∈ J, ∀ ε : ℝ, 0 < ε → ε ^ 2 * (hF.flatCount + 1 : ℝ) < 1 →
                  ∃ v : ℝ, 0 < v ∧ Tendsto (fun t : ℝ ↦
                    ((hb.vacuumFlow hs).orbitDimension
                      (OneParticleBand.cellPacket (A := A) B q).val t ε : ℝ) / t)
                    atTop (𝓝 v) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_packet_laws hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, ?_⟩
  intro a x ha hx hxa
  obtain ⟨hs, M, F, B, hM, htr, hF, -, -, -, -, hk⟩ := H ha hx hxa
  refine ⟨hs, M, F, B, hM, htr, hF, hk, ?_⟩
  simpa only [card_oriented_directions] using
    OneParticleBand.exists_cellPackets_positive_rate (B := M) B hF hM.differentiableOn

end LGT.YangMills
