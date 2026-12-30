/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMeasureClass
import LGTLean.Reduction.BlochReturn

/-!
# Incomplete return in the first SU(N) glueball band

Use the Bloch density of states of the infinite-volume band.
In units of one momentum cube the initial trace is `D(D-1)`.
The limit superior of its modulus at late times is a strictly
smaller integer. This holds for untruncated links at either
sign of a small nonzero magnetic coefficient.

The result concerns the sum over the internal states of a
Bloch cell. It neither rules out every flat energy nor identifies
the spectral measure of a particular local Wilson loop.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- Some ordered energy moves, so the common multiplicities
cannot account for all the oriented square states. -/
theorem HasGlueballMotion.flatCount_lt {N D : ℕ} {a x K : ℝ}
    {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
    {F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ}
    (h : HasGlueballMotion N a x K M) (hN : 3 ≤ N) (hD : 2 ≤ D)
    (ha : 0 < a) (hx : x ≠ 0)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F) :
    hF.flatCount < D * (D - 1) := by
  have ho : 0 < oppositeExchange N :=
    (parallelExchange_pos hN).trans (parallelExchange_lt_oppositeExchange hN)
  obtain ⟨i, hi⟩ := h.exists_rise hD hF
  rw [← card_oriented_directions]
  exact hF.flatCount_lt_of_lt (i := i)
    (sub_pos.mp (lt_of_lt_of_le (by positivity) hi))

/-- **The recurring part of the glueball trace.** The limit superior
is the total weight of the flat energies, in integer units of
`(2π)^D`. It is smaller than the initial trace by at least one such
unit. The trace tends to zero exactly when there are no flat energies. -/
theorem exists_glueball_return {N : ℕ} (hN : 3 ≤ N)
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
            (F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ),
            hb.HasGlueballMotionOnTori D a x K g ∧
            hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g (blochConstant K D) M ∧
            HasGlueballMotion N a x K M ∧
            let A := fun k : Fin D → ℝ ↦ M fun i ↦ k i
            let S := {e : ℝ | (e : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
              0 < e ∧ e < a * (4 * fundamentalCasimir (Fin N) + g / 2)}
            blochEnergies A = S ∧ ∃ hF : IsOrderedBlochSpectrum A F,
              hF.flatCount < D * (D - 1) ∧
              (blochEnergyMeasure F).real Set.univ = ↑(D * (D - 1)) * (2 * Real.pi) ^ D ∧
              limsup (fun t ↦ ‖charFun (blochEnergyMeasure F) t‖) atTop =
                hF.flatCount * (2 * Real.pi) ^ D ∧
              (Tendsto (charFun (blochEnergyMeasure F)) atTop (𝓝 0) ↔ flatEnergies A = ∅) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, -, hg, H⟩ :=
    exists_glueball_measure_class hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨hs, M, F, ht, hM, hm, -, hF, hs₀, -⟩ := H ha hx hxa
  refine ⟨hs, M, F, ht, hM, hm, hs₀, hF, hm.flatCount_lt hN hD ha hx hF, ?_,
    hF.limsup_norm_bloch_return hM.differentiableOn,
    hF.tendsto_charFun_iff hM.differentiableOn⟩
  rw [hF.blochEnergyMeasure_real_univ, card_oriented_directions]

end LGT.YangMills
