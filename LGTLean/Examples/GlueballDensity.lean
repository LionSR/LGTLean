/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSlopes
import LGTLean.Reduction.BlochMeasure

/-!
# A lower bound for the glueball density of states

One ordered level in the untruncated SU(N) first band contributes
at least a fixed positive multiple of Lebesgue measure on an
interval in the rescaled energy `(E - E(0)) / (x²/a)`. We use
momentum volume without the factor `(2π)^(-D)`. The proof uses
a rise in the trace and the uniform speed bound. It leaves open
whether the remaining measure has a singular part.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- The rise between opposite corners and the speed bound give
a lower bound on the measure contributed by one ordered level. -/
theorem HasGlueballMotion.exists_density {N D : ℕ} {a x K V : ℝ}
    {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
    {F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ}
    (h : HasGlueballMotion N a x K M) (hN : 3 ≤ N) (hD : 2 ≤ D)
    (ha : 0 < a) (hx : x ≠ 0) (hV : 0 < V)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hl : ∀ k k' i, |F k i - F k' i| ≤ V * (x ^ 2 / a) * dist k k') :
    ∃ i, ENNReal.ofReal (oppositeExchange N / V) ^ (D - 1) •
      volume.restrict (Set.Icc (F 0 i + oppositeExchange N * (x ^ 2 / a))
        (F 0 i + 3 * (oppositeExchange N * (x ^ 2 / a)))) ≤
        ENNReal.ofReal (V * (x ^ 2 / a)) • blochLevelMeasure (fun k ↦ F k i) := by
  have : NeZero D := ⟨by omega⟩
  have ho : 0 < oppositeExchange N :=
    (parallelExchange_pos hN).trans (parallelExchange_lt_oppositeExchange hN)
  have hr : 0 < x ^ 2 / a := div_pos (sq_pos_of_ne_zero hx) ha
  obtain ⟨i, hi⟩ := h.exists_rise hD hF
  refine ⟨i, ?_⟩
  have hu := le_blochLevelMeasure (F := fun k ↦ F k i) (mul_pos hV hr) (mul_pos ho hr)
    (fun p q ↦ hl p q i) (by rwa [← mul_assoc])
  rwa [mul_div_mul_right _ _ hr.ne'] at hu

/-- **A uniform contribution to the density of states of the first
glueball band.** Let `N ≥ 3` and `D ≥ 2`. At every sufficiently
small nonzero real magnetic coefficient, one of the ordered
physical energies satisfies the measure inequality below. The same
index works for every Borel set. The bounds on the interval and
the measure are independent of coupling in rescaled energy. -/
theorem exists_glueball_density {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K V g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < V ∧ 0 < g ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
               (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2))
            (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
            (F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ),
            hb.HasGlueballMotionOnTori D a x K g ∧
            hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g (blochConstant K D) M ∧
            HasGlueballMotion N a x K M ∧
            (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun ν ↦ k ν), z.im = 0 ∧
              ‖z - ((4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ)‖ ≤
                a * min (min 1 (fundamentalCasimir (Fin N))) (g / 4)) ∧
            IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
            (∀ k i, (F k i : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
            (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
              z = 0 ∨ (∃ k i, (F k i : ℂ) = z) ∨
                ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin N) + g / 2) ≤ e) ∧
            (∀ k k' i, |F k i - F k' i| ≤ V * (x ^ 2 / a) * dist k k') ∧
            ∃ i, ENNReal.ofReal (oppositeExchange N / V) ^ (D - 1) •
              volume.restrict (Set.Icc (F 0 i + oppositeExchange N * (x ^ 2 / a))
                (F 0 i + 3 * (oppositeExchange N * (x ^ 2 / a)))) ≤
                ENNReal.ofReal (V * (x ^ 2 / a)) • blochLevelMeasure (fun k ↦ F k i) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, hV, hg, H⟩ :=
    exists_glueball_speeds hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, hV, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨hs, M, F, ht, hM, hm, hbnd, hF, hspec, hout, hl, _⟩ := H ha hx hxa
  exact ⟨hs, M, F, ht, hM, hm, hbnd, hF, hspec, hout, hl,
    hm.exists_density hN hD ha hx hV hF hl⟩

end LGT.YangMills
