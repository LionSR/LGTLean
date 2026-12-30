/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDensity
import LGTLean.Reduction.BlochNullSets

/-!
# The measure class of the SU(N) glueball density of states

At small nonzero real magnetic coefficient, remove the vacuum
and cut the physical spectrum just above the first band. The
Bloch density of states has exactly the null sets of Lebesgue
measure on this part of the spectrum augmented by atoms at
the flat energies. Their weights are integral multiples of
`(2π)^D`. We retain the untruncated links.

The physical spectrum here is the spectrum of the infinite
gauge-invariant generator as a set. No assertion about a
spectral measure of an individual state is needed.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The measure class of the first band.** For `N ≥ 3` and
`D ≥ 2`, the nonzero spectrum below the indicated cutoff is
exactly the union of the Bloch energies. The density of states
on it is equivalent to Lebesgue measure plus atoms at the
energies present at every momentum. At least one ordered level
has the quantitative lower bound of `exists_glueball_density`. -/
theorem exists_glueball_measure_class {N : ℕ} (hN : 3 ≤ N)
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
            let A := fun k : Fin D → ℝ ↦ M fun i ↦ k i
            let S := {e : ℝ | (e : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
              0 < e ∧ e < a * (4 * fundamentalCasimir (Fin N) + g / 2)}
            blochEnergies A = S ∧ (flatEnergies A).Finite ∧
            (∀ s : Set ℝ, MeasurableSet s → (blochEnergyMeasure F s = 0 ↔
              volume (s ∩ S) = 0 ∧ Disjoint s (flatEnergies A))) ∧
            (∀ z : ℝ, blochEnergyMeasure F {z} =
              ↑(sInf (Set.range (fun q ↦ Polynomial.rootMultiplicity (z : ℂ)
                (A q).charpoly)) : ℕ) * ENNReal.ofReal (2 * Real.pi) ^ D) ∧
            ∃ i, ENNReal.ofReal (oppositeExchange N / V) ^ (D - 1) •
              volume.restrict (Set.Icc (F 0 i + oppositeExchange N * (x ^ 2 / a))
                (F 0 i + 3 * (oppositeExchange N * (x ^ 2 / a)))) ≤
                ENNReal.ofReal (V * (x ^ 2 / a)) • blochLevelMeasure (fun k ↦ F k i) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, hV, hg, H⟩ :=
    exists_glueball_density hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, hV, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨hs, M, F, ht, hM, hm, hbnd, hF, hspec, hout, hl, hd⟩ := H ha hx hxa
  refine ⟨hs, M, F, ht, hM, hm, hbnd, hF, ?_⟩
  let c := fundamentalCasimir (Fin N)
  let A := fun k : Fin D → ℝ ↦ M fun i ↦ k i
  let S := {e : ℝ | (e : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
    0 < e ∧ e < a * (4 * c + g / 2)}
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hc : 0 < c := fundamentalCasimir_pos
  have he : blochEnergies A = S := by
    ext e
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨i, hi⟩ := (hF.mem_iff k e).1 hk
      have hb₀ := (hbnd k e hk).2
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hb₀
      have h₁ := mul_le_mul_of_nonneg_left
        ((min_le_left (min 1 c) (g / 4)).trans (min_le_right _ _)) ha.le
      have h₂ := mul_le_mul_of_nonneg_left (min_le_right (min 1 c) (g / 4)) ha.le
      change -(a * min (min 1 c) (g / 4)) ≤ e - 4 * a * c ∧
        e - 4 * a * c ≤ a * min (min 1 c) (g / 4) at hb₀
      refine ⟨hi ▸ hspec k i, ?_, ?_⟩
      · linarith only [hb₀.1, h₁, mul_pos ha hc]
      · linarith only [hb₀.2, h₂, mul_pos ha hg]
    · rintro ⟨he, h₁, h₂⟩
      rcases hout _ he with h | ⟨k, i, hi⟩ | ⟨u, hu, hlu⟩
      · exact (h₁.ne' (Complex.ofReal_eq_zero.1 h)).elim
      · exact ⟨k, (hF.mem_iff _ _).2 ⟨i, hi⟩⟩
      · obtain rfl := Complex.ofReal_injective hu
        exact (h₂.not_ge hlu).elim
  refine ⟨he, hF.finite_flatEnergies, fun s hs ↦ ?_,
    hF.blochEnergyMeasure_singleton hM.differentiableOn, hd⟩
  change blochEnergyMeasure F s = 0 ↔ volume (s ∩ S) = 0 ∧ Disjoint s (flatEnergies A)
  rw [← he]
  exact hF.blochEnergyMeasure_eq_zero_iff hM.differentiableOn hM.periodic
    (H := ⟨V * (x ^ 2 / a), by positivity⟩) (fun i ↦ lipschitzWith_iff_dist_le_mul.2
      fun k k' ↦ by rw [Real.dist_eq]; exact hl k k' i) hs

end LGT.YangMills
