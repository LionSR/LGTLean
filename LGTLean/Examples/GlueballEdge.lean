/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMassOriented
import LGTLean.Reduction.BlochEdgeMeasure

/-!
# The integrated density of states at the SU(N) mass

In the strong coupling interval, the lowest Bloch energy at
zero momentum is the physical mass. The first band has a
positive interval of absolutely continuous density of states
starting there. The leading weight up to excess energy `r²`
is `r^D` times a positive volume determined by the curvature.

The measure counts the first band in momentum space. This
statement does not identify the spectral measures of individual
vectors in the infinite volume Hilbert space.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The lower edge for SU(N).** For every dimension `D ≥ 2`
and small nonzero `|x|/a` with `x > 0` when `N = 3`, take the
coefficient `-x` on each trace and its conjugate.
The integrated density of states in the
first band has the sharp power law at the physical mass.
One period cube has measure `(2π)^D` per level. -/
theorem exists_glueball_edge {N : ℕ} (hN : 3 ≤ N)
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
          (F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (-(x : ℂ)) a |x| K g (blochConstant K D) M ∧
          (∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
            (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (m + 1) → ℝ)
            (Φ : (Fin D → ZMod L) × Directions D × Bool →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
              ((Fin D → ZMod L) × Directions D × Bool) ℂ),
            hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1)) ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
            ‖z - ((4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ)‖ ≤
              a * min (min 1 (fundamentalCasimir (Fin N))) (g / 4)) ∧
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (orientedLower N D a x)
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          let m := E 0
          let u := E (fun _ ↦ Real.pi)
          0 < m ∧ m < u ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ e ∈ Set.Icc m u, (e : ℂ) ∈ S) ∧
          (∀ k i, (F k i : ℂ) ∈ S) ∧
          (∀ z ∈ S, z = 0 ∨ (∃ k i, (F k i : ℂ) = z) ∨
            ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin N) + g / 2) ≤ e) ∧
          (blochEnergyMeasure F).restrict (Set.Iio u) ≪ volume ∧
          0 < blochEdgeVolume E ∧
          Tendsto (fun r : ℝ ↦ (blochEnergyMeasure F).real (Set.Iic (m + r ^ 2)) / r ^ D)
            (𝓝[>] 0) (𝓝 (blochEdgeVolume E)) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, o, hb, hR, x₀, B, K, g, hx₀, -, hK, hg, H⟩ :=
    exists_oriented_mass_at_rest hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hx' hxa ↦ ?_⟩
  obtain ⟨hs, r, _, M, E, hM, ht, h, h₀, hspec, hbd, hout, hr, -, hleast, -⟩ := H ha hx hx' hxa
  let c := fundamentalCasimir (Fin N)
  let R₀ := a * min (min 1 c) (g / 4)
  have he (k : Fin D → ℝ) (z : ℂ) (hz : z ∈ spectrum ℂ (M fun i ↦ k i)) :
      z.re ∈ Set.Icc (4 * a * c - R₀) (4 * a * c + R₀) := by
    have hu := (Complex.abs_re_le_norm _).trans (hbd k z hz).2
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hu
    exact ⟨by linarith only [hu.1], by linarith only [hu.2]⟩
  obtain ⟨F, hF⟩ := exists_orderedBlochSpectrum hM.continuous (hM.exists_isHermitian
    (fun L _ hL ↦ by
      obtain ⟨m, Ψ, E', Φ, t, h'⟩ := ht L hL
      exact ⟨m, Ψ, E', Φ, t, _, h'⟩)) he
  have : Nonempty (Fin D) := Fin.pos_iff_nonempty.1 (by omega)
  subst r
  refine ⟨hs, M, E, F, hM, ht, hbd, hF, h, hr, h.nonconstant, hleast, ?_, ?_, ?_,
    h.blochEnergyMeasure_absolutelyContinuous hF hM.differentiableOn _,
    h.blochEdgeVolume_pos hM.differentiableOn,
    h.tendsto_blochEnergyMeasure_edge hF hM.differentiableOn hM.periodic⟩
  · intro e he
    obtain ⟨i, hi, -⟩ := h.exists_bottom_level hF
    have hc : Continuous E := (funext hi : (fun k ↦ F k i) = E) ▸
      ((continuous_apply i).comp hF.continuous)
    obtain ⟨k, rfl⟩ := intermediate_value_univ _ _ hc he
    exact hspec k _ (h.mem k)
  · exact fun k i ↦ hspec k _ ((hF.mem_iff k _).2 ⟨i, rfl⟩)
  · intro z hz
    rcases hout z hz with h₁ | ⟨k, hk⟩ | h₂
    · exact Or.inl h₁
    · exact Or.inr (Or.inl ⟨k, (hF.mem_iff k _).1 hk⟩)
    · exact Or.inr (Or.inr h₂)

end LGT.YangMills
