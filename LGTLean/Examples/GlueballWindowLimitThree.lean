/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCurvatureThree
import LGTLean.Reduction.BlochWindowLimit

/-!
# Counting SU(3) glueballs in shrinking energy windows

There are two regimes according to how many momentum cells meet
the energy window. The discrete limit retains one level per
integer wave number. The continuous limit counts by volume.

Let `m_L` be the mass on a torus of side `L`. Count the levels
of the first band up to `m_L + r²` above the vacuum, including
multiplicities. If `r → 0` and `L r → ∞`, the count is asymptotic
to `(L r / (2π))^D` times the volume of the curvature ellipsoid.
In particular the same coefficient occurs as when one takes
the volume limit first.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The discrete and continuous limits for the same physical lists.**
At scale `(2π/L)²` the energies relative to the torus mass converge
to the curvature on `ℤᴰ`. Apply `IsLatticeEnergyLimit.heat` for
the heat trace, or `IsLatticeEnergyLimit.count_of_radius` for
the eventual exact count when `L r` tends to a finite limit off
the thresholds. At scale `r²` with `L r → ∞` the limiting measure
is given by the same curvature on `ℝᴰ`. -/
theorem exists_glueball_scaling_limits_three (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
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
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (x ^ 2 / a / (576 * neighbourConstantThree D))
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          0 < E 0 ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ E 0 ≤ z.re) ∧
          (∀ k i, (F k i : ℂ) ∈ S) ∧ 0 < blochEdgeVolume E ∧
          ∃ (d' : ℕ → ℕ) (Y : ∀ i, Fin (d' i + 1) → ℝ) (m : ℕ → ℝ),
            (∀ i, hb.IsTorusGlueballList (i + 5) D (-(x : ℂ)) a x K g (Y i)) ∧
            (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (m i)) ∧ Tendsto m atTop (𝓝 (E 0)) ∧
            IsLatticeEnergyLimit (fun i (k : Fin (d' i)) ↦
              (Y i k.succ - Y i 0 - m i) / (2 * Real.pi / ((i + 5 : ℕ) : ℝ)) ^ 2)
              (fun z : Fin D → ℤ ↦ deriv (deriv
                (fun s : ℝ ↦ E (s • fun μ ↦ (z μ : ℝ)))) 0 / 2) ∧
            ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
              Tendsto (fun i ↦ ((i + 5 : ℕ) : ℝ) * r i) atTop atTop →
              let Z := fun i (k : Fin (d' i)) ↦ Y i k.succ - Y i 0
              let w := fun i ↦ (2 * Real.pi / (((i + 5 : ℕ) : ℝ) * r i)) ^ D
              IsLocalEnergyLimit w (fun i k ↦ (Z i k - m i) / r i ^ 2)
                (fun v ↦ deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2) ∧
              Tendsto (fun i ↦ w i * {k | Z i k ≤ m i + r i ^ 2}.ncard)
                atTop (𝓝 (blochEdgeVolume E)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_curvature_three μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨hs, M, E, F, hM, hF, h, hpos, hlow, hsp, hvol, j, d', Y, G, _, hj,
    hY, hG, hmass, hm, hl, he⟩ := H ha hx hxa
  choose Ψ Φ t ht hlevel using hG
  refine ⟨hs, M, E, F, hM, hF, h, hpos, hlow, hsp, hvol, d', Y, fun i ↦ G i 0 j, hY,
    hmass, hm, ?_⟩
  let Z := fun i (k : Fin (d' i)) ↦ Y i k.succ - Y i 0
  have ht' (z : ℕ → Fin D → ℝ) (hz : ∀ i, IsTorusMomentum (i + 5) (fun μ ↦ z i μ))
      (hz' : Tendsto z atTop (𝓝 0)) (k) :
      Tendsto (fun i ↦ G i (z i) k) atTop (𝓝 (F 0 k)) := by
    simp_rw [hlevel]
    exact hM.tendsto_orderedLevels (tendsto_add_atTop_nat 5) (fun _ ↦ by omega) ht hz hz' hF k
  have hsum (i) (f : ℝ → ℝ) : ∑ k, f (Z i k) =
      ∑ p : Fin D → Fin (i + 5), ∑ q, f (G i (centeredMomentum p) q) := by
    rw [hlevel]
    exact (ht i).sum_eq_centered f
  have hp := tendsto_add_atTop_nat 5
  refine ⟨h.isLatticeEnergyLimit hF hj hp hsum hl ht' (fun u v hu hk ↦
    he _ u v (tendsto_momentum_spacing hp) hu hk), fun r hr hrP ↦ ?_⟩
  have ht'' := h.isLocalEnergyLimit hF hj (tendsto_add_atTop_nat 5) hsum hl ht' hr hrP
    (fun u v hu hk ↦ he r u v hr hu hk)
  have hc : Measurable E := by
    rw [← funext hj]
    exact ((continuous_apply j).comp hF.continuous).measurable
  exact ⟨ht'', h.tendsto_count_of_local hM.differentiableOn hc hr ht''⟩

/-- **Joint limit of the physical lists at the SU(3) mass.**
For every small positive `x/a` with plaquette coefficient `-x`,
one family of lists works for all shrinking windows containing
asymptotically many momentum cells. The local limit tests all
bounded functions vanishing above some energy with discontinuities
of zero limiting weight. It includes the sharp sublevel count. -/
theorem exists_glueball_window_limit_three (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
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
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (x ^ 2 / a / (576 * neighbourConstantThree D))
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          0 < E 0 ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ E 0 ≤ z.re) ∧
          (∀ k i, (F k i : ℂ) ∈ S) ∧ 0 < blochEdgeVolume E ∧
          ∃ (d' : ℕ → ℕ) (Y : ∀ i, Fin (d' i + 1) → ℝ) (m : ℕ → ℝ),
            (∀ i, hb.IsTorusGlueballList (i + 5) D (-(x : ℂ)) a x K g (Y i)) ∧
            (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (m i)) ∧ Tendsto m atTop (𝓝 (E 0)) ∧
            ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
              Tendsto (fun i ↦ ((i + 5 : ℕ) : ℝ) * r i) atTop atTop →
              let Z := fun i (k : Fin (d' i)) ↦ Y i k.succ - Y i 0
              let w := fun i ↦ (2 * Real.pi / (((i + 5 : ℕ) : ℝ) * r i)) ^ D
              IsLocalEnergyLimit w (fun i k ↦ (Z i k - m i) / r i ^ 2)
                (fun v ↦ deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2) ∧
              Tendsto (fun i ↦ w i * {k | Z i k ≤ m i + r i ^ 2}.ncard)
                atTop (𝓝 (blochEdgeVolume E)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_scaling_limits_three μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨hs, M, E, F, hM, hF, h, hpos, hlow, hsp, hvol, d', Y, m, hY, hmass, hm,
    _, hw⟩ := H ha hx hxa
  exact ⟨hs, M, E, F, hM, hF, h, hpos, hlow, hsp, hvol, d', Y, m, hY, hmass, hm, hw⟩

end LGT.YangMills
