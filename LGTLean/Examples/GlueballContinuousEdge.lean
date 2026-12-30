/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballEdge
import LGTLean.Examples.GlueballCompleteness
import LGTLean.Models.YangMills.GlueballLowerEdge

/-!
# A continuous interval beginning at the physical SU(N) mass

In infinite volume the mass is in the physical spectrum. There is
no normalizable eigenstate at this energy, or anywhere between it
and the value of the lowest branch at the opposite corner of the
Brillouin zone, excluding that corner value. Every probability density
in the interval is the energy distribution of a single normalized
packet, and every packet confined to it has decaying survival amplitude.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The mass as the lower edge of a continuum.** Use untruncated
links and coefficient `-x` on each trace and its conjugate, with positive
`x` for `N = 3` and either nonzero sign for `N ≥ 4`. -/
theorem exists_glueball_continuous_edge {N : ℕ} (hN : 3 ≤ N)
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
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (-(x : ℂ)) a |x| K g (blochConstant K D) M ∧
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (orientedLower N D a x)
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          let m := E 0
          let u := E (fun _ ↦ Real.pi)
          0 < m ∧ m < u ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ e ∈ Set.Icc m u, (e : ℂ) ∈ S) ∧
          OneParticleBand.HasContinuousEdge (B := M) B (E := F)
            (hb.preserves_gaugeInvariantSector hT hs) m u ∧
          0 < blochEdgeVolume E ∧
          Tendsto (fun r : ℝ ↦ (blochEnergyMeasure F).real (Set.Iic (m + r ^ 2)) / r ^ D)
            (𝓝[>] 0) (𝓝 (blochEdgeVolume E)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_edge hN μ R hT hD
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let c := fundamentalCasimir (Fin N)
  have hc : 0 < c := fundamentalCasimir_pos
  obtain ⟨y, hy, Hy⟩ := exists_coupling_bound N D (Fintype.card (Directions D × Bool))
    hc hK (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1)) hg
    (le_max_right 1 (blochConstant K D))
  refine ⟨b, C, o, hb, hR, min x₀ y, K, g, lt_min hx₀ hy, hK, hg, ?_⟩
  intro a x ha hx hx' hxa
  rw [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxa
  obtain ⟨hs, M, E, F, hM, ht, hbd, hF, h, hm, hu, hl, hs₀, -, -, hac, hv, he⟩ :=
    H ha hx hx' hxa.1
  obtain ⟨-, hsm, hgap, -, hd⟩ := Hy (β := -(x : ℂ)) ha (abs_pos.mpr hx) hxa.2 (by simp)
  choose m Ψ E' Φ t ht' using fun i : ℕ ↦ ht (i + 5) (by omega)
  obtain ⟨B, -⟩ := hM.exists_glueballRepresentation hR hT (tendsto_add_atTop_nat 5)
    (fun i ↦ by omega) ht' hs hg hK.le (abs_nonneg x) hsm hgap hd
  let k₀ : Fin D → ℝ := fun _ ↦ Real.pi
  have hb₀ (k) : |E k - 4 * a * c| < bandGap a c g := by
    have hh := (hbd k _ (h.mem k)).2
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hh
    refine hh.trans_lt (mul_lt_mul_of_pos_left (lt_min ?_ ?_) ha)
    · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hw (z) (hz : z ∈ Set.Ico (E 0) (E k₀)) : |z - 4 * a * c| < bandGap a c g :=
    abs_lt.mpr ⟨(abs_lt.mp (hb₀ 0)).1.trans_le (sub_le_sub_right hz.1 _),
      (sub_lt_sub_right hz.2 _).trans (abs_lt.mp (hb₀ k₀)).2⟩
  have h₁ := hM.volume_lower_edge hF h hK.le (abs_nonneg x) (fun L _ hL ↦ by
    obtain ⟨m, Ψ, E', Φ, t, ht⟩ := ht L hL
    exact ⟨m, Ψ, E', Φ, t, _, ht⟩)
  have h₂ := OneParticleBand.hasContinuousEdge (B := M) B hF hM.differentiableOn
    (hb.preserves_gaugeInvariantSector hT hs) hu hw h₁ hac
  exact ⟨hs, M, E, F, B, hM, hF, h, hm, hu, hl, hs₀, h₂, hv, he⟩

end LGT.YangMills
