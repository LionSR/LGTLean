/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballEdgeCount
import LGTLean.Models.YangMills.GlueballCurvature
import LGTLean.Models.YangMills.GlueballRestLevels

/-!
# Measuring the SU(N) curvature on growing tori

Take the momentum to zero at the same time as the period tends
to infinity. The quadratic shift of the first glueball above
the mass on its own torus recovers the infinite-volume curvature.
This includes the first nonzero momentum.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **Quadratic dispersion at the physical SU(N) mass.**
For small nonzero `|x|/a` with `x > 0` when `N = 3` and
plaquette coefficient `-x` the last
ordered level `j` at rest realizes the variational gap on every
torus of side at least five. Each list `G i k` is the ordered
spectrum in the physical first band at momentum `k` whenever
that momentum is allowed. Subtract the gap on the same torus
before rescaling the energy. -/
theorem exists_glueball_curvature {N : ℕ} (hN : 3 ≤ N)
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
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (orientedLower N D a x)
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          0 < E 0 ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ E 0 ≤ z.re) ∧
          (∀ k i, (F k i : ℂ) ∈ S) ∧ 0 < blochEdgeVolume E ∧
          ∃ (j : Fin (Fintype.card (Directions D × Bool))) (d' : ℕ → ℕ)
            (Y : ∀ i, Fin (d' i + 1) → ℝ)
            (G : ℕ → (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ),
            (∀ q, q ≤ j) ∧ (∀ k, F k j = E k) ∧
            (∀ i, hb.IsTorusGlueballList (i + 5) D (-(x : ℂ)) a |x| K g (Y i)) ∧
            (∀ i, ∃ (Ψ : Fin (d' i + 1) → ConfigL2 ((Fin D → ZMod (i + 5)) × Fin D)
                (Σ J, d J × d J))
              (Φ : (Fin D → ZMod (i + 5)) × Directions D × Bool →
                ConfigL2 ((Fin D → ZMod (i + 5)) × Fin D) (Σ J, d J × d J))
              (t : Matrix ((Fin D → ZMod (i + 5)) × Directions D × Bool)
                ((Fin D → ZMod (i + 5)) × Directions D × Bool) ℂ)
              (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a |x| K g Ψ (Y i) Φ t
                (fun _ ↦ 1)), G i = h.orderedLevels) ∧
            let m := fun i ↦ G i 0 j
            (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (m i)) ∧
            Tendsto m atTop (𝓝 (E 0)) ∧
            (∀ i (k : Fin D → ℝ), IsTorusMomentum (i + 5) (fun μ ↦ k μ) →
              ∀ q, m i + orientedLower N D a x * momentumWeight k ≤
                G i k q) ∧
            ∀ (r : ℕ → ℝ) (u : ℕ → Fin D → ℝ) (v : Fin D → ℝ),
              Tendsto r atTop (𝓝[>] 0) → Tendsto u atTop (𝓝 v) →
              (∀ i, IsTorusMomentum (i + 5) (fun μ ↦ ((r i • u i) μ : ℂ))) →
              Tendsto (fun i ↦ (G i (r i • u i) j - m i) / r i ^ 2) atTop
                (𝓝 (deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2)) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_edge_count hN μ R hT hD
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨y, hy, Hy⟩ := exists_coupling_bound N D 0 hc hK
    (lt_of_lt_of_le zero_lt_one (le_max_right (blochConstant K D) _)) hg (le_max_left _ _)
  have hA := orientedRestScale_pos hN hD hK
  refine ⟨b, C, o, hb, hR, min (min x₀ y) (min 1 (orientedRestScale N D K)), K, g,
    by positivity, hK, hg, fun {a x} ha hx hx' hxa ↦ ?_⟩
  simp only [min_mul_of_nonneg _ _ ha.le, one_mul, le_min_iff] at hxa
  obtain ⟨hs, M, E, F, hM, -, hF, h, hpos, -, hlow, -, hsp, -, -, hvol,
    d', Y, hY, -⟩ := H ha hx hx' hxa.1.1
  obtain ⟨-, hsm, hsmall, -⟩ :=
    Hy (β := -(x : ℂ)) ha (abs_pos.mpr hx) hxa.1.2 (by simp)
  have hδ := orientedLower_pos hN hD ha hx
  choose Ψ Φ t ht _ using fun i ↦ hY i
  obtain ⟨j₀, h₀, ε, hε, hsep⟩ := h.exists_bottom_level hF
  have hp := Nat.zero_lt_of_lt j₀.isLt
  have : Nonempty (Directions D × Bool) := Fintype.card_pos_iff.mp hp
  let j : Fin (Fintype.card (Directions D × Bool)) := ⟨_, Nat.sub_lt hp Nat.one_pos⟩
  have hj (q) : q ≤ j := Fin.le_def.mpr (Nat.le_sub_one_of_lt q.isLt)
  have heq : j = j₀ := hsep 0 j (((hF.ordered 0 (hj j₀)).trans_eq (h₀ 0)).trans
    (le_add_of_nonneg_right hε.le))
  subst j₀
  let G := fun i ↦ (ht i).orderedLevels
  have hl (i) (k : Fin D → ℝ) (hk : IsTorusMomentum (i + 5) (fun μ ↦ k μ)) (q) :
      G i 0 j + orientedLower N D a x * momentumWeight k ≤ G i k q := by
    obtain ⟨e, _, hform⟩ := (ht i).exists_oriented_rest hT hN hD (by omega) ha hx hx' hK
      hxa.2.1 hxa.2.2
    exact ((ht i).orderedLevels_at_signed_rest (r := e)
      (s := fun i ↦ lightSign N D i.2) (fun i ↦ lightSign_mul_self N D i.2)
      (δ := orientedLower N D a x)
      (f := fun z ↦ orientedLower N D a x * momentumWeight z)
      (u := fun z ↦ x ^ 2 / a * (2 * tailConstant D) * momentumWeight z)
      hδ.le (by simp) (by simp) hform hj).2 k hk q
  refine ⟨hs, M, E, F, hM, hF, h, hpos, hlow, hsp, hvol, j, d', Y, G, hj, h₀, hY,
    fun i ↦ ⟨Ψ i, Φ i, t i, ht i, rfl⟩, fun i ↦ ?_, ?_, hl, ?_⟩
  · apply (ht i).isTorusMass_of_orderedLevels ha hc hg hsm hsmall
    intro k hk q
    exact (le_add_of_nonneg_right (mul_nonneg hδ.le
      (momentumWeight_nonneg k))).trans (hl i k hk q)
  · rw [← h₀ 0]
    exact hM.tendsto_orderedLevels (tendsto_add_atTop_nat 5) (fun _ ↦ by omega) ht
      (k' := fun _ ↦ 0) (fun _ ↦ ⟨1, fun _ ↦ by simp⟩) tendsto_const_nhds hF j
  · intro r u v hr hu hk
    have him (i) := (ht i).im_eq_zero_oriented continuous_specialUnitaryConj
      surjective_specialUnitaryConj specialUnitaryConj_specialUnitaryConj
      isDualHom_specialUnitaryConj specialUnitaryHom_injective hT (by simp)
    exact hM.tendsto_orderedLevels_div_sq (tendsto_add_atTop_nat 5) (fun _ ↦ by omega)
      ht him hF h hj hr hu hk

end LGT.YangMills
