/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCompleteness
import LGTLean.Reduction.DispersionMeasure
import LGTLean.Reduction.FrontDeviation
import LGTLean.Reduction.PacketDecay

/-!
# Propagation of a single glueball on the square lattice

In the pure `SU(2)` theory at sufficiently strong, nonzero real coupling,
the distribution of energy in every wave packet of the one-glueball band is
absolutely continuous. There is no eigenvector of the physical Hamiltonian
in the energy window. Under time evolution the overlap with any fixed test
vector tends to zero, although the norm of the state stays constant.

The inverse transform of the constant function and its lattice translates
form an orthonormal Wannier basis. For a state initially at the origin of
this basis, the second moment of position in either direction grows exactly
as the square of time. The rms speed is `4 √2 β² / (21 a)` with an error of order `|β|³ / a²`.
For any normalized packet the coordinate divided by elapsed time converges
in distribution to the group velocity at the initial momentum.

Along every momentum circle the group velocity takes both signs. Analyticity
then rules out atoms in the velocity law as well as in the energy law. Even
a moving strip with width sublinear in time loses all probability.

The speed of the propagation front for the initial Wannier packet is
`8 β² / (21 a) + O(|β|³/a²)`. It is the essential maximum of the absolute
group velocity. Beyond it the probability has two-sided exponential bounds
with the power `3/2` of the excess speed. For the precise bounds see
`LGT.OneParticleBand.HasMatchingTails`.

For comparison, Cedzich, Joye, Werner and Werner, arXiv:2408.02108v1, Proposition 2.2
(`extail1.tex`, `prop:Velo`), give the velocity law for a translation-invariant
particle on a lattice. Here we derive the scalar coordinate law by characteristic
functions and apply it to the interacting gauge theory on the complete band.
For the exponential tails we give a separate lower bound for the Wannier state.
We do not address their matrix-valued generality.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace

noncomputable section

namespace LGT.YangMills

open MatterSites

attribute [local irreducible] IsLinkBasis.infiniteVolumeFunctional

/-- One small-coupling interval suffices for strict dispersion at every
nonzero real coupling within it. -/
theorem strict_dispersion_bound {x K : ℝ} (hx : 0 < x) (hK : 0 < K) :
    ∃ x₁ > 0, x₁ ≤ x ∧ ∀ {a β : ℝ}, 0 < a → 0 < |β| → |β| ≤ x₁ * a →
      21 * K * |β| ^ 3 < 8 * a * β ^ 2 := by
  refine ⟨min x (1 / (21 * K)), lt_min hx (by positivity), min_le_left _ _, ?_⟩
  intro a β ha hβ h
  have h₁ := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) ha.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul, mul_comm] at h₁
  have h₂ : 0 < β ^ 2 := by rw [← sq_abs]; positivity
  calc
    21 * K * |β| ^ 3 = (21 * K * |β|) * β ^ 2 := by rw [← sq_abs]; ring
    _ ≤ a * β ^ 2 := mul_le_mul_of_nonneg_right h₁ h₂.le
    _ < 8 * a * β ^ 2 := mul_lt_mul_of_pos_right (by linarith) h₂

/-- In the regime of strict dispersion the cubic velocity error is less than
a quarter of the hopping amplitude. -/
theorem glueball_velocity_error_lt {β : ℂ} {a θ K : ℝ} (ha : 0 < a)
    (h : 21 * K * θ ^ 3 < 8 * a * β.re ^ 2) :
    K / 8 * (θ ^ 3 / a ^ 2) < glueballHopping β a / 4 := by
  rw [glueballHopping]
  field_simp
  nlinarith

/-- Every momentum circle has positive and negative velocities. Consequently
the energy and velocity laws are absolutely continuous. -/
theorem glueball_energy_velocity_ac {F : (Fin 2 → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F (momentumStrip (1 / 16)))
    (hp : ∀ k (n : Fin 2 → ℤ), F (fun i ↦ k i + 2 * Real.pi * n i) = F k)
    {j : Fin 2} {v : UnitAddTorus (Fin 2) → ℝ} {h C : ℝ} (hh : 0 ≤ h) (hc : C < h / 4)
    (hv : IsGroupVelocity (fun t ↦ (F fun i ↦ physicalMomentum t i).re) j v)
    (he : ∀ t, |v t - 2 * h * Real.sin (physicalMomentum t j)| ≤ C) :
    QuasiMeasurePreserving (fun t ↦ (F fun i ↦ physicalMomentum t i).re)
      (momentumMeasure 2) volume ∧ QuasiMeasurePreserving v (momentumMeasure 2) volume :=
  hv.quasiMeasurePreserving (fun t ↦ analyticOnNhd_shift hF hp t j)
    (nonconstant_velocity_of_sin (show C < 2 * h by linarith) he)

theorem glueball_speed_pos {h C s : ℝ} (hh : 0 ≤ h) (hc : C < h / 4)
    (hs : |s - Real.sqrt 2 * h| ≤ C) : 0 < s := by
  have h₂ : h ≤ Real.sqrt 2 * h :=
    le_mul_of_one_le_left hh (Real.one_le_sqrt.mpr (by norm_num))
  linarith [(abs_le.mp hs).1]

/-- **Absolute continuity and propagation of the square-lattice `SU(2)` glueball.**
At small nonzero real coupling there are no eigenstates in the window in
the full gauge-invariant sector, and every wave packet in the complete band
has absolutely continuous energy distribution and decays weakly as time
tends to infinity. In each direction the initially localized Wannier packet
has an exact quadratic second moment and a sharp propagation front with
matching powers in its upper and lower exponential tail estimates. -/
theorem exists_propagating_glueball_band
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a β : ℝ}, 0 < a → 0 < |β| → |β| ≤ x₀ * a →
        ∃ M : (Fin 2 → ℂ) → Matrix (Directions 2) (Directions 2) ℂ,
          hb.IsInfiniteDispersion β a |β| K g (dispersionConstant K)
            (fun k ↦ M k squareDirections squareDirections) ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 (fundamentalCasimir (Fin 2))
            a β (1 / 2),
          ∃ B : hb.GlueballRepresentation id (fun _ ↦ false) hs |β| K g M,
            (∀ z X, B.translation z (hb.localVacuumVector hs X) =
              hb.localVacuumVector hs (localShift z X)) ∧
            (∀ x, B.energyMeasure x ≪ volume) ∧
            (hb.gaugeInvariantFlow hT hs).NoEigenvaluesInWindow (3 * a)
              (bandGap a (fundamentalCasimir (Fin 2)) g) ∧
            (∀ x : B.space, ∀ y : (hb.infiniteVolumeFunctional hs).GNS,
              Tendsto (fun t ↦ ⟪y, hb.vacuumFlow hs t x⟫_ℂ) atTop (𝓝 0)) ∧
            ∀ j : Fin 2, ∃ (v : UnitAddTorus (Fin 2) → ℝ) (s : ℝ),
              B.IsBallistic j v s ∧ B.HasMatchingTails j (frontSpeed v) (glueballHopping β a) ∧
              |frontSpeed v - 2 * glueballHopping β a| ≤
                dispersionConstant K / 8 * (|β| ^ 3 / a ^ 2) ∧
              (∀ t, |v t - 2 * glueballHopping β a * Real.sin (physicalMomentum t j)| ≤
                dispersionConstant K / 8 * (|β| ^ 3 / a ^ 2)) ∧
              |s - Real.sqrt 2 * glueballHopping β a| ≤
                dispersionConstant K / 8 * (|β| ^ 3 / a ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_scalar_glueball_band μ R hT
  have hD : 0 < distanceSum 2 (1 / 8) :=
    (summable_distanceSum 2 (by norm_num)).tsum_pos (fun r ↦ by positivity) 0 (by simp)
  have hK' : 0 < dispersionConstant K := by rw [dispersionConstant]; positivity
  obtain ⟨x₁, hx₁, hx, hx'⟩ := strict_dispersion_bound hx₀
    (show 0 < 65536 * dispersionConstant K by positivity)
  refine ⟨b, C, o, hb, hR, x₁, K, g, hx₁, hK, hg, fun {a β} ha hβ h ↦ ?_⟩
  have h₁ := h.trans (mul_le_mul_of_nonneg_right hx ha.le)
  obtain ⟨M, hF, hs, B, hB, hv, -⟩ := H (β := β) ha hβ h₁ (by simp)
  have hh₀ : 0 < glueballHopping β a := by
    have : β ≠ 0 := abs_pos.mp hβ
    rw [glueballHopping, Complex.ofReal_re]
    positivity
  have hh := hh₀.le
  have hc₀ := glueball_velocity_error_lt (β := β) ha (hx' ha hβ h)
  rw [Complex.ofReal_re] at hc₀
  have hJ : 8192 * (dispersionConstant K / 8 * (|β| ^ 3 / a ^ 2)) ≤
      glueballHopping β a / 32 := by linarith only [hc₀]
  have hc : dispersionConstant K / 8 * (|β| ^ 3 / a ^ 2) < glueballHopping β a / 4 := by
    linarith
  obtain ⟨v, -, hvel, he, -⟩ := hv 0
  have hq := (glueball_energy_velocity_ac hF.differentiableOn hF.periodic hh hc hvel he).1
  refine ⟨M, hF, hs, B, hB, B.energyMeasure_absolutelyContinuous hq, ?_,
    B.tendsto_inner_apply hq, ?_⟩
  · have hc : 4 * a * fundamentalCasimir (Fin 2) = 3 * a := by
      rw [fundamentalCasimir_two]
      ring
    rw [← hc, IsLinkBasis.gaugeInvariantFlow]
    exact B.noEigenvaluesInWindow hq (hb.preserves_gaugeInvariantSector hT hs)
  · intro j
    obtain ⟨v, s, hv', hv₀, -, hs', herr, hshift⟩ := hv j
    obtain ⟨hfront, hV⟩ := B.hasMatchingTails_of_cosine hv' hv₀ hshift hh₀ hJ
    have hqv := (glueball_energy_velocity_ac hF.differentiableOn hF.periodic hh hc hv' hv₀).2
    exact ⟨v, s, B.isBallistic hv' hqv (glueball_speed_pos hh hc herr) hs',
      hfront, hV, hv₀, herr⟩

end LGT.YangMills

end
