/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballInfiniteThree
import LGTLean.Models.YangMills.GlueballRelativeLimit
import LGTLean.Examples.GlueballRelativeThree
import LGTLean.Models.YangMills.BandEdgeThree
import LGTLean.Reduction.KineticMass

/-!
# The exact SU(3) gap is a simple mode at rest

For negative real coupling in a dimension-dependent interval, the
gap in the infinite-volume gauge-invariant vacuum representation is
attained in the zero-momentum matrix. The lowest energy has matching
quadratic bounds with a relative error of order `|β|/a`. There is a
uniform separation from the other branches near zero.

Simplicity is a statement about a momentum fibre. A zero-momentum
plane wave need not be a normalizable infinite-volume eigenstate.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

local notation "G₃" => specialUnitaryGroup (Fin 3) ℂ
local notation "D₃" => specialUnitaryHom (Fin 3)

variable {L D : ℕ} {p q r w : PlaquetteIndex L D} {s t : Bool}

open FluxTail PatternGap ProductVacuum
open scoped TensorProduct

/-- The physical band, its exact lowest branch and a common matching
for the absolute and relative estimates on all its eigenvalues. -/
structure IsGlueballEdgeThree (a β g δ η : ℝ) (σ : Set ℂ)
    (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
    (E : (Fin D → ℝ) → ℝ) : Prop where
  physical : IsGlueballSpectrumThree a β g δ σ M
  dispersion : IsQuadraticBand M E (weightThree a β) η
  relative : ∀ k : Fin D → ℝ, MatchesRelative (M fun μ ↦ k μ) (blochThree a β fun μ ↦ k μ)
    (E 0) (evenThreshold D a β) δ η
  weak : 0 < a ∧ β < 0 ∧ |β| * D ≤ a
  small : η ≤ 1 / 32
  representative : ∃ N, IsBlochRepresentative M N ∧
    IsSymmetricSymbol Prod.fst axisOrientedPair reflectionPair (reversePair D) N ∧
    (∀ x y, ControlsDifference (fun k ↦ N (fun i ↦ k i) - blochThree a β fun i ↦ k i)
      (4 * η * weightThree a β) x y) ∧
    ∀ k : Fin D → ℝ, IsFormComparison (N fun i ↦ k i) (blochThree a β fun i ↦ k i)
      (E 0) (evenThreshold D a β) δ η

namespace IsGlueballEdgeThree

variable {a β g δ η : ℝ} {σ : Set ℂ}
  {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
  {E : (Fin D → ℝ) → ℝ} (h : IsGlueballEdgeThree a β g δ η σ M E)

include h

/-- **Mass gap of the full gauge-invariant generator**. -/
theorem mass (ha : 0 < a) (hg : 0 < g) :
    a ≤ E 0 ∧ (E 0 : ℂ) ∈ σ ∧ (∀ z ∈ σ, z = 0 ∨ z.im = 0 ∧ E 0 ≤ z.re) ∧
      |E 0 - evenThreshold D a β| ≤ δ := by
  obtain ⟨hm, -, hm₁, hm₂⟩ := h.physical.band 0 _ (h.dispersion.mem 0)
  refine ⟨hm₁, hm, fun z hz ↦ ?_, ?_⟩
  · rcases h.physical.rest z hz with h0 | ⟨k, hk⟩ | ⟨u, rfl, hu⟩
    · exact .inl h0
    · exact .inr ⟨(h.physical.band k _ hk).2.1,
        (h.dispersion.minimum k).trans (h.dispersion.least k z hk)⟩
    · rw [Complex.ofReal_re] at hm₂
      exact .inr ⟨Complex.ofReal_im _, show E 0 ≤ u by linarith [mul_pos ha hg]⟩
  · have ht := (thresholds_mem_blochThree h.dispersion.dim a β).1
    exact (MatchesRelative.at_reference (h.relative 0) (by simpa [Pi.zero_def] using ht)).2

/-- For a whole neighbourhood of the origin the bottom eigenvalue
is simple and the others lie at least `3D w / 2` above rest. -/
theorem isolated (k : Fin D → ℝ) (hk : laplaceWave k ≤ D / 2) :
    IsSimpleBottom (M fun μ ↦ k μ) (E k)
      (E 0 + (1 - η) * (2 * D * weightThree a β)) := by
  refine h.dispersion.simple_of_small k ?_
  have hd : 0 < (D : ℝ) := by exact_mod_cast (by have := h.dispersion.dim; omega : 0 < D)
  linarith [mul_le_mul_of_nonneg_left hk (add_nonneg zero_le_one h.dispersion.nonneg),
    mul_le_mul_of_nonneg_right h.small hd.le]

/-- No restriction on the momentum, even at level crossings. -/
theorem continuous : Continuous E := by
  obtain ⟨_, hN, -⟩ := h.representative
  exact hN.continuous_lowest h.dispersion.mem h.dispersion.least

/-- Full signed permutation symmetry, proved on the underlying hopping matrices. -/
theorem symmetry : IsHypercubic E := by
  obtain ⟨_, hN, hsym, -⟩ := h.representative
  exact h.dispersion.hypercubic (hsym.charpoly hN)

theorem analytic (k : Fin D → ℝ) (hk : laplaceWave k ≤ D / 2) : AnalyticAt ℝ E k := by
  obtain ⟨_, hN, -⟩ := h.representative
  exact hN.analytic_lowest h.dispersion.mem h.dispersion.least k (h.isolated k hk).simple

/-- **The SU(3) kinetic coefficient**. The exact quadratic term is
isotropic. Its coefficient has relative error at most `η` and the
remainder in the energy is uniformly fourth order near zero. -/
theorem kinetic :
    ∃ b, HasKineticCoefficient E b ∧
      |b - weightThree a β * waveSlope D| ≤ η * (weightThree a β * waveSlope D) := by
  obtain ⟨_, hN, -⟩ := h.representative
  exact h.dispersion.kinetic hN h.symmetry

end IsGlueballEdgeThree

variable (μ : Measure G₃) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G₃ d) {κ : Type*} [Fintype κ] [DecidableEq κ]
  {T : κ → lieAlgebra D₃} (hT : IsColourBasis T)


/-- **Exact rest minimum, simple lowest branch and uniform relative
dispersion for SU(3)** in every dimension `D ≥ 2`, at fixed lattice
spacing, with the magnetic term `β Σ (tr U + h.c.)` and `β < 0`.

Use `.mass` for the full spectral gap and `.isolated` for simplicity.
Theorems `.symmetry`, `.analytic` and `.kinetic` give isotropic curvature
and a quartic Taylor remainder. The bounds `.dispersion.lower` and
`.dispersion.upper_quadratic` hold on the entire momentum torus. -/
theorem exists_glueball_quadratic_three (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space D₃)) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a β : ℝ}, 0 < a → β < 0 → |β| ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D (fundamentalCasimir (Fin 3))
            a (β : ℂ) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
          (E : (Fin D → ℝ) → ℝ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd β a |β| K g (blochConstant K D) M ∧
          IsGlueballEdgeThree a β g (absoluteConstantThree D K * (|β| ^ 3 / a ^ 2))
            (relativeConstantThree D K * (|β| / a))
            (spectrumSet (hb.gaugeInvariantFlow hT hs).generator) M E := by
  classical
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_dispersion_three μ R hT D
  have hQ : Nonempty (Directions D) :=
    ⟨⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.mpr zero_lt_one⟩⟩
  have hd : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hC := relativeConstantThree_pos hD hK
  refine ⟨b, C, o, hb, hR, min x₀ (min (1 / D) (1 / 32 / relativeConstantThree D K)), K, g,
    lt_min hx₀ (by positivity), hK, hg, ?_⟩
  intro a β ha hβ hβx
  have hx := (div_le_iff₀ ha).mpr hβx
  obtain ⟨hs, M, hM, hS, hband⟩ := H (β := β) ha (abs_pos.mpr hβ.ne)
    ((div_le_iff₀ ha).mp (hx.trans (min_le_left _ _))) le_rfl
  have hsm : |β| * D ≤ a := by
    have h1 := (le_div_iff₀ hd).mp (hx.trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [div_mul_eq_mul_div, div_le_iff₀ ha, one_mul] at h1
    exact h1
  let η := relativeConstantThree D K * (|β| / a)
  have hη : 0 ≤ η := by unfold η; positivity
  have hη₀ : η ≤ 1 / 32 := by
    rw [show η = |β| / a * relativeConstantThree D K by unfold η; ring]
    exact (le_div_iff₀ hC).mp (hx.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη' : η < 1 := by linarith
  have hc : Continuous (fun k : Fin D → ℝ ↦ blochThree a β fun μ ↦ k μ) :=
    (continuous_blochThree a β).comp
      (show Continuous (fun (k : Fin D → ℝ) (μ : Fin D) ↦ (k μ : ℂ)) by fun_prop)
  have hmass := cubeMass_pos D (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨m, N, hN, hsym, hdiff, hcomp⟩ := hM.exists_relative hc
    (r := evenThreshold D a β) (η := η) (ρ := axisOrientedPair) (τ := reflectionPair)
    (rev := reversePair D) (B := 4 * η * weightThree a β)
    (ε := K * (|β| ^ 3 / a ^ 2) * cubeMass D (1 / 4)) (by positivity)
    (absoluteConstantThree_bound D hK (by positivity)) (fun L _ hL ↦ by
      obtain ⟨m, Ψ, E, Φ, t, lam, h⟩ := hband L hL
      exact ⟨m, Ψ, E, Φ, t, lam, h,
        h.oriented_symmetric hT specialUnitaryHom_injective continuous_specialUnitaryConj
          surjective_specialUnitaryConj isDualHom_specialUnitaryConj (by simp),
        (fun k hk ↦ h.norm_blochMatrix_sub_three hT hL ha hk),
        h.exists_relative_three hT hL hD ha hβ hsm hK⟩)
  have hm (k) := (hcomp k).spectral (hN.charpoly k) (hN.hermitian k)
    (blochThree_hermitian a β k) hη hη'
  obtain ⟨E, rfl, hE⟩ := exists_quadratic_band_three hD ha hβ hsm hη hη' hm
  exact ⟨hs, M, E, hM, hS, hE, hm, ⟨ha, hβ, hsm⟩, hη₀, N, hN, hsym, hdiff, hcomp⟩
end LGT.YangMills

end
