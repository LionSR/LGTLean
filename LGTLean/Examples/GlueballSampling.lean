/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballContinuousEdge
import LGTLean.Reduction.PacketSampling

/-!
# Glueball states with orthogonal time translates

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)`
gauge theory on `ℤ^D`, with `a > 0` and `x` real, in the gauge-invariant sector of the Hilbert
space of the vacuum (`hb.gaugeInvariantFlow`; the vacuum has energy `0`). For small `|x| / a` the
energies near `4 a C_F`, the electric energy of one plaquette loop with `C_F = (N² - 1) / (2 N)`,
form the first band: at real momentum `k` they are the `D (D - 1)` eigenvalues of a matrix `M(k)`
whose indices are the coordinate planes with an orientation (`IsLinkBasis.IsInfiniteBlochMatrix`).

Let `N ≥ 3`, `D ≥ 2` and `0 < |x| ≤ x₀ a`, with `x > 0` if `N = 3`. Let `E(k)` be the least
eigenvalue of `M(k)`, `m = E(0)` the mass gap and `u = E(π, …, π)`. The whole interval `[m, u]`
belongs to the spectrum of `H`, and its length is at least `2 D orientedLower N D a x`, which is
of order `x² / a`.

For every subinterval `[l, l + w]` of `[m, u]`, `w > 0`, there is a unit vector `ψ` in the band
whose energy is uniformly distributed on `[l, l + w]`. The states `e^{i n (2π / w) H} ψ`, `n ∈ ℤ`,
are orthonormal. For `0 < ε < 1`, the least dimension of a subspace that approximates `e^{itH} ψ`
with error `ε` for `0 ≤ t ≤ T` is asymptotic to `(1 - ε²) w T / (2 π)`. This property of `[m, u]`
is `OneParticleBand.HasIntervalSamples`.

## Main results

* `LGT.YangMills.exists_glueball_sampling`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- Let `N ≥ 3`, `D ≥ 2` and `0 < |x| ≤ x₀ a`, with `x > 0` if `N = 3`. Let `m = E(0)` be the mass
gap and `u = E(π, …, π)`, for the least eigenvalue `E(k)` of the band matrix. Then `[m, u]` lies in
the gauge-invariant spectrum, `u - m ≥ 2 D orientedLower N D a x > 0`, and every subinterval of
positive length carries a unit vector with uniform energy distribution. Its time translates by
multiples of `2 π / w`, `w` the length, are orthonormal, and its approximating dimensions grow at
the rate `(1 - ε²) w / (2 π)`. -/
theorem exists_glueball_sampling {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → (N = 3 → 0 < x) → |x| ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
          (fundamentalCasimir (Fin N)) a (-(x : ℂ)) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ)
          (E : (Fin D → ℝ) → ℝ)
          (F : (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ)
          (B : hb.GlueballRepresentation Prod.fst Prod.snd hs |x| K g M),
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (orientedLower N D a x)
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          let m := E 0
          let u := E (fun _ ↦ Real.pi)
          0 < m ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ e ∈ Set.Icc m u, (e : ℂ) ∈ S) ∧
          0 < 2 * D * orientedLower N D a x ∧ 2 * D * orientedLower N D a x ≤ u - m ∧
          OneParticleBand.HasIntervalSamples (A := fun k : Fin D → ℝ ↦ M fun i ↦ k i)
            B F m u := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_continuous_edge hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, ?_⟩
  intro a x ha hx hx' hxa
  obtain ⟨hs, M, E, F, B, -, hF, h, hm, -, hl, hs₀, he, -⟩ := H ha hx hx' hxa
  refine ⟨hs, M, E, F, B, hF, h, hm, hl, hs₀, ?_, ?_, he.hasIntervalSamples hF⟩
  · have := h.lower_pos
    have : 0 < D := by omega
    positivity
  have hw : momentumWeight (fun _ : Fin D ↦ Real.pi) = 2 * D := by
    simp [momentumWeight, mul_comm]
    ring
  simpa only [hw, mul_comm (orientedLower N D a x)] using h.lower (fun _ ↦ Real.pi)

end LGT.YangMills
