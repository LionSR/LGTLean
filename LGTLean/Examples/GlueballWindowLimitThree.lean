/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballWindowLimit
import LGTLean.Examples.GlueballCurvatureThree

/-!
# `SU(3)` glueball energies near the mass on large tori

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(3)`
gauge theory on `ℤ^D`, `D ≥ 2`, with `a > 0` and `0 < x ≤ x₀ a`, in the gauge-invariant sector of
the Hilbert space of the vacuum, whose energy is `0`. The energies near `16 a / 3`, the electric
energy of one plaquette loop, form the first band: at real momentum `k` they are the `D (D - 1)`
eigenvalues of a matrix `M(k)` (`IsLinkBasis.IsInfiniteBlochMatrix`). Let `E(k)` be the least of
them.

On the torus of side `L` let `Z_j` be the energies of the band above the vacuum, `m_L` the least
of them, and `Q(v) = ½ ∂²E(0)[v, v]`. This file contains two limits as `L → ∞`:

* the numbers `(Z_j - m_L) / (2π / L)²` converge to the values `Q(z)`, `z ∈ ℤ^D`, with
  multiplicity (`IsLatticeEnergyLimit`);
* if `r_L → 0⁺` and `L r_L → ∞`, the numbers `(Z_j - m_L) / r_L²`, each with the weight
  `(2π / (L r_L))^D`, converge to the image of Lebesgue measure on `ℝ^D` under `Q`
  (`IsLocalEnergyLimit`). In particular the weighted number of energies `Z_j ≤ m_L + r_L²`
  converges to the volume `blochEdgeVolume E` of `{Q ≤ 1}`.

They are the case `N = 3`, `x > 0` of `exists_glueball_scaling_limits`.

## Main results

* `LGT.YangMills.exists_glueball_scaling_limits_three`: both limits.
* `LGT.YangMills.exists_glueball_window_limit_three`: the second limit alone.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **Two limits of the `SU(3)` energies near the mass.** Let `D ≥ 2` and `0 < x ≤ x₀ a`. On the
tori of side `i + 5` the energies of the band above the mass gap `m i` of the torus, divided by
`(2π / (i + 5))²`, converge to the values of `Q(z) = ½ ∂²E(0)[z, z]` at the integer vectors `z`. If
`r i → 0⁺` and `(i + 5) r i → ∞`, the same energies divided by `(r i)²`, with the weights
`(2π / ((i + 5) r i))^D`, converge to the distribution of `Q` under Lebesgue measure on `ℝ^D`, and
the weighted number of those at most `1` converges to `blochEdgeVolume E`. -/
theorem exists_glueball_scaling_limits_three (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → 0 < x → x ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D
          (fundamentalCasimir (Fin 3)) a (-(x : ℂ)) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ)
          (E : (Fin D → ℝ) → ℝ)
          (F : (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ),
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
    exists_glueball_scaling_limits (N := 3) le_rfl μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  have h := H ha hx.ne' (fun _ ↦ hx) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h
  exact h

/-- **The energies in shrinking windows above the `SU(3)` mass.** Let `D ≥ 2` and `0 < x ≤ x₀ a`.
One choice of lists of the band energies on the tori of side `i + 5` has the following property for
all `r i → 0⁺` with `(i + 5) r i → ∞`. The energies above the mass gap `m i`, divided by `(r i)²`
and with the weights `(2π / ((i + 5) r i))^D`, converge to the distribution of `½ ∂²E(0)[v, v]`
under Lebesgue measure on `ℝ^D`, and the weighted number of those at most `1` converges to
`blochEdgeVolume E`. -/
theorem exists_glueball_window_limit_three (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → 0 < x → x ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D
          (fundamentalCasimir (Fin 3)) a (-(x : ℂ)) (1 / 2))
          (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ)
          (E : (Fin D → ℝ) → ℝ)
          (F : (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ),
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
