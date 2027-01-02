/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballEdgeCount
import LGTLean.Examples.GlueballEdgeThree

/-!
# Counting `SU(3)` glueball energies near the mass on large tori

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(3)`
gauge theory on `ℤ^D`, `D ≥ 2`, with `a > 0` and `0 < x ≤ x₀ a`, in the gauge-invariant sector of
the Hilbert space of the vacuum, whose energy is `0`. The energies near `16 a / 3`, the electric
energy of one plaquette loop, form the first band: at real momentum `k` they are the `D (D - 1)`
eigenvalues of a matrix `M(k)` (`IsLinkBasis.IsInfiniteBlochMatrix`). Let `E(k)` be the least of
them. The mass gap is `m = E(0)`, and `u = E(π, …, π)`.

On the torus of side `L` let `Z_j` be the energies of the band above the vacuum, with
multiplicity. For `z < u` the weighted number `(2π / L)^D #{j : Z_j ≤ z}` converges, as `L → ∞`,
to the integrated density of states at `z`. At `z = m + r²` the limit is asymptotic to `V r^D` as
`r → 0⁺`, where `V = blochEdgeVolume E` is the volume of `{v : ½ ∂²E(0)[v, v] ≤ 1}`.

This is the case `N = 3`, `x > 0` of `exists_glueball_edge_count`.

## Main results

* `LGT.YangMills.exists_glueball_edge_count_three`.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The number of `SU(3)` glueball energies near the mass.** Let `D ≥ 2` and `0 < x ≤ x₀ a`. Let
`Z i` be the energies of the band above the vacuum on the torus of side `i + 5`, with multiplicity,
and `w i = (2π / (i + 5))^D`. For `z < E(π, …, π)`, `w i · #{j : Z i j ≤ z}` converges to the
integrated density of states at `z`. At `z = m + r²`, `m = E(0)` the mass gap, the limit divided by
`r^D` tends to `blochEdgeVolume E > 0` as `r → 0⁺`. -/
theorem exists_glueball_edge_count_three (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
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
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
            ‖z - ((4 * a * fundamentalCasimir (Fin 3) : ℝ) : ℂ)‖ ≤
              a * min (min 1 (fundamentalCasimir (Fin 3))) (g / 4)) ∧
          IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
          HasQuadraticMinimum M E (x ^ 2 / a / (576 * neighbourConstantThree D))
            (x ^ 2 / a * (2 * tailConstant D)) ∧
          let S := spectrumSet (hb.gaugeInvariantFlow hT hs).generator
          let m := E 0
          let u := E (fun _ ↦ Real.pi)
          0 < m ∧ m < u ∧ (∀ z ∈ S, z = 0 ∨ z.im = 0 ∧ m ≤ z.re) ∧
          (∀ e ∈ Set.Icc m u, (e : ℂ) ∈ S) ∧
          (∀ k i, (F k i : ℂ) ∈ S) ∧
          (∀ z ∈ S, z = 0 ∨ (∃ k i, (F k i : ℂ) = z) ∨
            ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin 3) + g / 2) ≤ e) ∧
          (blochEnergyMeasure F).restrict (Set.Iio u) ≪ volume ∧
          0 < blochEdgeVolume E ∧
          ∃ (d' : ℕ → ℕ) (Y : ∀ i, Fin (d' i + 1) → ℝ),
            (∀ i, hb.IsTorusGlueballList (i + 5) D (-(x : ℂ)) a x K g (Y i)) ∧
            let w := fun i : ℕ ↦ (2 * Real.pi / ((i + 5 : ℕ) : ℝ)) ^ D
            let Z := fun i (j : Fin (d' i)) ↦ Y i j.succ - Y i 0
            let ν := blochEnergyMeasure F
            IsEnergyMeasureLimit w Z ν ∧
            (∀ z, z < u → Tendsto (fun i ↦ w i * {j | Z i j ≤ z}.ncard) atTop
              (𝓝 (ν.real (Set.Iic z)))) ∧
            Tendsto (fun r : ℝ ↦ (limUnder atTop
              (fun i ↦ w i * {j | Z i j ≤ m + r ^ 2}.ncard)) / r ^ D)
              (𝓝[>] 0) (𝓝 (blochEdgeVolume E)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_edge_count (N := 3) le_rfl μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  have h := H ha hx.ne' (fun _ ↦ hx) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h
  exact h

end LGT.YangMills
