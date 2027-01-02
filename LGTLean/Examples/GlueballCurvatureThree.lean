/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCurvature
import LGTLean.Examples.GlueballEdgeCountThree

/-!
# The curvature of the `SU(3)` glueball dispersion relation from finite tori

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(3)`
gauge theory on `ℤ^D`, `D ≥ 2`, with `a > 0` and `0 < x ≤ x₀ a`, in the gauge-invariant sector of
the Hilbert space of the vacuum, whose energy is `0`. The energies near `16 a / 3`, the electric
energy of one plaquette loop, form the first band: at real momentum `k` they are the `D (D - 1)`
eigenvalues of a matrix `M(k)` (`IsLinkBasis.IsInfiniteBlochMatrix`). Let `E(k)` be the least of
them.

On the torus of side `L` let `G_L(k)` be the least energy of the band at an allowed momentum `k`,
above the vacuum. Then `G_L(0)` is the mass gap of the torus and converges to `E(0)`. If
`r_L → 0⁺`, `u_L → v` and `r_L u_L` is an allowed momentum, then

    (G_L(r_L u_L) - G_L(0)) / r_L² → ½ ∂²E(0)[v, v].

This is the case `N = 3`, `x > 0` of `exists_glueball_curvature`.

## Main results

* `LGT.YangMills.exists_glueball_curvature_three`.
-/

open Filter Topology Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The curvature at the `SU(3)` mass from finite tori.** Let `D ≥ 2` and `0 < x ≤ x₀ a`. Let
`G i k` be the energies above the vacuum of the band on the torus of side `i + 5` at momentum `k`,
in nonincreasing order, and `j` the last index. Then `m i = G i 0 j` is the mass gap of the torus
and converges to the mass gap `E 0` of the infinite lattice. If `r i → 0⁺`, `u i → v` and the
momenta `r i • u i` are allowed, then `(G i (r i • u i) j - m i) / (r i)²` tends to half the second
derivative of `E` at `0` in the direction `v`. -/
theorem exists_glueball_curvature_three (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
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
          ∃ (j : Fin (Fintype.card (Plane D × Bool))) (d' : ℕ → ℕ)
            (Y : ∀ i, Fin (d' i + 1) → ℝ)
            (G : ℕ → (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ),
            (∀ q, q ≤ j) ∧ (∀ k, F k j = E k) ∧
            (∀ i, hb.IsTorusGlueballList (i + 5) D (-(x : ℂ)) a x K g (Y i)) ∧
            (∀ i, ∃ (Ψ : Fin (d' i + 1) → ConfigL2 ((Fin D → ZMod (i + 5)) × Fin D)
                (Σ J, d J × d J))
              (Φ : (Fin D → ZMod (i + 5)) × Plane D × Bool →
                ConfigL2 ((Fin D → ZMod (i + 5)) × Fin D) (Σ J, d J × d J))
              (t : Matrix ((Fin D → ZMod (i + 5)) × Plane D × Bool)
                ((Fin D → ZMod (i + 5)) × Plane D × Bool) ℂ)
              (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ (Y i) Φ t
                (fun _ ↦ 1)), G i = h.orderedLevels) ∧
            let m := fun i ↦ G i 0 j
            (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (m i)) ∧
            Tendsto m atTop (𝓝 (E 0)) ∧
            (∀ i (k : Fin D → ℝ), IsTorusMomentum (i + 5) (fun μ ↦ k μ) →
              ∀ q, m i + x ^ 2 / a / (576 * neighbourConstantThree D) * momentumWeight k ≤
                G i k q) ∧
            ∀ (r : ℕ → ℝ) (u : ℕ → Fin D → ℝ) (v : Fin D → ℝ),
              Tendsto r atTop (𝓝[>] 0) → Tendsto u atTop (𝓝 v) →
              (∀ i, IsTorusMomentum (i + 5) (fun μ ↦ ((r i • u i) μ : ℂ))) →
              Tendsto (fun i ↦ (G i (r i • u i) j - m i) / r i ^ 2) atTop
                (𝓝 (deriv (deriv (fun s : ℝ ↦ E (s • v))) 0 / 2)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_curvature (N := 3) le_rfl μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  have h := H ha hx.ne' (fun _ ↦ hx) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h
  exact h

end LGT.YangMills
