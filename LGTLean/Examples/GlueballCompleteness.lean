/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballDispersion
import LGTLean.Examples.GlueballVelocity
import LGTLean.Models.YangMills.GlueballCompleteness
import LGTLean.Reduction.ScalarBand

/-!
# The multiplicity of the one-glueball band of `SU(N)`

At fixed lattice spacing and sufficiently strong coupling the *whole* isolated
band of the pure gauge theory is a space of wave packets. For almost every
momentum there is one component for each pair of directions in `SU(2)`, and
two for each pair in `SU(N)` for `N ≥ 3`. This counts the joint multiplicity
of the translations. Distinct components can have equal energy.

In two space dimensions for `SU(2)` the unitary transform identifies the
Hamiltonian with multiplication by the same scalar function that describes
the thermodynamic limit of the torus energies.

Compare the one-particle criterion of Yarotsky, arXiv:math-ph/0411042v1,
`main.tex`, lines 238–250, and Theorem 4. We use the opposite Fourier sign,
so translation by `z` multiplies by `exp(-i k · z)`. Our gauge-invariant
excitations occupy four links. The isolated single-site level hypothesis
of that theorem does not cover them.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **The complete glueball band for `SU(N)`**. The internal index is the pair
of directions and one of the inequivalent orientations. The band has a
covariant orthonormal basis and a unitary representation by a Hermitian
matrix multiplier, similar almost everywhere to the analytic matrix `M`. -/
theorem exists_complete_glueball_band_specialUnitary {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        ∃ M : (Fin D → ℂ) → Matrix (GlueballIndex N D) (GlueballIndex N D) ℂ,
          hb.IsInfiniteBlochMatrix Prod.fst (fun q ↦ orientationOf q.2)
            β a θ K g (blochConstant K D) M ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D (fundamentalCasimir (Fin N))
            a β (1 / 2),
          ∃ B : hb.GlueballRepresentation Prod.fst (fun q ↦ orientationOf q.2) hs θ K g M,
            ∀ z X, B.translation z (hb.localVacuumVector hs X) =
              hb.localVacuumVector hs (localShift z X) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand hN hT hR hb hl D
  obtain ⟨x₁, hx₁, -, Hx⟩ := exists_complete_glueball_band (hb := hb) (Q := GlueballIndex N D)
    (dir := Prod.fst) (ori := fun q ↦ orientationOf q.2) hR hT (hasLinkGap_specialUnitary hT).pos
      hx₀ hK hg fun {β a θ} ha hθ hθx hβ L _ hL ↦
        ⟨_, H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl⟩
  exact ⟨b, C, o, hb, hR, x₁, K, g, hx₁, hK, hg, Hx⟩

/-- **The scalar one-particle representation on the square lattice for `SU(2)`**.
Both the Hamiltonian and the spatial translations act by multiplication
under the same unitary map (see also `LGT.OneParticleBand.scalar_shift`). -/
theorem exists_scalar_glueball_band
    (μ : Measure (specialUnitaryGroup (Fin 2) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 2) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 2)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 2))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
      ∀ {β : ℂ} {a θ : ℝ}, 0 < a → 0 < θ → θ ≤ x₀ * a → ‖β‖ ≤ θ →
        ∃ M : (Fin 2 → ℂ) → Matrix (Directions 2) (Directions 2) ℂ,
          hb.IsInfiniteDispersion β a θ K g (dispersionConstant K)
            (fun k ↦ M k squareDirections squareDirections) ∧
          ∃ hs : IsUniformStrongCoupling (Fintype.card (Fin 2)) 2 (fundamentalCasimir (Fin 2))
            a β (1 / 2),
          ∃ B : hb.GlueballRepresentation id (fun _ ↦ false) hs θ K g M,
            (∀ z X, B.translation z (hb.localVacuumVector hs X) =
              hb.localVacuumVector hs (localShift z X)) ∧
            HasGlueballVelocity (fun k ↦ M k squareDirections squareDirections) β a θ K ∧
            ∀ x, ∀ᵐ t ∂momentumMeasure 2, B.scalarFourier (B.energy x) t =
              M (fun j ↦ physicalMomentum t j) squareDirections squareDirections *
                B.scalarFourier x t := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_hopping μ R hT 2
  obtain ⟨x₁, hx₁, hx₁₀, Hx⟩ := exists_complete_glueball_band (hb := hb) (Q := Directions 2)
    (dir := id) (ori := fun _ ↦ false) hR hT (by rw [fundamentalCasimir_two]; norm_num)
      hx₀ hK hg fun {β a θ} ha hθ hθx hβ L _ hL ↦ by
        obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ β) hL ha hθ hθx (fun _ ↦ hβ) rfl
        exact ⟨_, Ψ, E, Φ, t, lam, h.toIsCovariantBand⟩
  refine ⟨b, C, o, hb, hR, x₁, K, g, hx₁, hK, hg, fun {β a θ} ha hθ hθx hβ ↦ ?_⟩
  obtain ⟨M, hM, hs, B, hB⟩ := Hx ha hθ hθx hβ
  obtain ⟨hF, hv⟩ := hM.dispersion_and_velocity ha hK.le hθ.le fun L _ hL ↦
    ⟨_, H (β := fun _ ↦ β) hL ha hθ (hθx.trans (mul_le_mul_of_nonneg_right hx₁₀ ha.le))
      (fun _ ↦ hβ) rfl⟩
  exact ⟨M, hF, hs, B, hB, hv, B.scalar_energy⟩

end LGT.YangMills

end
