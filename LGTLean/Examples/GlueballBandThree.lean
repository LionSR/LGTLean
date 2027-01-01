/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballOrientedBand

/-!
# Energies of the first band in SU(3) to second order

The magnetic coupling may vary from square to square on the hypercubic
torus. A finite Hermitian matrix, indexed by oriented squares, determines
all energies in the band up to an error of the third order in the
couplings, with a bound independent of the volume. This answers the
finite torus question on SU(3) in `mission.yaml`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Band

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem T b ev o c}
  {L D : ℕ} [NeZero L]

variable (hb) in
/-- The oriented band for `SU(3)`, whose electric energy is `16 a / 3`. -/
abbrev IsLinkBasis.IsGlueballBandThree (β : PlaquetteIndex L D → ℂ) (a θ K g : ℝ)
    {m : ℕ} (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ) (E : Fin (m + 1) → ℝ)
    (Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ) : Prop :=
  hb.IsOrientedBand β (16 / 3) a θ K g Ψ E Φ t

namespace IsLinkBasis.IsGlueballBandThree

export IsOrientedBand (mk)

end IsLinkBasis.IsGlueballBandThree

variable {β : PlaquetteIndex L D → ℂ} {a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsGlueballBandThree.isolated
    (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t) :
    PatternGap.IsIsolatedBand (invariantLinks b (hypercubicTorus L D))
      (fun x ↦ ∑ e, a * ev (x e))
      (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps)
      Ψ E Φ t (E 0 + a * (16 / 3 + g)) :=
  IsLinkBasis.IsOrientedBand.isolated h

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsGlueballBandThree.energy
    (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t) :
    ∀ k, k ≠ 0 → |E k - E 0 - a * (16 / 3)| ≤ a * (g / 2) :=
  IsLinkBasis.IsOrientedBand.energy h

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsGlueballBandThree.second_order
    (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t) :
    ∀ i j,
      ‖t i j - (if i = j then ((E 0 + a * (16 / 3) : ℝ) : ℂ) else 0) -
          glueballMatrixThree a β i j‖ ≤ K * (θ ^ 3 / a ^ 2) *
            Real.exp (-((hypercubicNeighbours L D).dist i.1.1 j.1.1 / 2)) := by
  simpa only [orientedCorrection, ↓reduceIte] using IsLinkBasis.IsOrientedBand.second_order h

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsGlueballBandThree.creation
    (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t) :
    ∃ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 1 ∧ ∀ (p : PlaquetteIndex L D) (z : ℂ), ‖z‖ ≤ 1 → ∀ i,
      ‖⟪Φ i, hb.magneticOperator z (hypercubicSquares L D p).2.steps (Ψ 0)⟫_ℂ -
          ζ * ⟪hb.orientedSquare i, hb.magneticOperator z (hypercubicSquares L D p).2.steps
            (ketL2 fun _ ↦ o)⟫_ℂ‖ ≤
        K * (θ / a) * Real.exp (-((hypercubicNeighbours L D).dist p.1 i.1.1 / 2)) :=
  IsLinkBasis.IsOrientedBand.creation h

omit [μ.IsMulLeftInvariant] in
/-- **Matching the energies with multiplicity.** The factor multiplying
the error depends on the dimension and the constants of the band. -/
theorem IsLinkBasis.IsGlueballBandThree.matching
    (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t)
    (hL : 5 ≤ L) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ (Ψ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
      (τ : PlaquetteIndex L D × Bool → ℝ), Orthonormal ℂ Ψ' ∧
      Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
      (∀ i x, ((∑ e, a * ev (x e) : ℝ) : ℂ) * Ψ' i x +
        (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
          τ i * Ψ' i x) ∧
      ∀ i, |τ i - (E 0 + a * (16 / 3)) - glueballShiftsThree a β i| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Plane D × Bool)) := by
  exact IsLinkBasis.IsOrientedBand.matching h hL hK hθ

end Band

section Family

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    {R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d}
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))}

/-- The basis of representation matrix elements may be chosen before
the volume and the magnetic couplings. -/
theorem exists_isGlueballBandThree (hT : IsColourBasis T)
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))}
    {C l : ι → ℝ} {o : Σ J, d J × d J} {M : ℕ} (hR : IsIrrepBasis R b)
    (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem
      T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3)))
    (hl : IsIrrepLabel b C l o.1 (fundamentalCasimir (Fin 3)) M) (D : ℕ) :
    ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ g ≤ 2 / 3 ∧
      ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ),
          hb.IsGlueballBandThree β a θ K g Ψ E Φ t := by
  have he : 4 * fundamentalCasimir (Fin 3) = 16 / 3 := by norm_num [fundamentalCasimir]
  have hc : fundamentalCasimir (Fin 3) / 2 = 2 / 3 := by norm_num [fundamentalCasimir]
  simpa only [he, hc] using exists_isOrientedBand (by decide) hT hR hb hl D

end Family

/-- **All energies of one SU(3) glueball through the second order.**
Let `θ` bound the magnetic couplings, which may depend on the square.
For `θ / a` sufficiently small, the ground state is followed by two
states per square, counted with multiplicity. Relative to the ground
energy plus `16 a / 3` their energies agree with the eigenvalues of
`glueballMatrixThree` to within `K' θ³ / a²`. The next spectral threshold
is at least `a (16/3 + g)` above the ground energy. The constants are
uniform over all volumes with side at least five.

The band is nonempty in dimension at least two. The indices of the
eigenvalues specify a matching with multiplicities, without an assignment
of momenta. -/
theorem exists_glueball_energies_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧ g ≤ 2 / 3 ∧
      ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < θ → θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ)
          (Ψ' : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (τ : PlaquetteIndex L D × Bool → ℝ),
          hb.IsGlueballBandThree β a θ K g Ψ E Φ t ∧ Orthonormal ℂ Ψ' ∧
          Submodule.span ℂ (Set.range Ψ') = Submodule.span ℂ (Set.range Φ) ∧
          (∀ i x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ' i x +
            (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ' i) x =
              τ i * Ψ' i x) ∧
          ∀ i, |τ i - (E 0 + a * (16 / 3)) - glueballShiftsThree a β i| ≤
            K' * (θ ^ 3 / a ^ 2) := by
  have he : 4 * fundamentalCasimir (Fin 3) = 16 / 3 := by norm_num [fundamentalCasimir]
  have hc : fundamentalCasimir (Fin 3) / 2 = 2 / 3 := by norm_num [fundamentalCasimir]
  simpa only [he, hc, orientedShifts_three] using
    exists_oriented_energies (by decide) μ R hT D

end LGT.YangMills
