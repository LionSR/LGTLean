/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMassOriented

/-!
# The mass gap of SU(3) in infinite volume through second order

For small positive `x/a` the finite-volume masses at magnetic
coefficient `-x` converge to the least nonzero point in the spectrum
of the generator on the gauge-invariant sector. The second order
formula for the torus thus holds on the infinite lattice, with the
same cubic remainder.

The mass is attained at zero momentum. The least Bloch energy
increases by an amount comparable with `(x²/a) ∑ μ, (1 - cos k_μ)`
at every real momentum. Near zero it is a simple root, separated
from the other roots by a positive multiple of `x²/a`.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Comparison

variable [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] {μ : Measure (specialUnitaryGroup (Fin 3) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin 3))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin 3)))} {ev : κ → ℝ} {o : κ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
    T b ev o (fundamentalCasimir (Fin 3))}
  {L D : ℕ} [NeZero L]
  {a x K g K' g' : ℝ} {m n : ℕ}
  {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
  {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
    ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}
  {Ψ' : Fin (n + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E' : Fin (n + 1) → ℝ}
  {Φ' : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  {t' : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- The basis used for translation covariance need not be the same as
the one used to compute the matrix elements through second order.
Compare the two lowest energies in the two descriptions. -/
theorem IsLinkBasis.IsCovariantBand.mass_three
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t lam)
    (h' : hb.IsGlueballBandThree (fun _ ↦ -(x : ℂ)) a x K' g' Ψ' E' Φ' t')
    (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 < x) (hxa : x ≤ a)
    (hK' : 0 < K') (hg' : g' ≤ 2 / 3) (hg : 0 < g)
    (hsm : K * (x / a) * (4 * fundamentalCasimir (Fin 3) + g) ≤ g / 2)
    (hsmall : 4 * (K * x) ≤ bandGap a (fundamentalCasimir (Fin 3)) g)
    {k : Fin (m + 1)} (hk : k ≠ 0) (hle : ∀ j, j ≠ 0 → E k ≤ E j) :
    |E k - E 0 - massThree D a x| ≤
      K' * (x ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  have hc : 4 * fundamentalCasimir (Fin 3) = 16 / 3 := by norm_num [fundamentalCasimir]
  refine h.mass_oriented (Ψ' := Ψ') (E' := E') (Φ' := Φ') (t' := t') (g' := g') ?_
    le_rfl hD hL ha (fun _ ↦ hx) (by rwa [abs_of_pos hx]) hx hK' (by linarith) hg hsm hsmall hk hle
  rw [hc]
  exact h'

end Comparison

/-- **The infinite-volume SU(3) mass is the energy of a glueball at rest.**
In dimension at least two, at fixed lattice spacing and sufficiently small positive
`x/a`, the least eigenvalue `F k` of the limiting Bloch matrix is in the physical spectrum.
Its minimum `r` is the mass gap and is attained precisely at reciprocal lattice vectors.
The tori realizing this limit have translation-invariant vacua. The Bloch energies exhaust
the nonzero spectrum below the threshold `a (4 c + g/2)`, where `c` is the fundamental Casimir.
The estimates in `HasQuadraticMinimum` give two-sided bounds for `F k - r` and a simple
lowest root near zero. They concern the eigenvalues of the Bloch matrices. They do not
assert that the infinite Hamiltonian has a normalizable eigenvector of energy `r`. -/
theorem exists_glueball_mass_at_rest_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ B K g : ℝ, 0 < x₀ ∧ 0 < B ∧ 0 < K ∧ 0 < g ∧
      ∀ {a x : ℝ}, 0 < a → 0 < x → x ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D
          (fundamentalCasimir (Fin 3)) a (-(x : ℂ)) (1 / 2)) (r : ℝ) (u : ℕ → ℝ)
          (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
          (F : (Fin D → ℝ) → ℝ),
          hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (-(x : ℂ)) a x K g (blochConstant K D) M ∧
          (∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
            (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (m + 1) → ℝ)
            (Φ : (Fin D → ZMod L) × Directions D × Bool →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
              ((Fin D → ZMod L) × Directions D × Bool) ℂ),
            hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t (fun _ ↦ 1)) ∧
          HasQuadraticMinimum M F (x ^ 2 / a / (576 * neighbourConstantThree D))
            (x ^ 2 / a * (2 * tailConstant D)) ∧ F 0 = r ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ),
            z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
          (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun μ ↦ k μ), z.im = 0 ∧
            ‖z - ((4 * a * fundamentalCasimir (Fin 3) : ℝ) : ℂ)‖ ≤
              a * min (min 1 (fundamentalCasimir (Fin 3))) (g / 4)) ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
            z = 0 ∨ (∃ k : Fin D → ℝ, z ∈ spectrum ℂ (M fun μ ↦ k μ)) ∨
              ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin 3) + g / 2) ≤ e) ∧
          0 < r ∧ (r : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ z.im = 0 ∧ r ≤ z.re) ∧
          (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (u i)) ∧ Tendsto u atTop (𝓝 r) ∧
          (∀ i, |u i - massThree D a x| ≤ B * (x ^ 3 / a ^ 2)) ∧
          |r - massThree D a x| ≤ B * (x ^ 3 / a ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, B, K, g, hx₀, hB, hK, hg, H⟩ :=
    exists_oriented_mass_at_rest le_rfl μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, B, K, g, hx₀, hB, hK, hg, ?_⟩
  intro a x ha hx hxa
  have h := H ha hx.ne' (fun _ ↦ hx) (by rwa [abs_of_pos hx])
  rw [abs_of_pos hx] at h
  exact h

/-- **The SU(3) mass through second order in infinite volume.**
Take the magnetic coefficient of each trace and its conjugate to be
`-x`. On the infinite lattice the least nonzero spectral point of the
generator on the gauge-invariant sector is the limit of the masses
on tori of sides `5, 6, …`. With the same constants on these tori and
in the limit, the error from `massThree D a x` is at most `B x³/a²`.
This is a strong-coupling statement at fixed lattice spacing. -/
theorem exists_glueball_mass_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ B : ℝ, 0 < x₀ ∧ 0 < B ∧
      ∀ {a x : ℝ}, 0 < a → 0 < x → x ≤ x₀ * a →
        ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin 3)) D
          (fundamentalCasimir (Fin 3)) a (-(x : ℂ)) (1 / 2)) (r : ℝ) (u : ℕ → ℝ),
          0 < r ∧ (r : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
          (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator, z = 0 ∨ z.im = 0 ∧ r ≤ z.re) ∧
          (∀ i, hb.IsTorusMass (i + 5) D a (-(x : ℂ)) (u i)) ∧ Tendsto u atTop (𝓝 r) ∧
          (∀ i, |u i - massThree D a x| ≤ B * (x ^ 3 / a ^ 2)) ∧
          |r - massThree D a x| ≤ B * (x ^ 3 / a ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, B, K, g, hx₀, hB, -, -, H⟩ :=
    exists_glueball_mass_at_rest_three μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, B, hx₀, hB, fun ha hx hxa ↦ ?_⟩
  obtain ⟨hs, r, u, M, F, -, -, -, -, -, -, -, h⟩ := H ha hx hxa
  exact ⟨hs, r, u, h⟩

end LGT.YangMills
