/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMinimumThree
import LGTLean.Examples.GlueballGap

/-!
# The mass gap of `SU(3)` lattice gauge theory on a torus through second order

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Hamiltonian of pure `SU(3)` gauge theory on
the torus `(ℤ/L)^D`, acting on gauge-invariant states, with `D ≥ 2`, `L ≥ 5` and `0 < x ≤ x₀ a`.
The least energy above the vacuum of a state orthogonal to the vacuum is

    (16 / 3) a - x + c_D x² / a + O(x³ / a²),    c_D = massCoefficientThree D,

with an error constant independent of `L`, and it is attained at an eigenstate. The right side
without the error is `massThree D a x`. The linear term occurs for `SU(3)` only: there the
magnetic energy couples the two orientations of a plaquette at first order.

The states near the energy `16 a / 3` of one plaquette loop form a band, described by
`IsLinkBasis.IsGlueballBandThree`: the vacuum `Ψ 0`, the other eigenstates `Ψ k` with energies
`E k`, and the matrix `t` of `H` in a basis of oriented plaquettes, known to second order. The
proof uses the least eigenvalue of the second-order matrix, which belongs to the constant vector.

## Main results

* `LGT.YangMills.exists_glueball_gap_torus_three`: the theorem above.
* `LGT.YangMills.IsLinkBasis.IsGlueballBandThree.minimum_three`: the least energy of the band.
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

variable {a x θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- For `D ≥ 2`, `L ≥ 5` and `0 ≤ x ≤ a`, the least energy `E k`, `k ≠ 0`, of the band satisfies
`|E k - E 0 - massThree D a x| ≤ K (θ³ / a²) S`, with `S = plaquetteSum D (D (D - 1))`. -/
theorem IsLinkBasis.IsGlueballBandThree.minimum_three
    (h : hb.IsGlueballBandThree (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t)
    (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hK : 0 < K) (hθ : 0 < θ) :
    ∃ k, k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      |E k - E 0 - massThree D a x| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Plane D × Bool)) := by
  exact IsLinkBasis.IsOrientedBand.minimum_of_isLeast h hL hK hθ
    (isLeast_glueballShiftsThree (L := L) hD (by omega) ha hx hxa)

omit [μ.IsMulLeftInvariant] in
/-- If `g ≤ 2 / 3`, every energy of the band satisfies `E 0 < E k ≤ E 0 + a (16 / 3 + g)`. -/
theorem IsLinkBasis.IsGlueballBandThree.window
    {β : PlaquetteIndex L D → ℂ} (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t)
    (ha : 0 < a) (hg' : g ≤ 2 / 3) {k : Fin (m + 1)} (hk : k ≠ 0) :
    E 0 < E k ∧ E k ≤ E 0 + a * (16 / 3 + g) := by
  exact IsLinkBasis.IsOrientedBand.window h ha (by norm_num) (by linarith) hk

end Band

/-- **The mass gap of `SU(3)` on a torus through second order.** Let `D ≥ 2`. There are `x₀, K' > 0`
such that for all `L ≥ 5`, `a > 0` and `0 < x ≤ x₀ a`, the least energy above the vacuum of a
gauge-invariant state orthogonal to it is attained at an eigenstate of the band and differs from
`massThree D a x = 16 a / 3 - x + massCoefficientThree D · x² / a` by at most `K' x³ / a²`. -/
theorem exists_glueball_gap_torus_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧ g ≤ 2 / 3 ∧
      ∀ {L : ℕ} [NeZero L] {a x : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → 0 < x → x ≤ x₀ * a →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ),
          hb.IsGlueballBandThree (fun _ ↦ -(x : ℂ)) a x K g Ψ E Φ t ∧
          ∃ k, k ≠ 0 ∧ E 0 < E k ∧
            IsLeast (PatternGap.IsIsolatedBand.excitationEnergies
              (invariantLinks b (hypercubicTorus L D)) (fun y ↦ ∑ e, a * C (y e).1)
              (∑ p : PlaquetteIndex L D, hb.magneticOperator (-(x : ℂ))
                (hypercubicSquares L D p).2.steps) (Ψ 0) (E 0)) (E k - E 0) ∧
            |E k - E 0 - massThree D a x| ≤ K' * (x ^ 3 / a ^ 2) := by
  classical
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx, hK, hg, hg', H⟩ := exists_isGlueballBandThree hT hR hb hl D
  have hN := one_le_plaquetteSum D (Fintype.card (Plane D × Bool))
  refine ⟨b, C, o, hb, hR, min x₀ 1, K, K * plaquetteSum D (Fintype.card (Plane D × Bool)),
    g, by positivity, hK, by positivity, hg, hg', ?_⟩
  intro L _ a x m hL ha hx' hxa hm
  rw [min_mul_of_nonneg _ _ ha.le, one_mul, le_min_iff] at hxa
  have hβ : ‖-(x : ℂ)‖ ≤ x := by simp [abs_of_pos hx']
  obtain ⟨Ψ, E, Φ, t, h⟩ := H hL ha hx' hxa.1 (fun _ ↦ hβ) hm
  obtain ⟨k, hk, hle, hu⟩ := h.minimum_three hD hL ha hx'.le hxa.2 hK hx'
  obtain ⟨h0, h1⟩ := h.window ha hg' hk
  exact ⟨Ψ, E, Φ, t, h, k, hk, h0, h.isolated.isLeast_excitationEnergies
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hk hle h1,
    hu.trans_eq (by ring)⟩

end LGT.YangMills
