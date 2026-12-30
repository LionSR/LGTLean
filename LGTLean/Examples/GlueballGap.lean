/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMinimum
import LGTLean.Examples.GlueballOrientedBand
import LGTLean.Reduction.BandComparison

/-!
# The mass gap on the torus for four or more colours

The minimum of the second-order matrix determines the mass gap
up to a uniform cubic error. Both signs of the real coupling give
the same quadratic approximation. This continues the calculation
of the first band in `mission.yaml` on the full physical Hilbert space.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Band

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {L D : ℕ} [NeZero L]

variable {ε a θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- A least matrix shift gives an expansion of the least energy in the band,
with the error bound from the matching of all eigenvalues. -/
theorem IsLinkBasis.IsOrientedBand.minimum_of_isLeast
    {β : PlaquetteIndex L D → ℂ} {M : ℝ} (h : hb.IsOrientedBand β ε a θ K g Ψ E Φ t)
    (hL : 5 ≤ L) (hK : 0 < K) (hθ : 0 < θ)
    (hleast : IsLeast (Set.range (orientedShifts N a β)) (M - a * ε)) :
    ∃ k, k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      |E k - E 0 - M| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  obtain ⟨Ψ', τ, hΨ', hs, he, hτ⟩ := h.matching hL hK hθ
  have hr : Set.range τ = Set.range (fun j : Fin m ↦ E j.succ) :=
    range_energy_eq_of_span_eq
      (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _)
      hΨ' (h.isolated.orthonormal.comp Fin.succ (Fin.succ_injective _))
      he (fun j ↦ h.isolated.eigen j.succ) (hs.trans h.isolated.span_eq)
  obtain ⟨⟨i, hi⟩, hle⟩ := hleast
  have hm : τ i ∈ Set.range (fun j : Fin m ↦ E j.succ) := hr ▸ (Set.mem_range_self i)
  obtain ⟨j, hj⟩ := hm
  obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (Finset.univ.erase (0 : Fin (m + 1))) E
    ⟨j.succ, by simp⟩
  have hk0 := (Finset.mem_erase.1 hk).1
  refine ⟨k, hk0, fun l hl ↦ hk' l (by simp [hl]), abs_le.2 ⟨?_, ?_⟩⟩
  · obtain ⟨l, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hk0
    have hm' : E l.succ ∈ Set.range τ := by rw [hr]; exact ⟨l, rfl⟩
    obtain ⟨r, hr'⟩ := hm'
    have h1 := (abs_le.1 (hτ r)).1
    rw [hr'] at h1
    linarith [hle (Set.mem_range_self r)]
  · have h1 := (abs_le.1 (hτ i)).2
    rw [hi] at h1
    change E j.succ = τ i at hj
    linarith [hk' j.succ (by simp)]

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsOrientedBand.window
    {β : PlaquetteIndex L D → ℂ} (h : hb.IsOrientedBand β ε a θ K g Ψ E Φ t)
    (ha : 0 < a) (he : 0 < ε) (hg' : g ≤ ε / 8) {k : Fin (m + 1)} (hk : k ≠ 0) :
    E 0 < E k ∧ E k ≤ E 0 + a * (ε + g) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (h.energy k hk)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hg' ha.le]

/-- Energy through second order for uniform coupling `-x` on a torus
with `N ≥ 4` colours. -/
def massSecond (N D : ℕ) (a x : ℝ) : ℝ :=
  a * (4 * fundamentalCasimir (Fin N)) + parityLower N D (lightParity N D) * (x ^ 2 / a)

omit [μ.IsMulLeftInvariant] in
theorem IsLinkBasis.IsOrientedBand.minimum {x : ℝ}
    (h : hb.IsOrientedBand (fun _ ↦ -(x : ℂ)) (4 * fundamentalCasimir (Fin N)) a θ K g Ψ E Φ t)
    (hN : 4 ≤ N) (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a)
    (hK : 0 < K) (hθ : 0 < θ) :
    ∃ k, k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      |E k - E 0 - massSecond N D a x| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  refine h.minimum_of_isLeast hL hK hθ ?_
  rw [orientedShifts_eq hN, massSecond, add_sub_cancel_left]
  exact isLeast_glueballShifts hN hD (by omega) ha x

end Band

/-- **The mass gap of SU(N) through second order for N ≥ 4.**
At either sign of the uniform coefficient `-x`, the least excitation
energy is `massSecond N D a x` to within `K' |x|³ / a²`. It is attained
by a physical eigenstate. The constants can depend on the number of
colours and the spatial dimension and are uniform over sides `L ≥ 5`. -/
theorem exists_glueball_gap_torus {N : ℕ} (hN : 4 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K K' g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < K' ∧ 0 < g ∧
        g ≤ fundamentalCasimir (Fin N) / 2 ∧
      ∀ {L : ℕ} [NeZero L] {a x : ℝ} {m : ℕ},
        5 ≤ L → 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
        m = Fintype.card (PlaquetteIndex L D × Bool) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ)
          (Φ : PlaquetteIndex L D × Bool →
            ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ),
          hb.IsOrientedBand (fun _ ↦ -(x : ℂ)) (4 * fundamentalCasimir (Fin N))
            a |x| K g Ψ E Φ t ∧
          ∃ k, k ≠ 0 ∧ E 0 < E k ∧
            IsLeast (PatternGap.IsIsolatedBand.excitationEnergies
              (invariantLinks b (hypercubicTorus L D)) (fun y ↦ ∑ e, a * C (y e).1)
              (∑ p : PlaquetteIndex L D, hb.magneticOperator (-(x : ℂ))
                (hypercubicSquares L D p).2.steps) (Ψ 0) (E 0)) (E k - E 0) ∧
            |E k - E 0 - massSecond N D a x| ≤ K' * (|x| ^ 3 / a ^ 2) := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx, hK, hg, hg', H⟩ := exists_isOrientedBand (by omega) hT hR hb hl D
  have hsum := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  refine ⟨b, C, o, hb, hR, x₀, K, K * plaquetteSum D (Fintype.card (Directions D × Bool)),
    g, by positivity, hK, by positivity, hg, hg', ?_⟩
  intro L _ a x m hL ha hx' hxa hm
  have hβ : ‖-(x : ℂ)‖ ≤ |x| := by simp
  have hθ := abs_pos.2 hx'
  obtain ⟨Ψ, E, Φ, t, h⟩ := H hL ha hθ hxa (fun _ ↦ hβ) hm
  obtain ⟨k, hk, hle, hu⟩ := h.minimum hN hD hL ha hK hθ
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨h0, h1⟩ := h.window ha (by positivity) (by linarith) hk
  exact ⟨Ψ, E, Φ, t, h, k, hk, h0, h.isolated.isLeast_excitationEnergies
    (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _) hk hle h1,
    hu.trans_eq (by ring)⟩

end LGT.YangMills
