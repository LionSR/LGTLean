/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMinimumThree
import LGTLean.Reduction.BandComparison

/-!
# The first excitation of SU(3) on a torus

On tori of any dimension at least two the lowest energy above the
vacuum has a second order expansion with a uniform cubic remainder.
We work with the same physical subspace and electric operator domain
as in `GlueballBandThree`. We retain the bounds for every other
state in the band and for its orthogonal complement.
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
  {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c}
  {L D : ℕ} [NeZero L]

variable {a x θ K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : PlaquetteIndex L D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix (PlaquetteIndex L D × Bool) (PlaquetteIndex L D × Bool) ℂ}

omit [μ.IsMulLeftInvariant] in
/-- There is an excited state of least energy. It agrees with the
constant row sum to third order, with the same error bound as for the
ordered eigenvalues. -/
theorem IsLinkBasis.IsGlueballBandThree.minimum_three
    (h : hb.IsGlueballBandThree (fun _ ↦ -(x : ℂ)) a θ K g Ψ E Φ t)
    (hD : 2 ≤ D) (hL : 5 ≤ L) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hK : 0 < K) (hθ : 0 < θ) :
    ∃ k, k ≠ 0 ∧ (∀ j, j ≠ 0 → E k ≤ E j) ∧
      |E k - E 0 - massThree D a x| ≤
        K * (θ ^ 3 / a ^ 2) * plaquetteSum D (Fintype.card (Directions D × Bool)) := by
  obtain ⟨Ψ', τ, hΨ', hs, he, hτ⟩ := h.matching hL hK hθ
  have hr : Set.range τ = Set.range (fun j : Fin m ↦ E j.succ) :=
    range_energy_eq_of_span_eq
      (isSelfAdjoint_sum _ fun p _ ↦ hb.isSelfAdjoint_magneticOperator _ _)
      hΨ' (h.isolated.orthonormal.comp Fin.succ (Fin.succ_injective _))
      he (fun j ↦ h.isolated.eigen j.succ) (hs.trans h.isolated.span_eq)
  obtain ⟨⟨i, hi⟩, hle⟩ := isLeast_glueballShiftsThree (L := L) hD (by omega) ha hx hxa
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
theorem IsLinkBasis.IsGlueballBandThree.window
    {β : PlaquetteIndex L D → ℂ} (h : hb.IsGlueballBandThree β a θ K g Ψ E Φ t)
    (ha : 0 < a) (hg' : g ≤ 2 / 3) {k : Fin (m + 1)} (hk : k ≠ 0) :
    E 0 < E k ∧ E k ≤ E 0 + a * (16 / 3 + g) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (h.energy k hk)
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hg' ha.le]

end Band

/-- **The SU(3) mass gap on the torus to second order.**
The coefficient of each trace and its conjugate is `-x`. The lowest
energy in the orthogonal complement of the vacuum, measured from the
vacuum, is `16 a / 3 - x + massCoefficientThree D * x² / a` up to a
uniform cubic error. The minimum is over the operator domain in the
physical Hilbert space, and is attained by an eigenstate. -/
theorem exists_glueball_gap_torus_three [MeasurableSpace (specialUnitaryGroup (Fin 3) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin 3) ℂ)] (μ : Measure (specialUnitaryGroup (Fin 3) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin 3) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 3))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin 3)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin 3))),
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
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx, hK, hg, hg', H⟩ := exists_isGlueballBandThree hT hR hb hl D
  have hN := one_le_plaquetteSum D (Fintype.card (Directions D × Bool))
  refine ⟨b, C, o, hb, hR, min x₀ 1, K, K * plaquetteSum D (Fintype.card (Directions D × Bool)),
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
