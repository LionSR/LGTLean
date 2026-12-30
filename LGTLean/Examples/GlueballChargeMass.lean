/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballCharge
import LGTLean.Examples.GlueballDispersion
import LGTLean.Examples.GlueballSectorMinima
import LGTLean.Examples.GlueballSeparation
import LGTLean.Models.YangMills.GlueballIsolated

/-!
# The charge conjugation eigenvalue at the physical mass

On a periodic lattice take the real uniform coefficient `-x`. For sufficiently
small nonzero `|x| / a`, the least excitation energy is attained at rest by a
state odd under charge conjugation in two dimensions with at least five
colours. In the other dimensions and colours covered here an even state
attains it. This statement at rest requires `x > 0` at three colours.
The expansion of both charge thresholds applies to either sign of `x`.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **Physical thresholds of both charge parities.** The constants work
simultaneously for all tori of period at least five. Each sector has a
normalized physical eigenstate minimizing its excitation energy, within
the stated cubic error of the explicit expansion. The lower threshold is
the mass. The assertion of a single translation-invariant mass line
requires `x > 0` at three colours. -/
theorem exists_glueball_charge_spectrum {N : ℕ} (hN : 3 ≤ N)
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
      IsIrrepBasis R b ∧ ∃ x₀ K' A B : ℝ, 0 < x₀ ∧ 0 < K' ∧ 0 < A ∧ 0 < B ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
      ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (e : ℝ)
        (Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (U : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →L[ℂ]
          ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (r : Bool → ℝ) (φ : Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)),
        IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U ∧
        U Ω = Ω ∧ (∀ w, relabelL2 (torusLinkShift w) Ω = Ω) ∧
        hb.HasTorusChargeMinima L D a (-(x : ℂ)) e Ω U r φ ∧
        (∀ s, |r s - 4 * a * fundamentalCasimir (Fin N) - parityThreshold N D a x s| ≤
          K' * (|x| ^ 3 / a ^ 2)) ∧
        ((N = 3 → 0 < x) → ∃ v : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
          hb.IsTorusMassPair L D a (-(x : ℂ)) (r (lightParity N D)) e Ω v ∧
          (∀ w, relabelL2 (torusLinkShift w) v = v) ∧
          U v = (bandSign (lightParity N D) : ℂ) • v ∧
          hb.HasTorusExcitationBounds L D a (-(x : ℂ)) (e + r (lightParity N D)) Ω v U
            (bandSign (lightParity N D)) (A * (x ^ 2 / a) / L ^ 2)
            (A * (x ^ 2 / a)) (B * (x ^ 2 / a) / L ^ 2)) := by
  classical
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool hN hT hR hb hl D
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  obtain ⟨y, hy, Hy⟩ := exists_coupling_bound N D (Fintype.card (Directions D × Bool))
    hc hK (lt_max_of_lt_left (by norm_num : (0 : ℝ) < 1)) hg
    (le_max_right 1 (blochConstant K D))
  have hA := orientedRestScale_pos hN hD hK
  let S := plaquetteSum D (Fintype.card (Directions D × Bool))
  have hs : 1 ≤ S := one_le_plaquetteSum _ _
  refine ⟨b, C, o, hb, hR, min (min x₀ y) (min 1 (orientedRestScale N D K)),
    K * S, glueballSeparationConstant N D g, glueballSeparationUpper D, by positivity,
    by positivity,
    glueballSeparationConstant_pos hN hD hg, glueballSeparationUpper_pos D, ?_⟩
  intro a x ha hx hxa L _ hL
  have hp := abs_pos.2 hx
  simp only [min_mul_of_nonneg _ _ ha.le, one_mul, le_min_iff] at hxa
  have hβ : ‖-(x : ℂ)‖ ≤ |x| := by simp
  obtain ⟨-, hsm, hsmall, -, -⟩ := Hy ha hp hxa.1.2 hβ
  have h1 : K * (|x| / a) ≤ 1 / 2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < 4 * fundamentalCasimir (Fin N) + g)
    linarith only [hsm, hc]
  have h2 : K * |x| ≤ 2 * a * fundamentalCasimir (Fin N) := by
    have hgap : bandGap a (fundamentalCasimir (Fin N)) g ≤
        a * (4 * fundamentalCasimir (Fin N)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
    linarith only [hsmall, hgap, mul_pos ha hc]
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ -(x : ℂ))
    hL ha hp hxa.1.1 (fun _ ↦ hβ) rfl
  obtain ⟨U, hU⟩ := hb.exists_isFieldConjugation (θ := specialUnitaryConj (Fin N))
    specialUnitaryHom_injective (hypercubicTorus L D) continuous_specialUnitaryConj
    surjective_specialUnitaryConj
  have hbound (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) : ‖-((s * x : ℝ) : ℂ)‖ ≤ |x| := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
    exact mul_le_of_le_one_left hp.le hs'
  obtain ⟨hΩ, hΦ⟩ := h.charge_eq_reverse hT hU hN hg ha h1 h2
    fun s hs hs' ↦ H hL ha hp hxa.1.1 (fun _ ↦ hbound s hs hs') rfl
  have he : lam = fun _ ↦ 1 := by
    funext w
    refine h.shift_phase_eq_one hc hg ha h1 h2 (fun s hs hs' ↦ ?_) w
    exact H hL ha hp hxa.1.1 (fun _ ↦ by
      simpa only [Complex.ofReal_mul, mul_neg] using hbound s hs hs') rfl
  subst lam
  obtain ⟨m, v, hmin, hest⟩ :=
    h.charge_minima hT hN hD hL ha hp hK hg hsm hsmall hU hΦ
  refine ⟨E 0, Ψ 0, U, m, v, hU, hΩ, fun w ↦ ?_, hmin, fun s ↦ ?_, fun hx' ↦ ?_⟩
  · simpa using h.shift_vacuum w
  · rw [mul_right_comm K S]
    exact hest s
  obtain ⟨r, φ, -, hpair, htr, hu⟩ := h.exists_charge_pair hT hN hD hL ha hx hx' hK
    hxa.2.1 hxa.2.2 hg hsm hsmall hΦ
  rw [hmin.eq_of_isTorusMassPair hpair hu]
  exact ⟨φ, hpair, fun w ↦ (htr w).2, hu,
    h.glueball_separation hT hN hD hL ha hx hx' hK hxa.2.1 hxa.2.2 hg hsm hsmall hU hΦ hpair⟩

/-- **Isolation of the physical mass on a torus.** The gap is attained on
a single line. On the orthogonal complement of this line and the vacuum,
the infimum of the energy above the mass level lies between `A` and `B`
times `x² / (a L²)`. In the opposite charge parity, orthogonality to
the vacuum alone gives a separation of at least `A x² / a`.
The bounds are on the physical operator domain. -/
theorem exists_isolated_glueball_charge {N : ℕ} (hN : 3 ≤ N)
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
      IsIrrepBasis R b ∧ ∃ x₀ A B : ℝ, 0 < x₀ ∧ 0 < A ∧ 0 < B ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → (N = 3 → 0 < x) → |x| ≤ x₀ * a →
      ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (r e : ℝ)
        (Ω φ : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (U : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →L[ℂ]
          ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)),
        0 < r ∧ hb.IsTorusMassPair L D a (-(x : ℂ)) r e Ω φ ∧
        (∀ w, relabelL2 (torusLinkShift w) Ω = Ω ∧ relabelL2 (torusLinkShift w) φ = φ) ∧
        IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U ∧
        U Ω = Ω ∧ U φ = (bandSign (lightParity N D) : ℂ) • φ ∧
        hb.HasTorusExcitationBounds L D a (-(x : ℂ)) (e + r) Ω φ U (bandSign (lightParity N D))
          (A * (x ^ 2 / a) / L ^ 2) (A * (x ^ 2 / a)) (B * (x ^ 2 / a) / L ^ 2) := by
  obtain ⟨b, C, o, hb, hR, x₀, K', A, B, hx₀, -, hA, hB, H⟩ :=
    exists_glueball_charge_spectrum hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, A, B, hx₀, hA, hB, ?_⟩
  intro a x ha hx hx' hxa L _ hL
  obtain ⟨e, Ω, U, r, φ, hC, hΩ, htr, hmin, -, hr⟩ := H ha hx hxa L hL
  obtain ⟨v, hpair, hv, hu, hsep⟩ := hr hx'
  exact ⟨r (lightParity N D), e, Ω, v, U, (hmin _).1, hpair,
    fun w ↦ ⟨htr w, hv w⟩, hC, hΩ, hu, hsep⟩

/-- **A physical pair at rest on the torus.** Both states are normalized and
translation invariant. Charge conjugation fixes the vacuum, and its eigenvalue
on the state attaining the gap is `bandSign (lightParity N D)`. -/
theorem exists_glueball_charge {N : ℕ} (hN : 3 ≤ N)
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
      IsIrrepBasis R b ∧ ∃ x₀ : ℝ, 0 < x₀ ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → (N = 3 → 0 < x) → |x| ≤ x₀ * a →
      ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (r e : ℝ)
        (Ω φ : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (U : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →L[ℂ]
          ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)),
        0 < r ∧ hb.IsTorusMassPair L D a (-(x : ℂ)) r e Ω φ ∧
        (∀ w, relabelL2 (torusLinkShift w) Ω = Ω ∧ relabelL2 (torusLinkShift w) φ = φ) ∧
        IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U ∧
        U Ω = Ω ∧ U φ = (bandSign (lightParity N D) : ℂ) • φ := by
  obtain ⟨b, C, o, hb, hR, x₀, A, B, hx₀, -, -, H⟩ :=
    exists_isolated_glueball_charge hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, hx₀, ?_⟩
  intro a x ha hx hx' hxa L _ hL
  obtain ⟨r, e, Ω, φ, U, hr, hpair, htr, hU, hΩ, hu, -⟩ := H ha hx hx' hxa L hL
  exact ⟨r, e, Ω, φ, U, hr, hpair, htr, hU, hΩ, hu⟩

end LGT.YangMills
