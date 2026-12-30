/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSpeed
import LGTLean.Models.YangMills.GlueballCount

/-!
# Many physical SU(N) states in every small window

Put `r = x²/a` and let `o` be the opposite exchange. There is a
rest energy `e₀` such that every interval of width `w` in
`[e₀ + o r, e₀ + 3 o r]` contains at least `c L^D w/r` states,
provided `w ≥ C r/L`. We may choose the states with distinct
translation characters. The constants are independent of the
couplings and the period. The energy `e₀` can depend on both.

The trace forces a rise along a diagonal. A first moment bound on
the hopping then permits an actual count on the momentum grid.
This result concerns finite tori and the untruncated gauge theory.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

section Torus

variable {L D : ℕ} [NeZero L]

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin N))}
    {a x K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- The same Lipschitz bound as in infinite volume holds for the
ordered roots of the torus matrix at arbitrary real momenta. -/
theorem IsLinkBasis.IsCovariantBand.exists_lipschitz_levels
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (ha : 0 < a) (hK : 0 < K) (hL : 5 ≤ L) :
    ∃ F, IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ blochMatrix t fun ν ↦ k ν) F ∧
      ∀ p q i, |F p i - F q i| ≤ glueballSpeedBound D K * (x ^ 2 / a) * dist p q := by
  have : Fact (1 < L) := ⟨by omega⟩
  have hm (p : Fin D → ℝ) : (blochMatrix t fun ν ↦ p ν).IsHermitian :=
    isHermitian_blochMatrix h.isHermitian h.shift_matrix (fun _ ↦ Complex.ofReal_im _)
  have he := norm_blochMatrix_sub_blochMatrix_le (M := K * (x ^ 2 / a)) (by positivity)
    (fun z hz ↦ h.norm_hop_le hN hL hz)
  have hs : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨F, hF, hl⟩ := exists_orderedBlochSpectrum_of_lipschitz hm
    (A := 8 * D * distanceSum D (1 / 8) * (K * (x ^ 2 / a))) (by positivity) he
  refine ⟨F, hF, fun p q i ↦ ?_⟩
  convert hl p q i using 1
  unfold glueballSpeedBound
  ring

/-- Count actual gauge invariant eigenstates by sampling the level
whose rise to the zone corner is at least the mean rise. -/
theorem IsLinkBasis.IsCovariantBand.has_glueball_windows
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t lam)
    (ht : HasGlueballMotion N a x K (blochMatrix t))
    (hN : 3 ≤ N) (hD : 2 ≤ D) (ha : 0 < a) (hx : x ≠ 0) (hK : 0 < K) (hL : 5 ≤ L)
    {V : ℝ} (hV : 0 < V) (hle : glueballSpeedBound D K ≤ V) :
    hb.HasWindowCount (fun _ ↦ (x : ℂ)) a Ψ E lam (oppositeExchange N * (x ^ 2 / a))
      (V * (x ^ 2 / a)) := by
  have : NeZero D := ⟨by omega⟩
  obtain ⟨F, hF, hl⟩ := h.exists_lipschitz_levels hN ha hK hL
  obtain ⟨i, hi⟩ := ht.exists_rise hD hF
  refine h.hasWindowCount (F := fun k ↦ F k i)
    (fun k ↦ (hF.mem_iff k _).2 ⟨i, rfl⟩) (by positivity) ?_ ?_
  · intro p q
    exact (hl p q i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (by positivity)) dist_nonneg)
  · rwa [← mul_assoc]

end Torus

/-- **Physical level counts on finite tori.** With `o = oppositeExchange N`
and `r = x²/a` the fraction per site guaranteed in every eligible
window of width `w` is at least `(o/(4π V))^(D-1) w/(8π V r)`.
The threshold for the width is `4π V r/L`. -/
theorem exists_glueball_windows {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g V : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧ 0 < V ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
            (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (E : Fin (m + 1) → ℝ)
            (Φ : (Fin D → ZMod L) × Directions D × Bool →
              ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
            (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
              ((Fin D → ZMod L) × Directions D × Bool) ℂ),
            m = Fintype.card ((Fin D → ZMod L) × Directions D × Bool) ∧
            hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1) ∧
            HasGlueballMotion N a x K (blochMatrix t) ∧
            (∀ j : Fin m, E 0 + 2 * a * fundamentalCasimir (Fin N) ≤ E j.succ ∧
              E j.succ + a * g / 2 ≤
                E 0 + (1 - K * (|x| / a)) * (a * (4 * fundamentalCasimir (Fin N) + g))) ∧
            hb.HasWindowCount (fun _ ↦ (x : ℂ)) a Ψ E (fun _ ↦ 1)
              (oppositeExchange N * (x ^ 2 / a)) (V * (x ^ 2 / a)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ := exists_glueball_motion hN μ R hT hD
  let V := 1 + glueballSpeedBound D K
  have hV : 0 < V := by
    have : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun _ ↦ by positivity
    unfold V glueballSpeedBound
    positivity
  refine ⟨b, C, o, hb, hR, x₀, K, g, V, hx₀, hK, hg, hV, ?_⟩
  intro a x ha hx hxa L _ hL
  obtain ⟨m, Ψ, E, Φ, t, hm, ht, h, hgap⟩ := H ha hx hxa L hL
  exact ⟨m, Ψ, E, Φ, t, hm, ht, h, hgap,
    ht.has_glueball_windows h hN hD ha hx hK hL hV (le_add_of_nonneg_left zero_le_one)⟩

end LGT.YangMills
