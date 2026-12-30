/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballSpeed
import LGTLean.Reduction.BlochSlopes

/-!
# Directional derivatives of glueball energies

For the untruncated SU(N) model with N ≥ 3 and a small uniform real
magnetic coefficient, the scale of the variation in every direction
is `x² / a`. We locate a rise on one ordered level, uniformly for
parallel lines through a neighbourhood of rest. On each line the
set of momenta with positive derivative of this order has length
bounded below independently of the coupling. Only a statement about
the ordered spectral values is intended.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

private theorem two_le_momentumWeight {D : ℕ} [NeZero D] {v : Fin D → ℝ} (hv : ‖v‖ = 1) :
    2 ≤ momentumWeight (Real.pi • v) := by
  obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i ↦ ‖v i‖₊)
  rw [Pi.norm_def, he] at hv
  have ha : |v i| = 1 := hv
  refine le_trans ?_ (Finset.single_le_sum (f := fun i ↦ 1 - Real.cos ((Real.pi • v) i))
    (fun j _ ↦ sub_nonneg.2 (Real.cos_le_one _)) hi)
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 ha with h | h <;> simp [h] <;> norm_num

/-- In every direction one ordered level has a uniformly positive
directional derivative on a set of uniformly positive length. The
direction uses the maximum norm, so `π v` reaches the zone boundary. -/
theorem HasGlueballMotion.exists_speeds {N D : ℕ} {a x K V : ℝ}
    {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
    {F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ}
    (h : HasGlueballMotion N a x K M) (hN : 3 ≤ N) (hD : 2 ≤ D)
    (ha : 0 < a) (hx : x ≠ 0) (hV : 0 < V)
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hl : ∀ k k' i, |F k i - F k' i| ≤ V * (x ^ 2 / a) * dist k k')
    (v : Fin D → ℝ) (hv : ‖v‖ = 1) :
    ∃ i, ∀ k : Fin D → ℝ, ‖k‖ ≤ (oppositeExchange N / D) / V →
      (oppositeExchange N / D) / V ≤
        volume.real ({s | oppositeExchange N / D * (x ^ 2 / a) / Real.pi <
          deriv (fun u : ℝ ↦ F (k + u • v) i) s} ∩ Set.Ioc 0 Real.pi) := by
  have : NeZero D := ⟨by omega⟩
  have hq : Nonempty (Directions D × Bool) := Fintype.card_pos_iff.1 (by
    rw [card_oriented_directions]
    exact Nat.mul_pos (by omega) (by omega))
  have hd : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have ho : 0 < oppositeExchange N :=
    (parallelExchange_pos hN).trans (parallelExchange_lt_oppositeExchange hN)
  have hr : 0 < x ^ 2 / a := div_pos (sq_pos_of_ne_zero hx) ha
  refine hF.exists_measure_deriv_ge hr hV (div_pos ho hd) hl hv ?_
  have hz : (fun i ↦ ((0 : Fin D → ℝ) i : ℂ)) = 0 := by ext; simp
  rw [hz]
  refine le_trans ?_ (h.lower (Real.pi • v))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (two_le_momentumWeight hv)
    (mul_nonneg (div_nonneg (glueballTraceCoefficient_pos hN hD).le (by norm_num)) hr.le))
  rw [card_oriented_directions, Nat.cast_mul, glueballTraceCoefficient]
  field_simp
  exact le_of_eq (by ring)

/-- **The speed scale of the ordered SU(N) glueball levels.** In
every direction at least one of the physical energies varies at
speed of order `x² / a` on a set of positive length. The level may
depend on direction and coupling. The upper bound holds for every
level on all of momentum space. This concerns the first band in
infinite volume and uses no truncation of the links. -/
theorem exists_glueball_speeds {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K V g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < V ∧ 0 < g ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
               (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2))
            (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ)
            (F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ),
            hb.HasGlueballMotionOnTori D a x K g ∧
            hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g (blochConstant K D) M ∧
            HasGlueballMotion N a x K M ∧
            (∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun ν ↦ k ν), z.im = 0 ∧
              ‖z - ((4 * a * fundamentalCasimir (Fin N) : ℝ) : ℂ)‖ ≤
                a * min (min 1 (fundamentalCasimir (Fin N))) (g / 4)) ∧
            IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F ∧
            (∀ k i, (F k i : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator) ∧
            (∀ z ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator,
              z = 0 ∨ (∃ k i, (F k i : ℂ) = z) ∨
                ∃ e : ℝ, z = e ∧ a * (4 * fundamentalCasimir (Fin N) + g / 2) ≤ e) ∧
            (∀ k k' i, |F k i - F k' i| ≤ V * (x ^ 2 / a) * dist k k') ∧
            ∀ v : Fin D → ℝ, ‖v‖ = 1 → ∃ i, ∀ k : Fin D → ℝ,
              ‖k‖ ≤ (oppositeExchange N / D) / V →
              (oppositeExchange N / D) / V ≤
                volume.real ({s | oppositeExchange N / D * (x ^ 2 / a) / Real.pi <
                  deriv (fun u : ℝ ↦ F (k + u • v) i) s} ∩ Set.Ioc 0 Real.pi) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_motion_infinite hN μ R hT hD
  let V := 1 + glueballSpeedBound D K
  have hV : 0 < V := by
    have : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun _ ↦ by positivity
    unfold V glueballSpeedBound
    positivity
  refine ⟨b, C, o, hb, hR, x₀, K, V, g, hx₀, hK, hV, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨ht, M, hM, hm, hbnd, hs, hspec, hout⟩ := H ha hx hxa
  let c := fundamentalCasimir (Fin N)
  let r := a * min (min 1 c) (g / 4)
  have he (k : Fin D → ℝ) (z : ℂ) (hz : z ∈ spectrum ℂ (M fun ν ↦ k ν)) :
      z.re ∈ Set.Icc (4 * a * c - r) (4 * a * c + r) := by
    have hu := (Complex.abs_re_le_norm _).trans (hbnd k z hz).2
    rw [Complex.sub_re, Complex.ofReal_re, abs_le] at hu
    change -r ≤ z.re - 4 * a * c ∧ z.re - 4 * a * c ≤ r at hu
    constructor <;> linarith only [hu.1, hu.2]
  obtain ⟨F, hF⟩ := ht.exists_levels hM he
  have hl (k k') (i) : |F k i - F k' i| ≤ V * (x ^ 2 / a) * dist k k' := by
    refine (ht.le_speedBound hM hN ha hK hF k k' i).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (by positivity)) dist_nonneg
  refine ⟨hs, M, F, ht, hM, hm, hbnd, hF, fun k i ↦ ?_, fun z hz ↦ ?_, hl,
    hm.exists_speeds hN hD ha hx hV hF hl⟩
  · exact hspec k _ ((hF.mem_iff k _).2 ⟨i, rfl⟩)
  · rcases hout z hz with h | ⟨k, hk⟩ | h
    · exact .inl h
    · exact .inr (.inl ⟨k, (hF.mem_iff k z).1 hk⟩)
    · exact .inr (.inr h)

end LGT.YangMills
