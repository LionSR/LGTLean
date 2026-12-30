/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballTrace
import LGTLean.Reduction.BlochCorner
import LGTLean.Models.YangMills.GlueballVacuumPhase
import LGTLean.Models.YangMills.GlueballMomentum

/-!
# Momentum dependence of SU(N) glueballs

For the dispersion problem of `mission.yaml`, take `N ≥ 3` and `D ≥ 2`.
We consider the untruncated Hamiltonian with uniform real magnetic
coefficient `x`. A second order calculation of the trace detects a change
of the energy levels with momentum. The lower bound at a momentum near
the corner of the Brillouin zone is independent of the period.

The conclusion concerns the first band as a whole. It allows degeneracies
and imposes no ordering on its levels.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- The sum of the energies has a quadratic minimum at rest. -/
structure HasGlueballMotion (N : ℕ) {D : ℕ} (a x K : ℝ)
    (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ) : Prop where
  expansion : HasGlueballTraceExpansion N a x K M
  pos : 0 < glueballTraceCoefficient N D / 2 * (x ^ 2 / a)
  lower (k : Fin D → ℝ) :
    glueballTraceCoefficient N D / 2 * (x ^ 2 / a) * momentumWeight k ≤
      (M (fun ν ↦ k ν)).trace.re - (M 0).trace.re

section Trace

variable {N D : ℕ} {a x K : ℝ}
    {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}

theorem HasGlueballTraceExpansion.motion (h : HasGlueballTraceExpansion N a x K M)
    (hN : 3 ≤ N) (hD : 2 ≤ D) (ha : 0 < a) (hx : x ≠ 0)
    (hsmall : glueballTraceError D * K * |x| ≤ glueballTraceCoefficient N D / 2 * a) :
    HasGlueballMotion N a x K M := by
  have hc := glueballTraceCoefficient_pos hN hD
  refine ⟨h, by positivity, fun k ↦ ?_⟩
  have he : glueballTraceError D * K * (|x| ^ 3 / a ^ 2) ≤
      glueballTraceCoefficient N D / 2 * (x ^ 2 / a) := by
    calc
      _ = glueballTraceError D * K * |x| * (x ^ 2 / a ^ 2) := by
        rw [pow_succ, sq_abs]
        ring
      _ ≤ glueballTraceCoefficient N D / 2 * a * (x ^ 2 / a ^ 2) :=
        mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = _ := by field_simp
  linarith only [(abs_le.1 (h k)).1, mul_le_mul_of_nonneg_right he (momentumWeight_nonneg k)]

/-- Every momentum away from rest modulo periods has a different
multiset of energies. -/
theorem HasGlueballMotion.roots_ne (h : HasGlueballMotion N a x K M)
    {k : Fin D → ℝ} (hk : ¬ ∀ ν, ∃ n : ℤ, (n : ℝ) * (2 * Real.pi) = k ν) :
    (M (fun ν ↦ k ν)).charpoly.roots ≠ (M 0).charpoly.roots := by
  have hw := (momentumWeight_nonneg k).lt_of_ne (Ne.symm (mt (momentumWeight_eq_zero_iff k).1 hk))
  have hs := sub_pos.1 ((mul_pos h.pos hw).trans_le (h.lower k))
  intro he
  rw [trace_eq_sum_roots_charpoly (M 0), trace_eq_sum_roots_charpoly, he] at hs
  exact lt_irrefl _ hs

/-- At one of the allowed momenta the change in the sum of the energies
is at least a fixed multiple of `x²/a` for all periods, including odd periods. -/
theorem HasGlueballMotion.exists_torus_momentum (h : HasGlueballMotion N a x K M)
    {L : ℕ} (hL : 2 ≤ L) (hD : 2 ≤ D) :
    ∃ k : Fin D → ℝ, IsTorusMomentum L (fun ν ↦ k ν) ∧
      (M (fun ν ↦ k ν)).charpoly.roots ≠ (M 0).charpoly.roots ∧
      glueballTraceCoefficient N D / 2 * (x ^ 2 / a) * D ≤
        (M (fun ν ↦ k ν)).trace.re - (M 0).trace.re := by
  obtain ⟨r, hr, χ, hχ⟩ := exists_addChar_cos_nonpos hL D
  let k : Fin D → ℝ := fun _ ↦ r
  have hw : (D : ℝ) ≤ momentumWeight k := by
    simp only [k, momentumWeight, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
      Fintype.card_fin]
    exact le_mul_of_one_le_right (by positivity) (by linarith)
  have hd : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  exact ⟨k, ⟨χ, hχ⟩, h.roots_ne (mt (momentumWeight_eq_zero_iff k).2 (hd.trans_le hw).ne'),
    (mul_le_mul_of_nonneg_left hw h.pos.le).trans (h.lower k)⟩

end Trace

section Bands

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin N))}

/-- For each period, a first band with the translation phase fixed and
a quantitative change of the sum of the energies with momentum. -/
def IsLinkBasis.HasGlueballMotionOnTori (hb : IsLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup T b ev o (fundamentalCasimir (Fin N)))
    (D : ℕ) (a x K g : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
    (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (E : Fin (m + 1) → ℝ)
    (Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ),
    m = Fintype.card ((Fin D → ZMod L) × Directions D × Bool) ∧
    hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1) ∧
    HasGlueballMotion N a x K (blochMatrix t) ∧
    ∀ j : Fin m, E 0 + 2 * a * fundamentalCasimir (Fin N) ≤ E j.succ ∧
      E j.succ + a * g / 2 ≤
        E 0 + (1 - K * (|x| / a)) * (a * (4 * fundamentalCasimir (Fin N) + g))

end Bands

/-- **Momentum dependence of the first band on every torus.** For
`N ≥ 3` and `D ≥ 2`, take a nonzero uniform real coefficient `x` with
`|x|/a` sufficiently small, independently of the period `L ≥ 5`. The
vacuum has trivial translation phase. The first band is separated from
it by at least `2 a C_F` and from the complementary lower bound by at
least `a g / 2`. At each nonzero momentum of the
torus the multiset of energies in the band differs from that at rest
(`HasGlueballMotion.roots_ne`), and the change in their sum is at least
of order `x²/a` somewhere (`HasGlueballMotion.exists_torus_momentum`). -/
theorem exists_glueball_motion {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          hb.HasGlueballMotionOnTori D a x K g := by
  classical
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  obtain ⟨b, C, l, o, hR, hb, hl⟩ := exists_isLinkBasis_irrep μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup specialUnitaryHom_injective R hT
      (hasLinkGap_specialUnitary hT)
  obtain ⟨x₀, K, g, hx₀, hK, hg, H⟩ := exists_isCovariantBand_bool hN hT hR hb hl D
  have hc : 0 < fundamentalCasimir (Fin N) := fundamentalCasimir_pos
  have hp := glueballTraceCoefficient_pos hN hD
  have he := glueballTraceError_nonneg D
  let y := glueballTraceCoefficient N D / 2 / (glueballTraceError D * K + 1)
  have hy : 0 < y := by unfold y; positivity
  let z := g / 2 / (K * (4 * fundamentalCasimir (Fin N) + g + 1))
  have hz : 0 < z := by unfold z; positivity
  refine ⟨b, C, o, hb, hR,
    min (min (min x₀ y) (min (1 / 2 / K) (2 * fundamentalCasimir (Fin N) / K))) z,
    K, g, by positivity, hK, hg, ?_⟩
  intro a x ha hx hxa L _ hL
  have hx' := abs_pos.2 hx
  simp only [min_mul_of_nonneg _ _ ha.le, le_min_iff] at hxa
  obtain ⟨hxa, hsep⟩ := hxa
  have hsmall : glueballTraceError D * K * |x| ≤ glueballTraceCoefficient N D / 2 * a := by
    refine le_trans (b := (glueballTraceError D * K + 1) * |x|) (by linarith) ?_
    rw [mul_comm, ← le_div_iff₀ (by positivity), mul_div_right_comm]
    exact hxa.1.2
  have hK₁ : K * (|x| / a) ≤ 1 / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ ha, mul_comm, ← le_div_iff₀ hK, mul_div_right_comm]
    exact hxa.2.1
  have hK₂ : K * |x| ≤ 2 * a * fundamentalCasimir (Fin N) := by
    rw [mul_comm, ← le_div_iff₀ hK, mul_right_comm (2 : ℝ) a, mul_div_right_comm]
    exact hxa.2.2
  have hβ : ‖(x : ℂ)‖ ≤ |x| := by simp
  obtain ⟨Ψ, E, Φ, t, lam, h⟩ := H (β := fun _ ↦ (x : ℂ)) hL ha hx' hxa.1.1 (fun _ ↦ hβ) rfl
  have hl : lam = fun _ ↦ 1 := by
    funext v
    refine h.shift_phase_eq_one hc hg ha hK₁ hK₂ (fun s hs₀ hs₁ ↦ ?_) v
    refine H hL ha hx' hxa.1.1 (fun _ ↦ ?_) rfl
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs₁).trans hβ
  refine ⟨_, Ψ, E, Φ, t, rfl, hl ▸ h,
    (h.trace_expansion hT hN hL ha hK.le).motion hN hD ha hx hsmall, fun j ↦ ?_⟩
  have hs : |x| * (K * (4 * fundamentalCasimir (Fin N) + g + 1)) ≤ g / 2 * a := by
    rw [← le_div_iff₀ (by positivity), mul_div_right_comm]
    exact hsep
  have heq : (1 - K * (|x| / a)) * (a * (4 * fundamentalCasimir (Fin N) + g)) =
      (a - K * |x|) * (4 * fundamentalCasimir (Fin N) + g) := by field_simp
  rw [heq]
  obtain ⟨h₁, h₂⟩ := abs_le.1 (h.energy j.succ (Fin.succ_ne_zero _))
  constructor <;> linarith only [hs, hK₂, h₁, h₂]

section States

variable {L D : ℕ} [NeZero L]

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ]
    {ι' : Type*} [Fintype ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin N))}
    {a x K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ}

/-- **A glueball at rest and one at nonzero momentum.** For the bands
of `exists_glueball_motion` the two translation characters are distinct
and the energy difference is bounded below independently of the period.
The two states need not belong to one simple branch. -/
theorem IsLinkBasis.IsCovariantBand.exists_glueball_pair
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t (fun _ ↦ 1))
    (hm : HasGlueballMotion N a x K (blochMatrix t)) (hL : 5 ≤ L) (hD : 2 ≤ D) :
    ∃ (χ : AddChar (Fin D → ZMod L) ℂ) (i j : Fin m), χ ≠ 1 ∧
      hb.HasMomentumLevel (fun _ ↦ (x : ℂ)) a Ψ (fun _ ↦ 1) 1 (E i.succ) ∧
      hb.HasMomentumLevel (fun _ ↦ (x : ℂ)) a Ψ (fun _ ↦ 1) χ (E j.succ) ∧
      E i.succ < E j.succ ∧
      glueballTraceCoefficient N D / 2 * (x ^ 2 / a) * D ≤
        Fintype.card (Directions D × Bool) * (E j.succ - E i.succ) := by
  let q : Directions D := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), Fin.mk_lt_mk.2 zero_lt_one⟩
  have : Nonempty (Directions D × Bool) := ⟨(q, false)⟩
  obtain ⟨k, ⟨χ, hk⟩, hne, hlow⟩ := hm.exists_torus_momentum (by omega : 2 ≤ L) hD
  have hz : ∀ ν, (1 : AddChar (Fin D → ZMod L) ℂ) (Pi.single ν 1) =
      Complex.exp (Complex.I * ((0 : Fin D → ℝ) ν : ℂ)) := fun _ ↦ by simp
  obtain ⟨i, j, hi, hj, hu⟩ := h.exists_momentum_difference hz hk
  have he : (fun ν ↦ ((0 : Fin D → ℝ) ν : ℂ)) = 0 := by ext; simp
  rw [he] at hu
  refine ⟨χ, i, j, ?_, hi, hj, ?_, hlow.trans hu⟩
  · intro hn
    subst χ
    have eq : (blochMatrix t fun ν ↦ k ν) = blochMatrix t 0 := by
      ext i j : 1
      rw [blochMatrix_eq_of_addChar _ hk, ← he, blochMatrix_eq_of_addChar _ hz]
    exact hne (congrArg (fun A ↦ A.charpoly.roots) eq)
  · have hd : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
    exact sub_pos.1 (pos_of_mul_pos_right ((mul_pos hm.pos hd).trans_le (hlow.trans hu))
      (by positivity))

end States

end LGT.YangMills
