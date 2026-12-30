/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballMotionInfinite
import LGTLean.Reduction.BlochLevels

/-!
# An interval in the physical spectrum for SU(N)

For the dispersion problem of `mission.yaml` we take `N ≥ 3` and `D ≥ 2`.
The ordered levels of the Bloch matrix give compact intervals of
energies. Comparing the trace at rest with its value at the corner
`(π, …, π)` gives a lower bound for the length of at least one of
these intervals. Neither a gap between consecutive levels within
the band nor a choice of eigenvectors at crossings is required.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- There are `D(D-1)` choices of a plane and an orientation. -/
theorem card_oriented_directions (D : ℕ) :
    Fintype.card (Directions D × Bool) = D * (D - 1) := by
  have hc (q : Directions D) :
      ∑ μ : Fin D, (if μ = q.val.1 ∨ μ = q.val.2 then 1 else 0 : ℕ) = 2 := by
    have he : Finset.univ.filter (fun μ ↦ μ = q.val.1 ∨ μ = q.val.2) =
        ({q.val.1, q.val.2} : Finset (Fin D)) := by
      ext μ
      simp
    rw [← Finset.sum_filter, he, Finset.sum_const, Finset.card_pair q.property.ne]
    rfl
  calc
    _ = ∑ q : Directions D, ∑ μ : Fin D,
        (if μ = q.val.1 ∨ μ = q.val.2 then 1 else 0 : ℕ) := by
      simp [hc]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.card_filter, card_directions_containing]
      simp

section Width

variable {N D : ℕ} {a x K : ℝ}
    {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}
    {E : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ}

/-- The rise of some ordered level from rest to the zone corner is
at least `4 o_N x²/a`, where `o_N` is the opposite exchange. The factor
`D(D-1)` in the trace comparison cancels the number of levels. -/
theorem HasGlueballMotion.exists_rise (h : HasGlueballMotion N a x K M)
    (hD : 2 ≤ D) (hE : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun ν ↦ k ν) E) :
    ∃ i, 4 * oppositeExchange N * (x ^ 2 / a) ≤ E (fun _ ↦ Real.pi) i - E 0 i := by
  let k : Fin D → ℝ := fun _ ↦ Real.pi
  have hd : 0 < D * (D - 1) := Nat.mul_pos (by omega) (by omega)
  have hc : 0 < Fintype.card (Directions D × Bool) := by rwa [card_oriented_directions]
  have : Nonempty (Directions D × Bool) := Fintype.card_pos_iff.1 hc
  obtain ⟨i, hi, -⟩ := hE.exists_interval 0 k
  have hz : (fun ν ↦ ((0 : Fin D → ℝ) ν : ℂ)) = 0 := by ext; simp
  rw [hz] at hi
  have hw : momentumWeight k = 2 * D := by
    simp [momentumWeight, k, nsmul_eq_mul]
    ring
  refine ⟨i, le_of_mul_le_mul_left (le_trans ?_ ((h.lower k).trans hi)) (Nat.cast_pos.2 hc)⟩
  rw [hw, card_oriented_directions, Nat.cast_mul, glueballTraceCoefficient]
  exact le_of_eq (by ring)

end Width

section Band

variable {N D : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ]
    {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))}
    {ι : Type*} {d : ι → Type*}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))} {C : ι → ℝ}
    {o : Σ J, d J × d J}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))}
    {a x K g K' : ℝ} {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}

/-- **Continuous ordered levels in the thermodynamic limit.** The
Hermitian representatives of the limiting matrix need only be known
pointwise. -/
theorem IsLinkBasis.HasGlueballMotionOnTori.exists_levels
    (h : hb.HasGlueballMotionOnTori D a x K g)
    (hM : hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g K' M)
    {l u : ℝ} (hbnd : ∀ k : Fin D → ℝ, ∀ z ∈ spectrum ℂ (M fun ν ↦ k ν),
      z.re ∈ Set.Icc l u) :
    ∃ E, IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun ν ↦ k ν) E := by
  refine exists_orderedBlochSpectrum hM.continuous (hM.exists_isHermitian ?_) hbnd
  intro L _ hL
  obtain ⟨m, Ψ, E, Φ, t, -, h, -, -⟩ := h L hL
  exact ⟨m, Ψ, E, Φ, t, _, h⟩

end Band

/-- **The first band is a union of compact intervals, one of positive
length.** For the untruncated SU(N) model with a small uniform nonzero
real magnetic coefficient, the physical energies strictly between `0` and
`a (4 C_F + g/2)` form the union of `D(D-1)` possibly overlapping intervals.
One has length at least `x² / (a C_F (2 N² - 1))`. This is a statement
about the spectral set. It makes no assertion about spectral type. -/
theorem exists_glueball_intervals {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ g : ℝ, 0 < x₀ ∧ 0 < g ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
               (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2))
            (l u : Fin (D * (D - 1)) → ℝ),
            (∀ i, 3 * a * fundamentalCasimir (Fin N) ≤ l i ∧ l i ≤ u i ∧
              u i ≤ 4 * a * fundamentalCasimir (Fin N) + a * g / 4) ∧
            (∀ e : ℝ, 0 < e → e < a * (4 * fundamentalCasimir (Fin N) + g / 2) →
              ((e : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ↔
                ∃ i, e ∈ Set.Icc (l i) (u i))) ∧
            ∃ i, 4 * oppositeExchange N * (x ^ 2 / a) ≤ u i - l i := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_motion_infinite hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, g, hx₀, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨ht, M, hM, hm, hbnd, hs, hspec, hout⟩ := H ha hx hxa
  let c := fundamentalCasimir (Fin N)
  have he (k : Fin D → ℝ) (z : ℂ) (hz : z ∈ spectrum ℂ (M fun ν ↦ k ν)) :
      z.re ∈ Set.Icc (3 * a * c) (4 * a * c + a * g / 4) := by
    have hu := (Complex.abs_re_le_norm _).trans (hbnd k z hz).2
    rw [Complex.sub_re, Complex.ofReal_re] at hu
    have h₁ := (abs_le.1 hu).1
    have h₂ := (abs_le.1 hu).2
    have h₃ : min (min 1 c) (g / 4) ≤ c := (min_le_left _ _).trans (min_le_right _ _)
    have h₄ : min (min 1 c) (g / 4) ≤ g / 4 := min_le_right _ _
    constructor
    · linarith only [h₁, mul_le_mul_of_nonneg_left h₃ ha.le]
    · linarith only [h₂, mul_le_mul_of_nonneg_left h₄ ha.le]
  obtain ⟨E, hE⟩ := ht.exists_levels hM he
  obtain ⟨l, u, hlu, hr, hiff⟩ := hE.exists_intervals (fun k n ↦ by
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_intCast] using hM.periodic (fun ν ↦ k ν) n)
  have hi (i : Fin (Fintype.card (Directions D × Bool))) (e : ℝ)
      (hei : e ∈ Set.Icc (l i) (u i)) :
      e ∈ Set.Icc (3 * a * c) (4 * a * c + a * g / 4) := by
    obtain ⟨k, hk⟩ := (hiff e).2 ⟨i, hei⟩
    exact he k _ hk
  refine ⟨hs, ?_⟩
  rw [← card_oriented_directions]
  refine ⟨l, u, fun i ↦ ⟨(hi i _ (Set.left_mem_Icc.2 (hlu i))).1, hlu i,
    (hi i _ (Set.right_mem_Icc.2 (hlu i))).2⟩, fun e he₀ he₁ ↦ ?_, ?_⟩
  · rw [← hiff]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ hspec k _ hk⟩
    rcases hout _ h with hz | hk | ⟨r, hr, hle⟩
    · exact absurd (Complex.ofReal_eq_zero.1 hz) he₀.ne'
    · exact hk
    · exact absurd ((Complex.ofReal_injective hr).symm ▸ hle) (not_le.2 he₁)
  · obtain ⟨i, hi⟩ := hm.exists_rise hD hE
    have hx (k) : E k i ∈ Set.Icc (l i) (u i) := by
      rw [← hr]
      exact ⟨k, rfl⟩
    exact ⟨i, hi.trans (sub_le_sub (hx _).2 (hx _).1)⟩

end LGT.YangMills
