/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballIntervals
import LGTLean.Models.YangMills.BlochVariation

/-!
# The momentum scale of the SU(N) glueball energies

The first order of the magnetic interaction acts within each site.
Consequently the ordered levels are Lipschitz with constant of order
`x² / a`, even when there is a first-order splitting. The trace
calculation gives a matching lower bound on the variation of at least
one of them. We work on the original links without a representation
cutoff and allow either sign of the real magnetic coefficient.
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

/-- Moving from one site to another costs at least two magnetic
insertions. The first-order estimate therefore bounds the hopping
itself off the diagonal in position. -/
theorem IsLinkBasis.IsCovariantBand.norm_hop_le
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hL : 5 ≤ L) {z w : Fin D → ZMod L} (hzw : z ≠ w)
    (i j : Directions D × Bool) :
    ‖t (z, i) (w, j)‖ ≤ K * (x ^ 2 / a) *
      Real.exp (-((hypercubicNeighbours L D).dist z w / 4)) := by
  have he := hb.firstForm_at_origin hN (by omega) (fun _ ↦ (x : ℂ)) z w i j
  dsimp only at he
  rw [ite_eq_right hzw] at he
  have hf := h.first_order (z, i) (w, j)
  simp only [Prod.mk.injEq, hzw, false_and, ite_false, sub_zero, sq_abs] at hf
  unfold IsLinkBasis.orientedSquare at he
  rwa [he, sub_zero] at hf

end Torus

/-- A coefficient for the upper bound in units of `x² / a`. -/
def glueballSpeedBound (D : ℕ) (K : ℝ) : ℝ :=
  Fintype.card (Directions D × Bool) * (8 * D * distanceSum D (1 / 8) * K)

section Band

variable {N D : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))}
    {ι : Type*} {d : ι → Type*}
    {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))} {C : ι → ℝ}
    {o : Σ J, d J × d J}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))}
    {a x K g K' : ℝ} {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}

/-- **Variation of each ordered energy.** The same constant works
on the entire Brillouin zone and includes crossings. -/
theorem IsLinkBasis.HasGlueballMotionOnTori.le_speedBound
    (h : hb.HasGlueballMotionOnTori D a x K g)
    (hM : hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g K' M)
    (hN : 3 ≤ N) (ha : 0 < a) (hK : 0 < K)
    {F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (k k' : Fin D → ℝ) (i : Fin (Fintype.card (Directions D × Bool))) :
    |F k i - F k' i| ≤ glueballSpeedBound D K * (x ^ 2 / a) * dist k k' := by
  let δ := 8 * D * distanceSum D (1 / 8) * (K * (x ^ 2 / a))
  have hd : 0 ≤ δ := by
    have : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun _ ↦ by positivity
    unfold δ
    positivity
  have he : glueballSpeedBound D K * (x ^ 2 / a) * dist k k' =
      Fintype.card (Directions D × Bool) * (δ * dist k k') := by
    unfold glueballSpeedBound δ
    ring
  rw [he]
  refine hM.abs_sub_le_of_modulus hF (ω := fun p q ↦ δ * dist p q) ?_
    (fun p q ↦ mul_nonneg hd dist_nonneg) ?_ k k' i
  · exact continuous_const.mul (continuous_fst.dist continuous_snd)
  intro L _ hL
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨m, Ψ, E, Φ, t, -, ht, -, -⟩ := h L hL
  refine ⟨m, Ψ, E, Φ, t, _, ht, fun p q _ _ j j' ↦ ?_⟩
  exact norm_blochMatrix_sub_blochMatrix_le (M := K * (x ^ 2 / a)) (by positivity)
    (fun z hz ↦ ht.norm_hop_le hN hL hz) p q j j'

end Band

end LGT.YangMills
