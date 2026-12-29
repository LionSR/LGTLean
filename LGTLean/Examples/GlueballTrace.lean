/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballTraceStep
import LGTLean.Reduction.BlochTrace
import LGTLean.Reduction.BlochQuadraticMinimum
import LGTLean.Models.YangMills.OrientedBandSymmetry

/-!
# Dispersion of the sum of the glueball energies for SU(N)

We compute the change in the trace of the Bloch matrix from rest to
momentum `k`. It suffices to calculate the second order between distinct
squares. The term from the choice of basis cancels in each block. This
avoids diagonalising the on-site matrix, even in the exceptional cases
of SU(3) and SU(4).

For the dispersion problem of `mission.yaml` we take `N ≥ 3` and a uniform
real coefficient `x` of either sign. The result is a statement about the sum
of the energies with multiplicity. Individual branches may cross.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- Leading coefficient of the trace difference, in units of `x²/a`. -/
def glueballTraceCoefficient (N D : ℕ) : ℝ :=
  4 * ((D - 1 : ℕ) : ℝ) * oppositeExchange N

theorem glueballTraceCoefficient_pos {N D : ℕ} (hN : 3 ≤ N) (hD : 2 ≤ D) :
    0 < glueballTraceCoefficient N D := by
  have : 0 < oppositeExchange N :=
    (parallelExchange_pos hN).trans (parallelExchange_lt_oppositeExchange hN)
  have : 0 < D - 1 := by omega
  unfold glueballTraceCoefficient
  positivity

/-- Cost of summing the remainder over orientations, planes and displacements. -/
def glueballTraceError (D : ℕ) : ℝ :=
  128 * D * Fintype.card (Directions D × Bool) * distanceSum D (1 / 8)

theorem glueballTraceError_nonneg (D : ℕ) : 0 ≤ glueballTraceError D := by
  have : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun _ ↦ by positivity
  unfold glueballTraceError
  positivity

variable {L D : ℕ} [NeZero L]

variable {N : ℕ} [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    {μ : Measure (specialUnitaryGroup (Fin N) ℂ)} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
    {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ}
    {hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
      T b ev o (fundamentalCasimir (Fin N))}
    {a x K g : ℝ} {m : ℕ}
    {Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ} {E : Fin (m + 1) → ℝ}
    {Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
    {t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ} {lam : (Fin D → ZMod L) → ℂ}

/-- Trace of a block of the hopping matrix between distinct positions. -/
theorem IsLinkBasis.IsCovariantBand.trace_step (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hL : 5 ≤ L) (ha : 0 < a) {z w : Fin D → ZMod L} (hzw : z ≠ w) :
    ‖(∑ q, t (z, q) (w, q)) - (if ∃ ν : Fin D,
        z = w + Pi.single ν 1 ∨ w = z + Pi.single ν 1
        then ((-(x ^ 2 / a * (2 * ((D - 1 : ℕ) : ℝ) * oppositeExchange N)) : ℝ) : ℂ)
        else 0)‖ ≤
      Fintype.card (Directions D × Bool) * (K * (|x| ^ 3 / a ^ 2)) *
        Real.exp (-(1 / 4 * (hypercubicNeighbours L D).dist z w)) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  let A : Matrix (Directions D × Bool) (Directions D × Bool) ℂ :=
    .of fun i j ↦ firstForm (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (x : ℂ) (hypercubicSquares L D p).2.steps) (fun _ ↦ o)
        (hb.orientedSquare ((0, i.1), i.2)) (hb.orientedSquare ((0, j.1), j.2))
  let B : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ :=
    .of fun i j ↦ if i.1 = j.1 then A i.2 j.2 else 0
  obtain ⟨V, hV⟩ := h.second_order_commutator B fun i j ↦
    (hb.firstForm_at_origin hN (by omega) (fun _ ↦ (x : ℂ)) i.1 j.1 i.2 j.2).symm
  let s : Directions D × Bool → ℂ := fun q ↦
    ((-(x ^ 2 / a * squareExchange N ((z, q.1), q.2) ((w, q.1), q.2)) : ℝ) : ℂ)
  have hs : ∑ q, s q = if ∃ ν : Fin D,
        z = w + Pi.single ν 1 ∨ w = z + Pi.single ν 1
        then ((-(x ^ 2 / a * (2 * ((D - 1 : ℕ) : ℝ) * oppositeExchange N)) : ℝ) : ℂ)
        else 0 := by
    simp only [s, ← Complex.ofReal_sum, Finset.sum_neg_distrib, ← Finset.mul_sum,
      sum_squareExchange_translate (by omega) N hzw]
    split_ifs <;> simp
  rw [← hs, mul_assoc]
  refine norm_sum_block_sub_le A V z w (fun q ↦ t (z, q) (w, q)) s (fun q ↦ ?_)
  have hv := hV (z, q) (w, q)
  have hp : (z, q.1) ≠ (w, q.1) := fun he ↦ hzw (congrArg Prod.fst he)
  have he := hb.secondForm_exchange hT fundamentalCasimir_pos hN (by omega)
    (fun _ ↦ (x : ℂ)) (i := ((z, q.1), q.2)) (j := ((w, q.1), q.2)) hp ha
  dsimp only [orientedSquare] at he
  rw [ite_eq_right (fun e ↦ hzw (congrArg Prod.fst e)), sub_zero, he] at hv
  have hd : (1 / 4 : ℝ) * (hypercubicNeighbours L D).dist z w =
      (hypercubicNeighbours L D).dist z w / 4 := by ring
  rw [hd]
  change ‖t (z, q) (w, q) - s q - (B * V - V * B) (z, q) (w, q)‖ ≤ _
  convert hv using 5
  simp [s, loopCoefficient]
  ring

/-- The expansion at every real momentum, with the factor vanishing
quadratically at zero also retained on the error term. -/
def HasGlueballTraceExpansion (N : ℕ) {D : ℕ} (a x K : ℝ)
    (M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ) : Prop :=
  ∀ k : Fin D → ℝ,
    |(M (fun ν ↦ k ν)).trace.re - (M 0).trace.re -
        glueballTraceCoefficient N D * (x ^ 2 / a) * momentumWeight k| ≤
      glueballTraceError D * K * (|x| ^ 3 / a ^ 2) * momentumWeight k

/-- **Trace dispersion on the torus.** At allowed momenta this gives
the change in the sum of all the energies of the first band. The estimate
also holds for the real part of the trace of the trigonometric interpolation. -/
theorem IsLinkBasis.IsCovariantBand.trace_expansion (hT : IsColourBasis T)
    (h : hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ (x : ℂ)) a |x| K g Ψ E Φ t lam)
    (hN : 3 ≤ N) (hL : 5 ≤ L) (ha : 0 < a) (hK : 0 ≤ K) :
    HasGlueballTraceExpansion N a x K (blochMatrix t) := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  have hre := h.im_eq_zero_oriented continuous_specialUnitaryConj surjective_specialUnitaryConj
    specialUnitaryConj_specialUnitaryConj isDualHom_specialUnitaryConj specialUnitaryHom_injective
    hT (by simp)
  intro k
  have he := abs_trace_blochMatrix_sub_zero_le (by omega : 3 ≤ L)
    (by norm_num : (0 : ℝ) < 1 / 4) (by positivity) hre
    (fun _ _ hzw ↦ h.trace_step hT hN hL ha hzw) k
  unfold glueballTraceCoefficient glueballTraceError momentumWeight
  convert he using 1
  · congr 1
    ring
  · rw [show (1 / 4 : ℝ) / 2 = 1 / 8 by norm_num]
    ring

end LGT.YangMills
