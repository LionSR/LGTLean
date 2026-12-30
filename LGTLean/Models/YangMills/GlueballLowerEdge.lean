/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BlochVariation
import LGTLean.Reduction.PacketEdge

/-!
# Lebesgue measure at the bottom of a glueball band

Exponential decay of the off-site hopping gives a common Lipschitz
bound for all ordered energies. The bottom branch therefore charges
every set of positive length between its minimum and its value at
the opposite corner of the momentum cube.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}


open scoped NNReal

/-- This bound uses only the first estimate on the hopping and
does not require a second order expansion in the coupling. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_lipschitz
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    ∃ H : ℝ≥0, ∀ i, LipschitzWith H (fun k ↦ F k i) := by
  let δ := 8 * D * distanceSum D (1 / 8) * (K * θ)
  have hd : 0 ≤ δ := by
    have : 0 ≤ distanceSum D (1 / 8) := tsum_nonneg fun _ ↦ by positivity
    unfold δ
    positivity
  refine ⟨⟨Fintype.card Q * δ, by positivity⟩, fun i ↦
    lipschitzWith_iff_dist_le_mul.mpr fun k k' ↦ ?_⟩
  change dist (F k i) (F k' i) ≤ Fintype.card Q * δ * dist k k'
  rw [Real.dist_eq, mul_assoc]
  refine hM.abs_sub_le_of_modulus hF (ω := fun p q ↦ δ * dist p q) ?_
    (fun p q ↦ mul_nonneg hd dist_nonneg) ?_ k k' i
  · exact continuous_const.mul (continuous_fst.dist continuous_snd)
  intro L _ hL
  have : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨m, Ψ, E, Φ, t, lam, ht⟩ := hband L hL
  refine ⟨m, Ψ, E, Φ, t, lam, ht, fun p q _ _ j j' ↦ ?_⟩
  refine norm_blochMatrix_sub_blochMatrix_le (M := K * θ) (by positivity) ?_ p q j j'
  intro z hz i j
  simpa [hz] using ht.norm_sub_le (z, i) (0, j)

/-- Lebesgue measure on the interval traced by the lowest branch
is absolutely continuous with respect to the full density of states. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.volume_lower_edge
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    {E : (Fin D → ℝ) → ℝ} {c₁ c₂ : ℝ} (h : HasQuadraticMinimum M E c₁ c₂)
    (hK : 0 ≤ K) (hθ : 0 ≤ θ)
    (hband : ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (m : ℕ)
      (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (E : Fin (m + 1) → ℝ)
      (Φ : (Fin D → ZMod L) × Q → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
      (t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ) (lam : (Fin D → ZMod L) → ℂ),
      hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g Ψ E Φ t lam) :
    volume.restrict (Set.Icc (E 0) (E fun _ ↦ Real.pi)) ≪ blochEnergyMeasure F := by
  obtain ⟨H, hl⟩ := hM.exists_lipschitz hF hK hθ hband
  obtain ⟨i, hi, -⟩ := h.exists_bottom_level hF
  have hp (k : Fin D → ℝ) (n : Fin D → ℤ) :
      F (fun j ↦ k j + 2 * Real.pi * n j) i = F k i := by
    apply congrFun (hF.eq_of_charpoly_eq _)
    simpa using congrArg Matrix.charpoly (hM.periodic (fun j ↦ (k j : ℂ)) n)
  rw [← hi, ← hi]
  refine (absolutelyContinuous_blochLevelMeasure_of_interval (hl i) hp _ _).trans ?_
  intro s hs
  rw [blochEnergyMeasure, _root_.sum_apply, Finset.sum_eq_zero_iff] at hs
  exact hs i (Finset.mem_univ _)

end LGT.YangMills
