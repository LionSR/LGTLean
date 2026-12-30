/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballLevelLimit
import LGTLean.Reduction.BlochMeasureLimit

/-!
# The limit of the physical energy lists

The Bloch density of states counts the actual first-band energies
on growing tori in the limit. The list excludes the vacuum and
energy is measured from the vacuum on the same torus.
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

/-- Any sequence of covariant bands for the same infinite Bloch
matrix gives the same limiting density of states. Each physical
level contributes one grid cell to the measure. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.isEnergyMeasureLimit
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M)
    {P : ℕ → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P atTop atTop)
    (h5 : ∀ i, 5 ≤ P i) {m : ℕ → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F) :
    IsEnergyMeasureLimit (m := m) (fun i ↦ (2 * Real.pi / P i) ^ D)
      (fun i j ↦ E i j.succ - E i 0) (blochEnergyMeasure F) := by
  intro f hf C hb hc
  simp_rw [fun i ↦ (h i).sum_eq_grid f]
  exact tendsto_sum_blochEnergyMeasure hP hF.continuous
    (fun k p hp ↦ hM.tendsto_orderedLevels hP h5 h
      (fun i ↦ isTorusMomentum_gridMomentum (p i)) hp hF) hf hb hc

end LGT.YangMills
