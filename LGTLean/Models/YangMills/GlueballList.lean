/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballMeasureLimit

/-!
# A separated first-band list on a torus

A list includes the vacuum at index zero and the entries of the
entire physical first band at the other indices. The definition
retains a distance from the vacuum and a further distance from the
lower bound on the orthogonal complement.
-/

open Filter Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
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
  {T : ι' → lieAlgebra D₀}

section Torus

variable {κ : Type*} {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- Energies with an orthonormal family of physical eigenstates,
a translation invariant vacuum and quantitative separation. -/
def IsLinkBasis.IsTorusGlueballList (hb : IsLinkBasis μ hD hU T b ev o c)
    (L D : ℕ) [NeZero L] (β : ℂ) (a θ K g : ℝ) {m : ℕ} (E : Fin (m + 1) → ℝ) : Prop :=
  ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (Φ : (Fin D → ZMod L) × Directions D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix ((Fin D → ZMod L) × Directions D × Bool)
      ((Fin D → ZMod L) × Directions D × Bool) ℂ),
    hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t (fun _ ↦ 1) ∧
    ∀ j : Fin m, E 0 + 2 * a * c ≤ E j.succ ∧
      E j.succ + a * g / 2 ≤ E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))

theorem IsLinkBasis.IsTorusGlueballList.card {hb : IsLinkBasis μ hD hU T b ev o c}
    {L D : ℕ} [NeZero L] {m : ℕ} {a θ K g : ℝ} {β : ℂ} {E : Fin (m + 1) → ℝ}
    (h : hb.IsTorusGlueballList L D β a θ K g E) :
    m = L ^ D * Fintype.card (Directions D × Bool) := by
  obtain ⟨_, _, _, hband, -⟩ := h
  have hc := hband.sum_eq_grid (fun _ ↦ 1)
  have hc' : (m : ℝ) = (L : ℝ) ^ D * Fintype.card (Directions D × Bool) := by
    simpa using hc
  exact_mod_cast hc'

end Torus

variable {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {β : ℂ} {a θ K g K' : ℝ}
  {M : (Fin D → ℂ) → Matrix (Directions D × Bool) (Directions D × Bool) ℂ}

/-- For all choices of separated physical lists the same limit
holds as the side length tends to infinity. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.isEnergyMeasureLimit_of_lists
    (hM : hb.IsInfiniteBlochMatrix Prod.fst Prod.snd β a θ K g K' M)
    {F : (Fin D → ℝ) → Fin (Fintype.card (Directions D × Bool)) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    {P : ℕ → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P atTop atTop)
    (h₅ : ∀ i, 5 ≤ P i) {m : ℕ → ℕ} {E : ∀ i, Fin (m i + 1) → ℝ}
    (h : ∀ i, hb.IsTorusGlueballList (P i) D β a θ K g (E i)) :
    IsEnergyMeasureLimit (m := m) (fun i ↦ (2 * Real.pi / P i) ^ D)
      (fun i j ↦ E i j.succ - E i 0) (blochEnergyMeasure F) := by
  choose Ψ Φ t hh _ using h
  exact hM.isEnergyMeasureLimit hP h₅ hh hF

end LGT.YangMills
