/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballGrid
import LGTLean.Models.YangMills.GlueballInfiniteMatrix
import LGTLean.Reduction.BlochSpeed
import QICLean.Analysis.Order.WeylMonotonicity

/-!
# Ordered energy limits along torus momenta

The orthonormal coordinates on two tori need not converge to
each other. Every limiting Hermitian representative nevertheless
has the prescribed characteristic polynomial. Its ordered
energies are therefore independent of the chosen representative.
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

/-- The levels above the vacuum converge, in order and with
multiplicity, whenever the real torus momenta converge. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.tendsto_orderedLevels
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) {I : Type*}
    {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P l atTop)
    (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i))
    {k : Fin D → ℝ} {k' : I → Fin D → ℝ} (hk' : ∀ i, IsTorusMomentum (P i) (fun μ ↦ k' i μ))
    (hk'' : Tendsto k' l (𝓝 k))
    {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    (j : Fin (Fintype.card Q)) :
    Tendsto (fun i ↦ (h i).orderedLevels (k' i) j) l (𝓝 (F k j)) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨V, A, hV, htA, hA, ha, -⟩ := hM.exists_tendsto_isHermitian_of_approx
    (hP.mono_left hU) h5 h hk' (hk''.mono_left hU)
    (S := fun _ ↦ ((4 * a * c : ℝ) : ℂ) • 1)
    continuous_const (ε := K * θ * distanceSum D (1 / 4 / 2))
    (fun i ↦ (h i).norm_blochMatrix_sub_first_le (h5 i) (k' i))
  have he := Ultrafilter.eq_of_le hV
  subst V
  rw [hF.eq_eigenvalues₀ hA ha]
  exact Matrix.IsHermitian.eigenvalues₀_tendsto (fun i ↦ (h i).isHermitian_excitation (k' i)) hA htA
    j

end LGT.YangMills
