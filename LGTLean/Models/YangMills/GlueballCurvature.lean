/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballLevelLimit
import LGTLean.Reduction.BlochSampling
import LGTLean.Reduction.BlochEdgeMeasure

/-!
# Curvature from finite-volume glueball energies

The limit of the momentum matrices is defined up to similarity
on torus momenta. To measure a curvature one must both subtract
the energy at rest on the same torus and control division by
the square of the momentum scale. The characteristic determinant
of the Hermitian representative does both for a real hopping
matrix.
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

/-- **The lowest energies resolve the curvature at rest.**
Let `j` be the last index of the nonincreasing lists of
energies. Divide the rise of this level above its value at rest
on the same torus by `r i ^ 2`. The limit is half the second
derivative of the infinite-volume energy in direction `v`.
The only restriction on the rate at which `r i` tends to zero
is that the stated momenta must exist. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.tendsto_orderedLevels_div_sq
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
    (ht : ∀ i p q, (t i p q).im = 0)
    {F : (Fin D → ℝ) → Fin (Fintype.card Q) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    {A : (Fin D → ℝ) → ℝ} {c₁ c₂ : ℝ} (hA : HasQuadraticMinimum M A c₁ c₂)
    {j : Fin (Fintype.card Q)} (hj : ∀ k, k ≤ j)
    {u : I → Fin D → ℝ} {v : Fin D → ℝ} {r : I → ℝ}
    (hr : Tendsto r l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 v))
    (hk : ∀ i, IsTorusMomentum (P i) (fun μ ↦ ((r i • u i) μ : ℂ))) :
    Tendsto (fun i ↦ ((h i).orderedLevels (r i • u i) j - (h i).orderedLevels 0 j) / r i ^ 2)
      l (𝓝 (deriv (deriv (fun s : ℝ ↦ A (s • v))) 0 / 2)) := by
  obtain ⟨j₀, he, ε, hε, hsep⟩ := hA.exists_bottom_level hF
  have heq : j = j₀ := hsep 0 j (((hF.ordered 0 (hj j₀)).trans_eq (he 0)).trans
    (le_add_of_nonneg_right hε.le))
  subst j₀
  have hsym (i) : (t i).IsSymm := by
    ext p q
    rw [Matrix.transpose_apply, ← Complex.conj_eq_iff_im.2 (ht i q p)]
    exact (h i).isHermitian.apply _ _
  refine tendsto_blochLevel_div_sq (G := fun i ↦ (h i).orderedLevels) hsym
    (fun i ↦ (h i).shift_matrix) (by norm_num : (0 : ℝ) < 1 / 4 / 2)
    (fun i _ hk ↦ (h i).norm_blochMatrix_sub_first_le_of_strip (h5 i) hk)
    (fun i k ↦ ⟨(h i).isHermitian_excitation k, rfl⟩)
    (fun _ _ hp hp' ↦ hM.tendsto_orderedLevels hP h5 h hp hp' hF)
    hF.continuous.continuousAt ?_ hr hu hk ?_
  · intro k hkj
    exact hsep 0 k ((hkj.trans (he 0)).le.trans (le_add_of_nonneg_right hε.le))
  · simpa only [he] using hA.tendsto_sub_div_sq hM.differentiableOn v

end LGT.YangMills
