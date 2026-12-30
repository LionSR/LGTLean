/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballInfiniteMatrix
import LGTLean.Reduction.BlochRepresentative

/-!
# A global Hermitian Fourier representative of the glueball spectrum

For the entire infinite-volume band there is a single exponentially
localized kernel and a periodic matrix N analytic in the open strip
of width 1/4. At every real momentum N is Hermitian and has the
characteristic polynomial of the physical matrix M. The latter
is originally constructed by inversion on a strip of width 1/16.
Only the real spectral data are identified, not a similarity
transformation of the matrices across a complex strip.
-/

open Filter Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites
open scoped Topology

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} {hD : Continuous D₀}
  {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  [IsProbabilityMeasure μ] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra D₀} {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b
    (fun k ↦ C k.1) o c}
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Directions D} {ori : Q → Bool}
  {β : ℂ} {a θ K g K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}


/-- **A single analytic Hermitian representative**, as a limit of
the hopping matrices in orthonormal frames. The limiting kernel may
depend on the frames. Its spectrum at each real momentum does not. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.exists_representative
    (hM : hb.IsInfiniteBlochMatrix dir ori β a θ K g K' M) {I : Type*}
    {l : Filter I} [l.NeBot] {P : I → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P l atTop)
    (h5 : ∀ i, 5 ≤ P i) {m : I → ℕ}
    {Ψ : ∀ i, Fin (m i + 1) → ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {E : ∀ i, Fin (m i + 1) → ℝ}
    {Φ : ∀ i, (Fin D → ZMod (P i)) × Q →
      ConfigL2 ((Fin D → ZMod (P i)) × Fin D) (Σ J, d J × d J)}
    {t : ∀ i, Matrix ((Fin D → ZMod (P i)) × Q) ((Fin D → ZMod (P i)) × Q) ℂ}
    {lam : ∀ i, (Fin D → ZMod (P i)) → ℂ}
    (h : ∀ i, hb.IsCovariantBand dir ori (fun _ ↦ β) a θ K g (Ψ i) (E i) (Φ i) (t i) (lam i)) :
    ∃ (U : Ultrafilter I) (s : Q → Q → (Fin D → ℤ) → ℂ), ↑U ≤ l ∧
      IsBlochKernel s (|K * θ| + |4 * a * c|) ∧ IsBlochRepresentative M (kernelSymbol s) ∧
      IsHoppingLimit U P t (fun i ↦ E i 0) (kernelSymbol s) ∧
      ∀ q q' z, Tendsto (fun i ↦ periodLift (hoppingAtOrigin (t i) (E i 0)) q q' z)
        U (𝓝 (s q q' z)) := by
  classical
  have : ∀ i, Fact (1 < P i) := fun i ↦ ⟨by have := h5 i; omega⟩
  let τ (i) := hoppingAtOrigin (t i) (E i 0)
  have hτ (i : I) := hoppingAtOrigin_le (t := t i) (u := E i 0) (v := 4 * a * c)
    (K := K * θ) (fun p q ↦ by convert (h i).norm_sub_le p q)
  obtain ⟨U, s, hU, hs, hlim⟩ := exists_kernel_limit (t := τ) hP (C := |K * θ| + |4 * a * c|)
    (by positivity) hτ
  have hN : IsHoppingLimit U P t (fun i ↦ E i 0) (kernelSymbol s) := by
    intro k k' hk' hk''
    refine (tendsto_kernelSymbol (t := τ) (hP.mono_left hU) hτ hs hlim hk'').congr ?_
    exact fun i ↦ Matrix.ext fun q q' ↦
      torusSum_hoppingAtOrigin (h i).shift_matrix _ (hk' i) q q'
  have hspec (k : Fin D → ℝ) : (kernelSymbol s fun μ ↦ k μ).IsHermitian ∧
      (kernelSymbol s fun μ ↦ k μ).charpoly = (M fun μ ↦ k μ).charpoly := by
    obtain ⟨k', hk', hk''⟩ := exists_tendsto_isTorusMomentum (hP.mono_left hU) k
    obtain ⟨V, N, hV, hN', hH, hchar, -⟩ := hM.exists_tendsto_isHermitian_of_approx
      (hP.mono_left hU) h5 h hk' hk'' (S := fun _ ↦ ((4 * a * c : ℝ) : ℂ) • 1)
      continuous_const (ε := K * θ * distanceSum D (1 / 4 / 2))
        fun i ↦ (h i).norm_blochMatrix_sub_first_le (h5 i) (k' i)
    have he := tendsto_nhds_unique ((hN hk' hk'').mono_left hV) hN'
    rw [he]
    exact ⟨hH, hchar⟩
  exact ⟨U, s, hU, hs, ⟨hs.analytic, kernelSymbol_periodic s,
    fun k ↦ (hspec k).1, fun k ↦ (hspec k).2⟩, hN, hlim⟩

end LGT.YangMills

end
