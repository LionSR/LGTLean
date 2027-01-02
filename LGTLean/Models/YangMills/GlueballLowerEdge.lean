/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.BlochVariation
import LGTLean.Reduction.PacketEdge

/-!
# The density of states at the bottom of the glueball band

*Setting.* On the torus `(ℤ/L)^D` let `H = a ∑_e E_e² + ∑_p (β tr U_p + h.c.)`, for a compact gauge
group, act on the square-summable functions of the labels of the links, for an eigenbasis of `E²` on
one link with the gap `c` (`IsLinkBasis`). `IsLinkBasis.IsCovariantBand` (`GlueballDispersion.lean`)
describes the lowest levels at strong coupling: a vacuum `Ψ_0` of energy `E_0`; orthonormal
gauge-invariant eigenvectors `Ψ_1, …, Ψ_m`, the band of one glueball, with
`|E_k - E_0 - 4 a c| ≤ K θ`; no other gauge-invariant state below `E_0 + (1 - K θ / a) a (4 c + g)`;
and an orthonormal basis `Φ_{x,q}` of the band, permuted by the translations, in which `H` has the
matrix `t`. The index `q ∈ Q` gives the plane and the orientation of a plaquette, and
`t(k) = blochMatrix t k` is the `Q × Q` matrix of `H` at the momentum `k`.

In infinite volume the glueball has the matrix `M(k)` (`IsLinkBasis.IsInfiniteBlochMatrix`): it is
holomorphic in a strip, `2π`-periodic, and, up to similarity, the limit of `t(k) - E_0` on large
tori. Its eigenvalues at real `k`, with multiplicity, are `F k 0 ≥ F k 1 ≥ …`
(`IsOrderedBlochSpectrum`).

Suppose that every torus of period `L ≥ 5` has such a band, with the same constants. The exponential
decay of the hopping amplitudes gives a common Lipschitz constant for all branches `F_i`. Let `A(k)`
be the least eigenvalue of `M(k)`, with a quadratic minimum at `k = 0`. Then Lebesgue measure on
`[A(0), A(π, …, π)]` is absolutely continuous with respect to the density of states `∑_i F_i (dk)`
(`blochEnergyMeasure F`). In particular every subset of positive length of this interval has
positive density of states.

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.exists_lipschitz`: the Lipschitz bound.
* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.volume_lower_edge`: the absolute continuity.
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
  {Q : Type*} [Fintype Q] [DecidableEq Q] {dir : Q → Plane D} {ori : Q → Bool}
  {β : ℂ} {a θ K g K' : ℝ} {M : (Fin D → ℂ) → Matrix Q Q ℂ}


open scoped NNReal

/-- If every torus of period at least five has a band with the constants `K, θ ≥ 0`, then the
ordered eigenvalues of the infinite-volume matrix are Lipschitz functions of the real momentum, with
a common constant. -/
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

/-- Lebesgue measure on the interval from the minimum `E(0)` of the lowest branch to its value
`E(π, …, π)` is absolutely continuous with respect to the density of states. -/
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
