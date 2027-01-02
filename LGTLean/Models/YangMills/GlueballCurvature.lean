/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballLevelLimit
import LGTLean.Reduction.BlochSampling
import LGTLean.Reduction.BlochEdgeMeasure

/-!
# The curvature of the glueball energy at rest from finite volumes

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

Let `A(k)` be the least eigenvalue of `M(k)`, with a quadratic minimum at `k = 0`
(`HasQuadraticMinimum`), and let all hopping amplitudes `t` be real. For periods `P_i → ∞` and
momenta `r_i u_i` of the tori with `r_i ↓ 0` and `u_i → v`, the least levels `ε_i(k)` above the
vacuum satisfy

  `(ε_i(r_i u_i) - ε_i(0)) / r_i² → ½ d²/ds² A(s v)` at `s = 0`.

The energy at rest is subtracted on the same torus, and the rate of `r_i → 0` is not restricted,
except that `r_i u_i` must be a momentum of the torus. The proof applies to the characteristic
determinant, since the matrices themselves converge only up to similarity.

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.tendsto_orderedLevels_div_sq`: the limit above.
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

/-- **The lowest energies on tori determine the curvature at rest.** Let `j` be the last index of
the nonincreasing lists of levels, hence the least level, and let the hopping amplitudes be real.
For periods `P_i → ∞`, `P_i ≥ 5`, and momenta `r_i u_i` of the tori with `r_i ↓ 0` and `u_i → v`,
the quotient of the increase of this level from rest by `r_i²` tends to half the second derivative
at `s = 0` of `s ↦ A(s v)`, for the least infinite-volume energy `A`. -/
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
