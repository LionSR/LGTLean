/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballLevelLimit
import LGTLean.Reduction.BlochMeasureLimit

/-!
# The density of states of the glueball band as a limit of the energies on tori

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

The density of states is the measure `∑_i F_i (dk)` (`blochEnergyMeasure F`), the sum over the
branches of the image under `F_i` of Lebesgue measure on `[0, 2π]^D`. For tori of periods `P_i → ∞`,
`P_i ≥ 5`, and a bounded measurable function `f` that is continuous almost everywhere for this
measure, the theorem states

  `(2π / P_i)^D ∑_{j=1}^{m_i} f(E_j - E_0) → ∑_j ∫_{[0,2π]^D} f(F k j) dk`.

*Proof.* On every torus the sum over the band is a Riemann sum over the allowed momenta
(`GlueballGrid.lean`), and the ordered eigenvalues converge (`GlueballLevelLimit.lean`).

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.isEnergyMeasureLimit`: the limit above.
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

/-- **The density of states is the limit of the energies on tori.** For bands on tori of periods
`P_i → ∞`, `P_i ≥ 5`, with the same infinite-volume matrix `M`, the measures
`(2π / P_i)^D ∑_j δ(E_j - E_0)`, over the levels of the band above the vacuum, converge to
`blochEnergyMeasure F`, tested against bounded measurable functions that are continuous almost
everywhere for the limit. -/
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
