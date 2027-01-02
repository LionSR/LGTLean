/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballMeasureLimit

/-!
# The density of states from lists of energies on tori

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

`IsTorusGlueballList` keeps of such a band only the list of energies `E_0, E_1, …, E_m`, where `Q`
consists of all planes with both orientations and the vacuum is invariant under translations. It
also records that `E_j ≥ E_0 + 2 a c` and that `E_j + a g / 2` is at most the energy above which the
other states lie. The list has `m = L^D · |Q|` excited entries, and for any lists on tori of periods
tending to infinity the rescaled counting measures of `E_j - E_0` converge to the density of states
of `M`.

## Main definitions

* `LGT.YangMills.IsLinkBasis.IsTorusGlueballList`: the lists of energies.

## Main results

* `LGT.YangMills.IsLinkBasis.IsInfiniteBlochMatrix.isEnergyMeasureLimit_of_lists`: the convergence.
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

/-- `E` is the list of the energies of the vacuum (index zero) and of all levels of the band of one
glueball on the torus of period `L`, for plaquettes of both orientations and a translation-invariant
vacuum, with `E_0 + 2 a c ≤ E_j` and `E_j + a g / 2 ≤ E_0 + (1 - K θ / a) a (4 c + g)` for
`j ≥ 1`. -/
def IsLinkBasis.IsTorusGlueballList (hb : IsLinkBasis μ hD hU T b ev o c)
    (L D : ℕ) [NeZero L] (β : ℂ) (a θ K g : ℝ) {m : ℕ} (E : Fin (m + 1) → ℝ) : Prop :=
  ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (Φ : (Fin D → ZMod L) × Plane D × Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) κ)
    (t : Matrix ((Fin D → ZMod L) × Plane D × Bool)
      ((Fin D → ZMod L) × Plane D × Bool) ℂ),
    hb.IsCovariantBand Prod.fst Prod.snd (fun _ ↦ β) a θ K g Ψ E Φ t (fun _ ↦ 1) ∧
    ∀ j : Fin m, E 0 + 2 * a * c ≤ E j.succ ∧
      E j.succ + a * g / 2 ≤ E 0 + (1 - K * (θ / a)) * (a * (4 * c + g))

/-- The band has `L^D` levels for every plane and orientation. -/
theorem IsLinkBasis.IsTorusGlueballList.card {hb : IsLinkBasis μ hD hU T b ev o c}
    {L D : ℕ} [NeZero L] {m : ℕ} {a θ K g : ℝ} {β : ℂ} {E : Fin (m + 1) → ℝ}
    (h : hb.IsTorusGlueballList L D β a θ K g E) :
    m = L ^ D * Fintype.card (Plane D × Bool) := by
  obtain ⟨_, _, _, hband, -⟩ := h
  have hc := hband.sum_eq_grid (fun _ ↦ 1)
  have hc' : (m : ℝ) = (L : ℝ) ^ D * Fintype.card (Plane D × Bool) := by
    simpa using hc
  exact_mod_cast hc'

end Torus

variable {c : ℝ} {D : ℕ}
  {ι : Type*} {d : ι → Type*}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D₀)} {C : ι → ℝ}
  {o : Σ J, d J × d J}
  {hb : IsLinkBasis μ hD hU T b (fun k ↦ C k.1) o c}
  {β : ℂ} {a θ K g K' : ℝ}
  {M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ}

/-- For lists of glueball energies on tori of periods `P_i → ∞`, `P_i ≥ 5`, the measures
`(2π / P_i)^D ∑_j δ(E_j - E_0)` converge to the density of states `blochEnergyMeasure F` of the
infinite-volume matrix `M`, in the sense of `IsEnergyMeasureLimit`. -/
theorem IsLinkBasis.IsInfiniteBlochMatrix.isEnergyMeasureLimit_of_lists
    (hM : hb.IsInfiniteBlochMatrix Prod.fst Prod.snd β a θ K g K' M)
    {F : (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ}
    (hF : IsOrderedBlochSpectrum (fun k : Fin D → ℝ ↦ M fun i ↦ k i) F)
    {P : ℕ → ℕ} [∀ i, NeZero (P i)] (hP : Tendsto P atTop atTop)
    (h₅ : ∀ i, 5 ≤ P i) {m : ℕ → ℕ} {E : ∀ i, Fin (m i + 1) → ℝ}
    (h : ∀ i, hb.IsTorusGlueballList (P i) D β a θ K g (E i)) :
    IsEnergyMeasureLimit (m := m) (fun i ↦ (2 * Real.pi / P i) ^ D)
      (fun i j ↦ E i j.succ - E i 0) (blochEnergyMeasure F) := by
  choose Ψ Φ t hh _ using h
  exact hM.isEnergyMeasureLimit hP h₅ hh hF

end LGT.YangMills
