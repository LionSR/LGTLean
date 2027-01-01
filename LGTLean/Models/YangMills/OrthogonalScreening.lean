/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicShortLoops
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless
import LGTLean.Models.YangMills.BoundedPotential
import LGTLean.Realization.OrthogonalLoop
import LGTLean.Realization.SpecialOrthogonalGap

/-!
# Screening of the defining charge of odd special orthogonal groups

Let `N ≥ 3` be odd. In an open or periodic box of side `L ≥ 2` in dimension
`d ≥ 2` the static potential of the defining representation of `SO(N)` satisfies

`0 ≤ E(x,y) − E₀ ≤ g² (N − 1)³/4 + 32 (d − 1) N/g²`

for every positive coupling and every pair of distinct sites. Both energies
refer to the untruncated Hamiltonian on the physical Hilbert space, with
`tr(T_a T_b) = δ_{ab}/2`. A polynomial of degree `(N − 1)/2` on a single square
supplies the screening charge at each end. If the squares share a link,
one can use a short Wilson line instead.

The question of the screening mechanism at larger odd `N` is raised in
arXiv:1701.06941v3, §4.2, lines 1757–1768. The estimate here is for the
Hamiltonian of arXiv:1503.02312v2, `eq:KS_Ham`, at fixed lattice spacing.
It concerns the least energy. It gives no estimate on the lifetime of a string.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

/-- The bound for screening on squares, with at most `M` plaquettes at a link. -/
def oddOrthogonalScreeningBound (N M : ℕ) (g2 : ℝ) : ℝ :=
  g2 * ((N : ℝ) - 1) ^ 3 / 4 + 16 * M * (N / g2)

variable {n : Type*} [Fintype n] [DecidableEq n] [Nontrivial n]
  [MeasurableSpace (specialOrthogonalGroup n ℝ)] [BorelSpace (specialOrthogonalGroup n ℝ)]
  (μ : Measure (specialOrthogonalGroup n ℝ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra (specialOrthogonalHom n)} (hT : IsColourBasis T)
  {g2 : ℝ} (hg : 0 < g2) (hn : Odd (Fintype.card n))

include hg hn

/-- An elementary loop of length at most four at every site suffices.
The loops need not be among the plaquettes of the Hamiltonian. -/
theorem hasBoundedPotential_specialOrthogonal
    {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
    {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x}
    (hk : Λ.HasShortLoops 4) {M : ℕ}
    (hcard : ∀ e, (Finset.univ.filter fun p ↦ e ∈ (plaq p).2.links).card ≤ M) :
    HasBoundedPotential continuous_specialOrthogonalHom μ hT g2 plaq
      (oddOrthogonalScreeningBound (Fintype.card n) M g2) := by
  have hN : 1 < Fintype.card n := Fintype.one_lt_card
  have hN' : (1 : ℝ) < Fintype.card n := by exact_mod_cast hN
  have hc : 0 < ((Fintype.card n : ℝ) - 1) / 4 := by linarith
  have hr : 0 < Fintype.card n / 2 := by omega
  have hf := (hasLoopVector_specialOrthogonal_iff hn _).mpr (le_refl (Fintype.card n / 2))
  have h := hasBoundedPotential_of_hasLoopVector continuous_specialOrthogonalHom μ hT
    specialOrthogonalHom_mem_unitaryGroup specialOrthogonalHom_injective hc
    hT.sum_mul_self_specialOrthogonal hg hr hf hk hcard
  convert h using 1
  obtain ⟨m, hm⟩ := hn
  rw [oddOrthogonalScreeningBound, show Fintype.card n / 2 = m from by omega, hm]
  push_cast
  ring

variable {L d : ℕ}

/-- **Odd special orthogonal groups, open boundary conditions.** -/
theorem hasBoundedPotential_specialOrthogonal_hypercubicOpen (hL : 1 < L) (hd : 2 ≤ d) :
    HasBoundedPotential continuous_specialOrthogonalHom μ hT g2 (hypercubicOpenSquares L d)
      (oddOrthogonalScreeningBound (Fintype.card n) (2 * (d - 1)) g2) :=
  hasBoundedPotential_specialOrthogonal μ hT hg hn (hasShortLoops_hypercubicOpen hL hd)
    card_filter_mem_links_hypercubicOpenSquares_le

/-- **Odd special orthogonal groups, periodic boundary conditions.** -/
theorem hasBoundedPotential_specialOrthogonal_hypercubicTorus
    [NeZero L] [Fact (1 < L)] (hd : 2 ≤ d) :
    HasBoundedPotential continuous_specialOrthogonalHom μ hT g2 (hypercubicSquares L d)
      (oddOrthogonalScreeningBound (Fintype.card n) (2 * (d - 1)) g2) :=
  hasBoundedPotential_specialOrthogonal μ hT hg hn (hasShortLoops_hypercubicTorus hd)
    card_filter_mem_links_hypercubicSquares_le

end LGT.YangMills
