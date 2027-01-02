/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.CoulombLowerBound

/-!
# Static charges cannot lower the vacuum energy

Setting: a compact gauge group `G` with a unitary matrix representation `D`, a finite lattice `Λ`
with link variables in `G`, and at every vertex `v` a finite-dimensional space of static matter on
which the gauge transformations at `v` act (`Matter`). The Hamiltonian (`couplingHamiltonian`)
contains no term that moves the matter:

`H = ∑_e a_e E_e² + ∑_p (β_p tr U_p + β̄_p tr U_p†)`.

Its ground-state energy (`groundEnergy`) is the infimum of `⟨Ψ, H Ψ⟩ / ⟨Ψ, Ψ⟩` over the nonzero
gauge-invariant states of matter and links. Without matter (`noMatter`) it is the vacuum energy.

This file proves that, for `a_e ≥ 0` and matter on which the gauge group acts by unitary
operators, the vacuum energy is at most the energy with the static matter, provided that a nonzero
gauge-invariant state with the matter exists. Without this last condition the infimum would be
over the empty set.

*Idea of the proof.* By the diamagnetic inequality the norm of a state in the matter space, a
function of the links alone, has at most the energy of the state; here the current in that
inequality is bounded below by zero.

This provides the lower bound in the screening question of arXiv:1701.06941, §4.2,
lines 1757–1768.

## Main results

* `LGT.YangMills.groundEnergy_noMatter_le_of_static`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {x y : V} {d : E → ℕ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {a : E → ℝ}
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}
variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

include hD hU in
/-- **The vacuum energy is at most the energy with static charges.** Let the electric couplings
`a_e` be nonnegative, let the gauge transformations of the static matter be unitary in the bases
`bM v`, and let there be a nonzero gauge-invariant state. Then the ground-state energy of
`couplingHamiltonian` without matter is at most that with the matter. -/
theorem groundEnergy_noMatter_le_of_static (hT : IsColourBasis T) (ha : ∀ e, 0 ≤ a e)
    (hM : ∀ v g, IsAdjoint (bM v) ((matter v).charge g) ((matter v).charge g⁻¹))
    (hne : ∃ ψ ∈ (system Λ matter).physical, ψ ≠ 0) :
    groundEnergy Λ (noMatter V D) (noMatterBasis V) μ
      (couplingHamiltonian Λ (noMatter V D) T a β plaq) ≤
    groundEnergy Λ matter bM μ (couplingHamiltonian Λ matter T a β plaq) := by
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  have hh : couplingHamiltonian Λ matter T a β plaq =
      couplingHamiltonian Λ matter T' a β plaq := by
    rw [couplingHamiltonian, couplingHamiltonian, casimir_eq_casimir hT hT']
  have hh' : couplingHamiltonian Λ (noMatter V D) T a β plaq =
      couplingHamiltonian Λ (noMatter V D) T' a β plaq := by
    rw [couplingHamiltonian, couplingHamiltonian, casimir_eq_casimir hT hT']
  rw [hh, hh']
  obtain ⟨z, hz, hzn⟩ := hne
  refine le_csInf ⟨_, z, hz, hzn, rfl⟩ ?_
  rintro _ ⟨ψ, hψ, hn, rfl⟩
  rw [le_div_iff₀ (re_latticeInner_self_pos μ hD hU bM hn), ← add_zero (groundEnergy _ _ _ _ _)]
  refine add_mul_le_re_latticeInner_of_current bM μ hD hU Λ matter hTh ha β plaq hM hψ
    (fun u ↦ ?_) fun s hs ↦ csInf_le (bddBelow_physicalEnergies_couplingHamiltonian
      (noMatterBasis V) μ hD hU Λ (noMatter V D) hTh ha β plaq) hs
  rw [zero_mul]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (ha i.1) (sq_nonneg _)

end LGT.YangMills
