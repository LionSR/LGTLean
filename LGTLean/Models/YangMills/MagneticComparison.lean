/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChargeCost
import LGTLean.Models.YangMills.FreeLinks

/-!
# The change of the energy under a change of the magnetic couplings

*Setting.* For a compact group `G` with the defining representation `D` the states are the vectors
of `(⨂_v MM v) ⊗ (⨂_e Space D)`: static matter at the vertices and representative functions on the
links. Such a vector `ψ` has at a configuration `u : E → G` the value `value u ψ` in the matter
space. The gauge-invariant vectors are `(system Λ matter).physical`, and `casimir T` is the electric
energy `E²` of a link (`Models/YangMills/Defs.lean`).

For two families `β, β'` of couplings of the plaquettes the Hamiltonians
`H(β) = ∑_e a_e E_e² + ∑_p (β_p tr U_p + h.c.)` satisfy

  `⟨ψ, H(β) ψ⟩ ≤ ⟨ψ, H(β') ψ⟩ + (∑_p 2 N |β_p - β'_p|) ‖ψ‖²`

for `N × N` unitary matrices, because `|tr U_p| ≤ N`. The same bound holds, for `a_e > 0`, for the
infimum of the energy of normalized states of the theory without matter (`leastEnergy`). In
particular the magnetic terms that contain a link of a finite set `S` can be removed at a cost that
depends only on the plaquettes incident to `S`. This estimate is used in the screening question of
arXiv:1701.06941, §4.2, lines 1757–1768.

## Main results

* `LGT.YangMills.re_latticeInner_couplingHamiltonian_le`: the comparison on a state.
* `LGT.YangMills.leastEnergy_le_add_magnetic`: the comparison of the least energies.
* `LGT.YangMills.exists_disjoint_magnetic_coeff`: removal of the plaquettes incident to `S`.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT.YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {Λ : Lattice V E}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} {a : E → ℝ}
  {P : Type*} [Fintype P] {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x}

section Matter

variable {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

omit [Fintype V] [DecidableEq ι] in
/-- Two Hamiltonians that differ in the couplings of the plaquettes differ by the magnetic operator
with the differences of the couplings. -/
theorem couplingHamiltonian_sub_magnetic_coeff (β' : P → ℂ) :
    couplingHamiltonian Λ matter T a β plaq - couplingHamiltonian Λ matter T a β' plaq =
      magnetic Λ matter (β - β') plaq := by
  rw [couplingHamiltonian, couplingHamiltonian, add_sub_add_left_eq_sub, magnetic,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Pi.sub_apply, star_sub, sub_smul, sub_smul, add_sub_add_comm]

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq ι] in
include hD hU in
/-- For every state `ψ`, with arbitrary static matter, the energy with the couplings `β` is at most
the energy with `β'` plus `(∑_p 2 N |β_p - β'_p|) ‖ψ‖²`. -/
theorem re_latticeInner_couplingHamiltonian_le (β' : P → ℂ)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (latticeInner bM μ ψ (couplingHamiltonian Λ matter T a β plaq ψ)).re ≤
      (latticeInner bM μ ψ (couplingHamiltonian Λ matter T a β' plaq ψ)).re +
        (∑ p, 2 * ‖β p - β' p‖ * Fintype.card n) * (latticeInner bM μ ψ ψ).re := by
  rw [← sub_le_iff_le_add', ← Complex.sub_re, ← inner_stateL2 bM μ hD,
    ← inner_stateL2 bM μ hD, ← inner_sub_right, ← map_sub, ← LinearMap.sub_apply,
    couplingHamiltonian_sub_magnetic_coeff, ← inner_stateL2 bM μ hD]
  rw [show (inner ℂ (stateL2 bM μ hD ψ) (stateL2 bM μ hD ψ)).re =
    ‖stateL2 bM μ hD ψ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
  have h := norm_stateL2_magnetic_le bM μ hD matter hU (β - β') plaq ψ
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans ?_))
  simp only [Pi.sub_apply]
  exact le_of_eq (by ring)

include hD hU in
/-- The least energy over all states, gauge invariant or not, bounds the quadratic form from below:
`leastEnergy H · ‖ψ‖² ≤ Re ⟨ψ, H ψ⟩`, for positive electric couplings. -/
theorem leastEnergy_mul_le_re_latticeInner (hT : IsColourBasis T) (ha : ∀ e, 0 < a e)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    leastEnergy bM μ (couplingHamiltonian Λ matter T a β plaq) * (latticeInner bM μ ψ ψ).re ≤
      (latticeInner bM μ ψ (couplingHamiltonian Λ matter T a β plaq ψ)).re := by
  obtain ⟨κ, b, hb, h⟩ := exists_basis_leastEnergy_le bM μ hD hU matter a β plaq hT ha
  rw [latticeInner_eq_basisInner bM μ hD hU hb, latticeInner_eq_basisInner bM μ hD hU hb]
  exact h ψ

end Matter

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

include hD hU in
/-- Without matter and for positive electric couplings the least energy with the couplings `β` is at
most the one with `β'` plus `∑_p 2 N |β_p - β'_p|`. -/
theorem leastEnergy_le_add_magnetic (hT : IsColourBasis T) (ha : ∀ e, 0 < a e) (β' : P → ℂ) :
    leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β plaq) ≤
      leastEnergy (noMatterBasis V) μ (couplingHamiltonian Λ (noMatter V D) T a β' plaq) +
        ∑ p, 2 * ‖β p - β' p‖ * Fintype.card n := by
  rw [← sub_le_iff_le_add]
  refine le_leastEnergy_of_constantOnLinks μ hD hU hT ha (S := ∅)
    (fun p _ ↦ Finset.disjoint_empty_left _) fun φ _ _ _ ↦ ?_
  rw [sub_mul, sub_le_iff_le_add]
  exact (leastEnergy_mul_le_re_latticeInner (Λ := Λ) (β := β) (plaq := plaq)
    (noMatterBasis V) (noMatter V D) μ hD hU hT ha φ).trans
    (re_latticeInner_couplingHamiltonian_le (noMatterBasis V) (noMatter V D) μ hD hU β' φ)

omit [Fintype V] [DecidableEq V] [Fintype E] in
/-- For a finite set `S` of links let `w_e` bound the sum of `2 N |β_p|` over the plaquettes `p`
containing `e ∈ S`. Then there are couplings `β'` that vanish on all plaquettes that meet `S`, with
`∑_p 2 N |β_p - β'_p| ≤ ∑_{e ∈ S} w_e`. -/
theorem exists_disjoint_magnetic_coeff (n : Type*) [Fintype n] (S : Finset E)
    {w : E → ℝ} (hw : ∀ e ∈ S, ∑ p with e ∈ (plaq p).2.links, 2 * ‖β p‖ * Fintype.card n ≤ w e) :
    ∃ β' : P → ℂ, (∀ p, β' p ≠ 0 → Disjoint S (plaq p).2.links) ∧
      ∑ p, 2 * ‖β p - β' p‖ * Fintype.card n ≤ ∑ e ∈ S, w e := by
  classical
  refine ⟨fun p ↦ if Disjoint S (plaq p).2.links then β p else 0, fun p hp ↦ ?_, ?_⟩
  · exact of_not_not fun h ↦ hp (ite_eq_right h)
  refine le_trans ?_ (Finset.sum_le_sum hw)
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm (s := S)]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  by_cases h : Disjoint S (plaq p).2.links
  · rw [ite_eq_left h, sub_self, norm_zero, mul_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ by split <;> positivity
  · obtain ⟨e, he, he'⟩ := Finset.not_disjoint_iff.mp h
    rw [ite_eq_right h, sub_zero]
    exact le_trans (le_of_eq (ite_eq_left he').symm)
      (Finset.single_le_sum (f := fun f ↦ if f ∈ (plaq p).2.links then
        2 * ‖β p‖ * (Fintype.card n : ℝ) else 0) (fun _ _ ↦ by split <;> positivity) he)

end LGT.YangMills
