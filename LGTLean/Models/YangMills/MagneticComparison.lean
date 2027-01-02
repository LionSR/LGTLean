/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ChargeCost
import LGTLean.Models.YangMills.FreeLinks

/-!
# Comparing magnetic couplings

Changing the magnetic term on some plaquettes changes every normalized energy
by at most the sum of the individual operator bounds there. In particular one
can release finitely many links at a cost that depends only on the incident
plaquettes. This estimate is used in the screening question of arXiv:1701.06941,
§4.2, lines 1757–1768.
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
/-- Comparison on the same state, with arbitrary static matter. -/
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
/-- The unrestricted infimum bounds the quadratic form, including on states
of indefinite gauge charge. -/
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
/-- The same comparison holds for the bottom energy of the pure theory. -/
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
/-- Removing the terms incident to `S` costs at most the sum of the incident
weights. Terms meeting `S` more than once are removed just once. -/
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
