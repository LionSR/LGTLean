/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixL2Contraction
import QICLean.ManyBody.Dynamics.Interaction

/-!
# Local potentials and the union of two interactions

* `LGT.interactionUnion` — the terms of two interactions on the same sites together; its Hamiltonian
  is the sum of the two Hamiltonians.
* `LGT.potentialInteraction` — an interaction with diagonal terms `f_j`, each a function of the
  variables at the sites of `S_j`.

An energy for the violation of a local condition, such as Gauss' law at a vertex, is an interaction
of the second kind, and adding it to a Hamiltonian is an instance of the first construction. The
file mentions no gauge theory and moves to QICLean.
-/

open Finset Matrix ManyBody
open scoped ComplexConjugate Matrix.Norms.L2Operator

noncomputable section

namespace LGT

/-! ### Two interactions together -/

section Union

variable {V ι ι' : Type*} [Fintype V] [DecidableEq V] {X : V → Type*} [∀ v, Fintype (X v)]
  [∀ v, DecidableEq (X v)] {S : ι → Finset V} {S' : ι' → Finset V}

/-- **The terms of two interactions on the same sites**, together. -/
def interactionUnion (Φ : Interaction X S) (Φ' : Interaction X S') :
    Interaction X (Sum.elim S S') where
  term := Sum.elim Φ.term Φ'.term
  mem := by
    rintro (j | j)
    exacts [Φ.mem j, Φ'.mem j]

theorem hamiltonian_interactionUnion [Fintype ι] [Fintype ι'] (Φ : Interaction X S)
    (Φ' : Interaction X S') :
    (interactionUnion Φ Φ').hamiltonian = Φ.hamiltonian + Φ'.hamiltonian :=
  Fintype.sum_sum_type _

/-- **Local potentials** as an interaction: diagonal terms `f_j`, where `f_j` depends on the
variables at the sites of `S_j` only. -/
def potentialInteraction (f : ι → Config X → ℝ)
    (hf : ∀ j l l', (∀ v ∈ S j, l v = l' v) → f j l = f j l') : Interaction X S where
  term j := diagonal fun l ↦ (f j l : ℂ)
  mem j := diagonal_mem_supportedOperators fun l l' h ↦ by rw [hf j l l' h]

theorem hamiltonian_potentialInteraction [Fintype ι] (f : ι → Config X → ℝ)
    (hf : ∀ j l l', (∀ v ∈ S j, l v = l' v) → f j l = f j l') :
    (potentialInteraction f hf).hamiltonian = diagonal fun l ↦ ((∑ j, f j l : ℝ) : ℂ) := by
  rw [LocalInteraction.hamiltonian]
  ext l l'
  rw [Matrix.sum_apply, diagonal_apply]
  by_cases h : l = l'
  · subst h
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    exact sum_congr rfl fun v _ ↦ diagonal_apply_eq _ _
  · rw [ite_eq_right h]
    exact sum_eq_zero fun v _ ↦ diagonal_apply_ne _ h

theorem isHermitian_potentialInteraction (f : ι → Config X → ℝ)
    (hf : ∀ j l l', (∀ v ∈ S j, l v = l' v) → f j l = f j l') (j : ι) :
    ((potentialInteraction f hf).term j).IsHermitian :=
  isHermitian_diagonal_iff.2 fun _ ↦ Complex.conj_ofReal _

theorem norm_potentialInteraction_le {f : ι → Config X → ℝ}
    (hf : ∀ j l l', (∀ v ∈ S j, l v = l' v) → f j l = f j l') {J : ℝ} (hJ : 0 ≤ J)
    (hfJ : ∀ j l, |f j l| ≤ J) (j : ι) : ‖(potentialInteraction f hf).term j‖ ≤ J := by
  change ‖diagonal fun l : Config X ↦ (f j l : ℂ)‖ ≤ J
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hJ]
  intro l
  rw [Complex.norm_real]
  exact hfJ j l

end Union

end LGT
