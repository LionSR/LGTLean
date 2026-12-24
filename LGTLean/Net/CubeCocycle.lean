/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# Phases on the configurations of finitely many qubits with prescribed changes

The configurations of a finite family `E` of qubits in a product basis are the functions
`E → ℤ₂`; flipping the qubit `e` adds the unit configuration of `e`. Suppose that a factor
`s e l` is given for every flip of every configuration, that flipping a qubit twice gives the
factor `1`, and that two flips give the same factor in either order. Then the factors are the
changes of one phase: there is `φ` with `φ (l + δ_e) = s e l φ l`. A one-cocycle on the edges of
the cube is a coboundary, as the cube is contractible.

In terms of operators, two families of signed flips `T_e |l⟩ = s_e(l) |l + δ_e⟩` whose members
are involutions and have the same commutation relations are conjugate by a diagonal operator.
The statement is used for the fermion elimination of `ℤ₂` lattice gauge theory
(`LGTLean.Models.FluxMatter.Z2FermionElimination`).

The statement mentions no gauge theory and moves to QICLean when `ManyBody.LocalNet` does.

## Main results

* `ManyBody.exists_phase_of_cubeCocycle` — the existence of the phase.
-/

namespace ManyBody

/-- **A cocycle on the cube is a coboundary.** Factors `s e l` in a commutative group for the flips
of the qubits of a finite family, with `s e (l + δ_e) s e l = 1` and
`s e (l + δ_f) s f l = s f (l + δ_e) s e l`, are the changes of a phase `φ`:
`φ (l + δ_e) = s e l φ l`. This is `Hypercube.exists_potential_of_flat` of QICLean, for any finite
family in place of `Fin r`. -/
theorem exists_phase_of_cubeCocycle {E M : Type*} [Finite E] [DecidableEq E] [CommGroup M]
    (s : E → (E → ZMod 2) → M) (hinv : ∀ e l, s e (l + Pi.single e 1) * s e l = 1)
    (hcomm : ∀ e f l, s e (l + Pi.single f 1) * s f l = s f (l + Pi.single e 1) * s e l) :
    ∃ φ : (E → ZMod 2) → M, ∀ e l, φ (l + Pi.single e 1) = s e l * φ l := by
  obtain ⟨r, ⟨u⟩⟩ := Finite.exists_equiv_fin E
  have hu (γ : Fin r → ZMod 2) (j : Fin r) :
      (γ + Pi.single j 1) ∘ u = γ ∘ u + Pi.single (u.symm j) 1 := by
    ext e
    simp [Pi.single_apply, Equiv.eq_symm_apply]
  obtain ⟨φ, -, hφ⟩ := Hypercube.exists_potential_of_flat r (fun j γ ↦ s (u.symm j) (γ ∘ u))
    (fun j γ ↦ by rw [hu, mul_comm, hinv]) fun j k γ ↦ by
      rw [hu, hu, mul_comm, hcomm, mul_comm]
  refine ⟨fun l ↦ φ (l ∘ u.symm), fun e l ↦ ?_⟩
  have h := hφ (u e) (l ∘ u.symm)
  have hl : (l + Pi.single e 1) ∘ u.symm = l ∘ u.symm + Pi.single (u e) 1 := by
    ext j
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  change φ ((l + Pi.single e 1) ∘ u.symm) = _
  rw [hl, h]
  simp [Function.comp_assoc]

end ManyBody
