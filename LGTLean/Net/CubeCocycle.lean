/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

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

/-- **A cocycle on the cube is a coboundary.** Factors `s e l` for the flips of the qubits of a
finite family, with `s e (l + δ_e) s e l = 1` and `s e (l + δ_f) s f l = s f (l + δ_e) s e l`, are
the changes of a phase `φ`: `φ (l + δ_e) = s e l φ l`. If the factors lie in a submonoid `U`, so
does `φ`. -/
theorem exists_phase_of_cubeCocycle {E M : Type*} [Finite E] [DecidableEq E] [CommMonoid M]
    (U : Submonoid M) (s : E → (E → ZMod 2) → M) (hU : ∀ e l, s e l ∈ U)
    (hinv : ∀ e l, s e (l + Pi.single e 1) * s e l = 1)
    (hcomm : ∀ e f l, s e (l + Pi.single f 1) * s f l = s f (l + Pi.single e 1) * s e l) :
    ∃ φ : (E → ZMod 2) → M, (∀ l, φ l ∈ U) ∧ ∀ e l, φ (l + Pi.single e 1) = s e l * φ l := by
  classical
  have := Fintype.ofFinite E
  suffices h : ∀ S : Finset E, ∃ φ : (E → ZMod 2) → M, (∀ l, φ l ∈ U) ∧
      ∀ e ∈ S, ∀ l, φ (l + Pi.single e 1) = s e l * φ l by
    obtain ⟨φ, hφ, h⟩ := h Finset.univ
    exact ⟨φ, hφ, fun e ↦ h e (Finset.mem_univ e)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 1, fun _ ↦ U.one_mem, by simp⟩
  | insert a S ha ih =>
    obtain ⟨φ, hφ, h⟩ := ih
    have htwice : ∀ l : E → ZMod 2, l + Pi.single a 1 + Pi.single a 1 = l := fun l ↦ by
      rw [add_assoc, ← Pi.single_add, show (1 : ZMod 2) + 1 = 0 from rfl, Pi.single_zero, add_zero]
    refine ⟨fun l ↦ if l a = 0 then φ l else s a (l + Pi.single a 1) * φ (l + Pi.single a 1),
      fun l ↦ ?_, fun e he l ↦ ?_⟩
    · dsimp only
      split_ifs
      exacts [hφ l, U.mul_mem (hU _ _) (hφ _)]
    rcases Finset.mem_insert.mp he with rfl | heS
    · have h01 : l e = 0 ∨ l e = 1 := by generalize l e = x; revert x; decide
      rcases h01 with h0 | h1
      · simp [h0, htwice]
      · have h2 : (1 : ZMod 2) + 1 = 0 := rfl
        have hs := hinv e l
        simp only [Pi.add_apply, h1, Pi.single_eq_same, h2, ite_true, one_ne_zero, ite_false]
        rw [← mul_assoc, mul_comm (s e l), hs, one_mul]
    · have hea : a ≠ e := fun h ↦ ha (h ▸ heS)
      have hc : (l + Pi.single e 1 : E → ZMod 2) a = l a := by simp [hea]
      simp only [hc]
      split_ifs
      · exact h e heS l
      · rw [add_right_comm, h e heS, ← mul_assoc, ← mul_assoc]
        congr 1
        have h3 := hcomm a e (l + Pi.single a 1)
        rw [htwice] at h3
        rw [← h3, mul_comm]

end ManyBody
