/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TransvectionClosure
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic.Ring

/-!
# Pauli strings up to a phase

A Pauli string on the qubits `J` is, up to a phase, a function `J → 𝔽₂ × 𝔽₂`; the values `(1, 0)`,
`(0, 1)` and `(1, 1)` stand for `X`, `Z` and `Y`. Two strings anticommute if and only if their
symplectic form is `1`. The number of qubits on which the string is not the identity, modulo two, is
a quadratic form with this polar form (`ManyBody.PauliVector.form`).

The file mentions no gauge theory and is to be moved to QICLean.
-/

namespace ManyBody

/-- Pauli strings on the qubits `J` up to a phase. -/
abbrev PauliVector (J : Type*) : Type _ := J → ZMod 2 × ZMod 2

namespace PauliVector

/-- The Pauli matrix `X`. -/
abbrev pX : ZMod 2 × ZMod 2 := (1, 0)

/-- The Pauli matrix `Z`. -/
abbrev pZ : ZMod 2 × ZMod 2 := (0, 1)

/-- The Pauli matrix `Y`. -/
abbrev pY : ZMod 2 × ZMod 2 := (1, 1)

/-- The symplectic form of one qubit. -/
def form₁ (p q : ZMod 2 × ZMod 2) : ZMod 2 := p.1 * q.2 + p.2 * q.1

/-- The value `0` on the identity and `1` on `X, Y, Z`. -/
def weight₁ (p : ZMod 2 × ZMod 2) : ZMod 2 := p.1 + p.2 + p.1 * p.2

variable {J : Type*} [Fintype J]

variable (J) in
/-- **The symplectic form and the parity of the weight** of Pauli strings. -/
def form : FormTwo (PauliVector J) where
  B a b := ∑ j, form₁ (a j) (b j)
  Q a := ∑ j, weight₁ (a j)
  add_self a := funext fun j ↦ by
    have h : ∀ p : ZMod 2 × ZMod 2, p + p = 0 := by decide
    exact h (a j)
  B_add a b c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [form₁, Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  B_comm a b := Finset.sum_congr rfl fun j _ ↦ by simp only [form₁]; ring
  B_self a := Finset.sum_eq_zero fun j _ ↦ by
    have h : ∀ p : ZMod 2 × ZMod 2, form₁ p p = 0 := by decide
    exact h (a j)
  Q_add a b := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h : ∀ p q : ZMod 2 × ZMod 2, weight₁ (p + q) = weight₁ p + weight₁ q + form₁ p q := by
      decide
    exact h (a j) (b j)

theorem B_apply (a b : PauliVector J) : (form J).B a b = ∑ j, form₁ (a j) (b j) :=
  rfl

theorem Q_apply (a : PauliVector J) : (form J).Q a = ∑ j, weight₁ (a j) :=
  rfl

variable [DecidableEq J]

theorem B_single (a : PauliVector J) (j : J) (p : ZMod 2 × ZMod 2) :
    (form J).B a (Pi.single j p) = form₁ (a j) p := by
  rw [B_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi, form₁])
    (by simp), Pi.single_eq_same]

theorem Q_single (j : J) (p : ZMod 2 × ZMod 2) :
    (form J).Q (Pi.single j p) = weight₁ p := by
  rw [Q_apply, Finset.sum_eq_single j (fun i _ hi ↦ by simp [Pi.single_eq_of_ne hi, weight₁])
    (by simp), Pi.single_eq_same]

end PauliVector

end ManyBody
