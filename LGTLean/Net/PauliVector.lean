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
`(0, 1)` and `(1, 1)` stand for `X`, `Z` and `Y` (`ManyBody.PauliVector`). The product of strings is
the sum of functions. Two strings `a` and `b` anticommute if and only if

`B a b = ∑ j, ((a j).1 (b j).2 + (a j).2 (b j).1)`

is `1`, and the number of qubits on which `a` is not the identity, modulo two, is
`Q a = ∑ j, ((a j).1 + (a j).2 + (a j).1 (a j).2)`. This is a quadratic form with the polar form
`B`: `Q (a + b) = Q a + Q b + B a b`.

## Main definitions

* `ManyBody.PauliVector.form`: the pair `(B, Q)`, as an alternating form with a quadratic form on a
  group of exponent two (`ManyBody.FormTwo`).

## Main results

* `ManyBody.PauliVector.B_single`, `ManyBody.PauliVector.Q_single`: the values of `B` and `Q` at
  strings on one qubit.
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

/-- The symplectic form of two Pauli matrices on one qubit: `1` if they anticommute and `0` if
not. -/
def form₁ (p q : ZMod 2 × ZMod 2) : ZMod 2 := p.1 * q.2 + p.2 * q.1

/-- The value `0` on the identity and `1` on `X, Y, Z`. -/
def weight₁ (p : ZMod 2 × ZMod 2) : ZMod 2 := p.1 + p.2 + p.1 * p.2

variable {J : Type*} [Fintype J]

variable (J) in
/-- **The symplectic form `B` and the parity `Q` of the weight** of Pauli strings. `B a b = 1` if
and only if `a` and `b` anticommute, and `Q a` is the number of qubits on which `a` is not the
identity, modulo two. -/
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

/-- The symplectic form of a string `a` with the string that is `p` on the qubit `j` and the
identity elsewhere only depends on `a j`. -/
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
