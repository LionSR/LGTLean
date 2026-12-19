/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.NoncommRing

/-!
# Odd orders of perturbation theory vanish under a parity

Let `Π` be a parity, an operator that every term of the unperturbed Hamiltonian commutes with,
and let the perturbation `V` anticommute with it, `Π V = -V Π`. If the projection `P₀` onto the
unperturbed low-energy sector lies in the eigenspace `+1` of `Π` (`P₀ Π = P₀`), then every term of
odd order of perturbation theory, a product `P₀ X₁ X₂ ⋯ X_k P₀` with an odd number of factors
anticommuting with `Π` and the rest (resolvents, projections) commuting with it, vanishes.

In the loop method of Zohar, Cirac and Reznik, heavy ancillary fermions sit on special vertices
of one sublattice of a bipartite lattice; a hop changes the sublattice of the fermion, so it
anticommutes with the parity of the sublattice occupied, and only even orders survive. The
plaquette then appears at fourth order, the second nonvanishing one.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312, lines 2367–2379 ("the perturbative series of
the gauge-matter Hamiltonian contains only even orders").

## Main results

* `LGT.ParityOrders.AntiCommute.mul`, `LGT.ParityOrders.AntiCommute.mul_commute`, … — products of
  commuting and anticommuting factors.
* `LGT.ParityOrders.proj_mul_proj_eq_zero` — `P₀ X P₀ = 0` for `X` anticommuting with `Π`.
* `LGT.ParityOrders.proj_prod_proj_eq_zero` — the same for a product with an odd number of
  anticommuting factors.
-/

namespace LGT

namespace ParityOrders

variable {A : Type*} [Ring A]

/-- `X` anticommutes with the parity `Pi`: `Pi X = -X Pi`. -/
def AntiCommute (Pi X : A) : Prop :=
  Pi * X = -(X * Pi)

variable {Pi : A}

theorem AntiCommute.mul {X Y : A} (hX : AntiCommute Pi X) (hY : AntiCommute Pi Y) :
    Commute Pi (X * Y) := by
  unfold Commute SemiconjBy
  rw [← mul_assoc, hX, neg_mul, mul_assoc, hY, mul_neg, neg_neg, mul_assoc]

theorem AntiCommute.mul_commute {X Y : A} (hX : AntiCommute Pi X) (hY : Commute Pi Y) :
    AntiCommute Pi (X * Y) := by
  unfold AntiCommute
  rw [← mul_assoc, hX, neg_mul, mul_assoc, hY.eq, mul_assoc]

theorem AntiCommute.commute_mul {X Y : A} (hX : Commute Pi X) (hY : AntiCommute Pi Y) :
    AntiCommute Pi (X * Y) := by
  unfold AntiCommute
  rw [← mul_assoc, hX.eq, mul_assoc, hY, mul_neg, mul_assoc]

theorem AntiCommute.add {X Y : A} (hX : AntiCommute Pi X) (hY : AntiCommute Pi Y) :
    AntiCommute Pi (X + Y) := by
  unfold AntiCommute at *
  rw [mul_add, hX, hY, add_mul, neg_add]

/-- **First order vanishes**: `P₀ X P₀ = 0` when `X` anticommutes with `Π`, `P₀ Π = P₀` and
`Π P₀ = P₀`, in a ring where `2` is invertible. -/
theorem proj_mul_proj_eq_zero [Invertible (2 : A)] {P₀ X : A} (hP : P₀ * Pi = P₀)
    (hP' : Pi * P₀ = P₀) (hX : AntiCommute Pi X) : P₀ * X * P₀ = 0 := by
  have h : P₀ * X * P₀ = -(P₀ * X * P₀) := by
    calc P₀ * X * P₀ = P₀ * Pi * X * P₀ := by rw [hP]
      _ = P₀ * (Pi * X) * P₀ := by rw [mul_assoc P₀]
      _ = -(P₀ * X * (Pi * P₀)) := by rw [hX]; noncomm_ring
      _ = -(P₀ * X * P₀) := by rw [hP']
  have h2 : 2 * (P₀ * X * P₀) = 0 := by
    rw [two_mul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  rw [← one_mul (P₀ * X * P₀), ← invOf_mul_self (2 : A), mul_assoc, h2, mul_zero]

/-- A product of factors each commuting (`false`) or anticommuting (`true`) with `Π`
anticommutes with `Π` when the number of anticommuting factors is odd, and commutes with it
when it is even. -/
theorem prod_parity (l : List (A × Bool))
    (h : ∀ p ∈ l, if p.2 then AntiCommute Pi p.1 else Commute Pi p.1) :
    if Odd (l.countP (·.2)) then AntiCommute Pi (l.map Prod.fst).prod
      else Commute Pi (l.map Prod.fst).prod := by
  induction l with
  | nil => simp [Commute.one_right]
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    have ht := ih h.2
    have hx := h.1
    obtain ⟨X, b⟩ := x
    simp only [List.map_cons, List.prod_cons, List.countP_cons]
    cases b
    · simp only [Bool.false_eq_true, ite_false, add_zero] at hx ⊢
      split_ifs at ht ⊢
      · exact AntiCommute.commute_mul hx ht
      · exact hx.mul_right ht
    · simp only [ite_true, Nat.odd_add_one] at hx ⊢
      split_ifs at ht ⊢ with ho
      · exact hx.mul ht
      · exact hx.mul_commute ht

/-- **Odd orders vanish**: a product with an odd number of factors anticommuting with `Π`, and
the others commuting with it, has `P₀ X₁ ⋯ X_k P₀ = 0`. Source: arXiv:1503.02312,
lines 2373–2379. -/
theorem proj_prod_proj_eq_zero [Invertible (2 : A)] {P₀ : A} (hP : P₀ * Pi = P₀)
    (hP' : Pi * P₀ = P₀) (l : List (A × Bool))
    (h : ∀ p ∈ l, if p.2 then AntiCommute Pi p.1 else Commute Pi p.1)
    (hodd : Odd (l.countP (·.2))) : P₀ * (l.map Prod.fst).prod * P₀ = 0 := by
  have := prod_parity l h
  simp only [hodd, ite_true] at this
  exact proj_mul_proj_eq_zero hP hP' this

end ParityOrders

end LGT
