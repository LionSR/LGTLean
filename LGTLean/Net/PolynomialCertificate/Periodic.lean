/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PolynomialCertificate.WeightedGrid
import Mathlib.Data.Nat.ModEq

/-!
# Compressing low-degree inputs to a periodic grid

The weights that separate the output can be very large. For
the lower-degree inputs, work modulo a much smaller period.
This file checks that the reduction still separates their slots.

Move the calculation to QICLean once the coefficient certificate
interface has been tested on the vertex inequalities.
-/

open Finset MvPolynomial

noncomputable section

namespace ManyBody.PolynomialCertificate

variable {n d l h q : ℕ} {w : Fin n → ℕ} {P M : MvPolynomial (Fin n) ℕ}
  {x : Fin n →₀ ℕ} {f : (Fin n → ℕ) → ℕ}

theorem sum_modEq {ι : Type*} {p r : ι → ℕ} (s : Finset ι)
    (h : ∀ i ∈ s, p i ≡ r i [MOD l]) : (∑ i ∈ s, p i) ≡ ∑ i ∈ s, r i [MOD l] := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, sum_empty]
  | @insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi ↦ h i (mem_insert_of_mem hi)))

def reduced (w : Fin n → ℕ) (l : ℕ) (i : Fin n) := w i % l

theorem loc_mod (w x : Fin n → ℕ) (l : ℕ) :
    loc (reduced w l) x % l = loc w x % l := by
  exact sum_modEq _ (p := fun i ↦ x i * reduced w l i) (r := fun i ↦ x i * w i)
    fun i _ ↦ (Nat.mod_modEq _ _).mul_left _

/-- Exclude positive differences divisible by the period. -/
def noOverlap (l a : ℕ) : ℕ → Bool
  | 0 => true
  | d + 1 => noOverlap l a d && ((a &&& (a >>> (l * (d + 1)))) == 0)

theorem noOverlap_disjoint {a i j : ℕ} (h : noOverlap l a d = true)
    (hi : a.testBit i = true) (hj : a.testBit j = true) (he : j ≤ d * l)
    (hij : i ≡ j [MOD l]) : j ≤ i := by
  by_contra! hn
  obtain ⟨k, rfl⟩ := (Nat.modEq_iff_exists_eq_add hn.le).mp hij
  have hp : 0 < l := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
  have hk : k ≤ d := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [Nat.mul_comm l d]
    omega
  clear he hij
  induction d with
  | zero => simp [Nat.eq_zero_of_le_zero hk] at hn
  | succ d ih =>
    rw [noOverlap, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hd : k = d + 1
    · exact no_common_bit h.2 hi (by rw [Nat.testBit_shiftRight, ← hd, Nat.add_comm]; exact hj)
    exact ih h.1 (by omega)

/-- The full degree test is applied only to the smaller reduced weights. -/
def periodCheck (w : Fin n → ℕ) (d l : ℕ) : Bool :=
  let ws := List.ofFn (reduced w l)
  clear ws d && noOverlap l (slots 1 ws d) d

theorem separates_period (hl : 0 < l) (hc : periodCheck w d l = true)
    (x y : Fin n → ℕ) (hx : (∑ i, x i) ≤ d) (hy : (∑ i, y i) ≤ d)
    (he : loc w x % l = loc w y % l) : x = y := by
  rw [periodCheck, Bool.and_eq_true] at hc
  have hw (i) : reduced w l i ≤ l := (Nat.mod_lt _ hl).le
  rw [← loc_mod, ← loc_mod w y] at he
  apply separates_of_clear hc.1 x y hx hy
  have hb := slots_bit (reduced w l) hx
  have hb' := slots_bit (reduced w l) hy
  exact le_antisymm
    (noOverlap_disjoint hc.2 hb' hb (Nat.le_of_lt_succ (loc_bound hw x hx)) he.symm)
    (noOverlap_disjoint hc.2 hb hb' (Nat.le_of_lt_succ (loc_bound hw y hy)) he)

end ManyBody.PolynomialCertificate

end
