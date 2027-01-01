/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.Tactic.NoncommRing

/-!
# Fermions in the occupation number basis

A state of fermion modes `0, 1, 2, …` is a natural number whose binary digits are the occupation
numbers. The operators `create m` and `annihilate m` carry the sign of the occupied modes below `m`.
They satisfy the canonical anticommutation relations (`annihilate_mul_create` and following). The
kernel can compute with this basis.
`commutator_bilinear` gives the commutator of two bilinears `ψ†_m ψ_n`.

These statements mention no gauge theory and belong in QICLean. They are used in
`LGTLean/Models/StrongCouplingQCD/HadronStates.lean`. -/

open Finset

namespace LGT.StrongCoupling

/-- The Fock space of the fermion modes `0, 1, 2, …`, with the occupation numbers in binary. -/
abbrev Fock : Type := ℕ →₀ ℂ

/-- The state with the occupation of the mode `m` changed. -/
def toggle (s m : ℕ) : ℕ := s ^^^ 2 ^ m

/-- The sign of the occupied modes below `m`. -/
def sgn (s : ℕ) : ℕ → ℤ
  | 0 => 1
  | m + 1 => if s.testBit m then -sgn s m else sgn s m

theorem testBit_toggle (s m n : ℕ) :
    (toggle s m).testBit n = if m = n then !s.testBit n else s.testBit n := by
  rw [toggle, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases h : m = n <;> simp [h]

theorem toggle_toggle (s m : ℕ) : toggle (toggle s m) m = s := by
  simp [toggle]

theorem toggle_comm (s m n : ℕ) : toggle (toggle s m) n = toggle (toggle s n) m := by
  simp only [toggle, Nat.xor_assoc, Nat.xor_comm (2 ^ m)]

theorem sgn_mul_self (s m : ℕ) : sgn s m * sgn s m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [sgn]; split_ifs <;> simp [ih]

theorem sgn_toggle (s m n : ℕ) :
    sgn (toggle s n) m = if n < m then -sgn s m else sgn s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sgn, sgn, ih, testBit_toggle]
    rcases lt_trichotomy n m with h | h | h
    · simp only [h.ne, h, h.trans (Nat.lt_succ_self m), ite_true, ite_false]
      split_ifs <;> rfl
    · subst h
      cases s.testBit n <;> simp
    · have h1 : ¬ n < m := by omega
      have h2 : ¬ n < m + 1 := by omega
      simp only [h.ne', h1, h2, ite_false]

/-- The operator that creates a fermion in the mode `m`. -/
noncomputable def create (m : ℕ) : Module.End ℂ Fock :=
  Finsupp.lsum ℂ fun s ↦ LinearMap.toSpanSingleton ℂ Fock
    (if s.testBit m then 0 else Finsupp.single (toggle s m) (sgn s m : ℂ))

/-- The operator that annihilates a fermion in the mode `m`. -/
noncomputable def annihilate (m : ℕ) : Module.End ℂ Fock :=
  Finsupp.lsum ℂ fun s ↦ LinearMap.toSpanSingleton ℂ Fock
    (if s.testBit m then Finsupp.single (toggle s m) (sgn s m : ℂ) else 0)

theorem create_single (m s : ℕ) (c : ℂ) : create m (Finsupp.single s c) =
    if s.testBit m then 0 else Finsupp.single (toggle s m) (c * sgn s m) := by
  simp only [create, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

theorem annihilate_single (m s : ℕ) (c : ℂ) : annihilate m (Finsupp.single s c) =
    if s.testBit m then Finsupp.single (toggle s m) (c * sgn s m) else 0 := by
  simp only [annihilate, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]
  split_ifs <;> simp

theorem sgn_cast_mul_self (s m : ℕ) : (sgn s m : ℂ) * sgn s m = 1 := by
  exact_mod_cast sgn_mul_self s m

/-- `ψ_m ψ†_n + ψ†_n ψ_m = δ_{mn}`. -/
theorem annihilate_mul_create (m n : ℕ) :
    annihilate m * create n + create n * annihilate m = if m = n then 1 else 0 := by
  refine Finsupp.lhom_ext fun s c ↦ ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, create_single, annihilate_single]
  by_cases hmn : m = n
  · subst hmn
    cases h : s.testBit m
    · simp [annihilate_single, testBit_toggle, h, toggle_toggle, sgn_toggle, mul_assoc,
        sgn_cast_mul_self]
    · simp [create_single, testBit_toggle, h, toggle_toggle, sgn_toggle, mul_assoc,
        sgn_cast_mul_self]
  · have hnm : n ≠ m := Ne.symm hmn
    cases h1 : s.testBit m <;> cases h2 : s.testBit n <;>
      simp [create_single, annihilate_single, testBit_toggle, h1, h2, hmn, hnm, toggle_comm s n m,
        sgn_toggle]
    rw [← Finsupp.single_add, Finsupp.single_eq_zero]
    rcases lt_or_gt_of_ne hmn with h | h
    · simp [h, h.not_gt]; ring
    · simp [h, h.not_gt]; ring

/-- `ψ†_m ψ†_n + ψ†_n ψ†_m = 0`. -/
theorem create_mul_create (m n : ℕ) : create m * create n + create n * create m = 0 := by
  refine Finsupp.lhom_ext fun s c ↦ ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, create_single]
  by_cases hmn : m = n
  · subst hmn
    cases h : s.testBit m <;> simp [create_single, testBit_toggle, h]
  · have hnm : n ≠ m := Ne.symm hmn
    cases h1 : s.testBit m <;> cases h2 : s.testBit n <;>
      simp [create_single, testBit_toggle, h1, h2, hmn, hnm, toggle_comm s n m, sgn_toggle]
    rw [← Finsupp.single_add, Finsupp.single_eq_zero]
    rcases lt_or_gt_of_ne hmn with h | h
    · simp [h, h.not_gt]; ring
    · simp [h, h.not_gt]; ring

/-- `ψ_m ψ_n + ψ_n ψ_m = 0`. -/
theorem annihilate_mul_annihilate (m n : ℕ) :
    annihilate m * annihilate n + annihilate n * annihilate m = 0 := by
  refine Finsupp.lhom_ext fun s c ↦ ?_
  simp only [LinearMap.add_apply, Module.End.mul_apply, annihilate_single]
  by_cases hmn : m = n
  · subst hmn
    cases h : s.testBit m <;> simp [annihilate_single, testBit_toggle, h]
  · have hnm : n ≠ m := Ne.symm hmn
    cases h1 : s.testBit m <;> cases h2 : s.testBit n <;>
      simp [annihilate_single, testBit_toggle, h1, h2, hmn, hnm, toggle_comm s n m, sgn_toggle]
    rw [← Finsupp.single_add, Finsupp.single_eq_zero]
    rcases lt_or_gt_of_ne hmn with h | h
    · simp [h, h.not_gt]; ring
    · simp [h, h.not_gt]; ring

/-- The commutator of two products, from the anticommutators of their factors. -/
theorem commutator_of_anticommute {R : Type*} [Ring R] {a b c d : R} {P Q : Prop} [Decidable P]
    [Decidable Q] (h1 : b * c + c * b = if P then 1 else 0) (h2 : d * a + a * d = if Q then 1 else
0)     (h3 : a * c + c * a = 0) (h4 : b * d + d * b = 0) :
    a * b * (c * d) - c * d * (a * b) = (if P then a * d else 0) - if Q then c * b else 0 := by
  have e1 : b * c = (if P then 1 else 0) - c * b := eq_sub_of_add_eq h1
  have e2 : d * a = (if Q then 1 else 0) - a * d := eq_sub_of_add_eq h2
  have e3 : a * c = -(c * a) := eq_neg_of_add_eq_zero_left h3
  have e4 : b * d = -(d * b) := eq_neg_of_add_eq_zero_left h4
  calc _ = a * (b * c) * d - c * (d * a) * b := by noncomm_ring
    _ = a * (if P then 1 else 0) * d - c * (if Q then 1 else 0) * b -
          (a * c) * (b * d) + (c * a) * (d * b) := by
        rw [e1, e2]; noncomm_ring
    _ = _ := by
        rw [e3, e4]
        by_cases h : P <;> by_cases h' : Q <;> simp [h, h']

/-- `[ψ†_m ψ_n, ψ†_p ψ_q] = δ_{np} ψ†_m ψ_q - δ_{qm} ψ†_p ψ_n`. -/
theorem commutator_bilinear (m n p q : ℕ) :
    create m * annihilate n * (create p * annihilate q) -
        create p * annihilate q * (create m * annihilate n) =
      (if n = p then create m * annihilate q else 0) -
        if q = m then create p * annihilate n else 0 :=
  commutator_of_anticommute (annihilate_mul_create n p) (annihilate_mul_create q m)
    (create_mul_create m p) (annihilate_mul_annihilate n q)

end LGT.StrongCoupling
