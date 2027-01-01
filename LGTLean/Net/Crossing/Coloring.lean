/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Nat.Basic

/-!
# Colorings subject to circuit constraints

A finite set of equality constraints costs at most one bit per pair.
If some freedom remains, any connected family of tests contains one
that can still be flipped. Repeating this gives a single coloring
with many simultaneous disagreements.

This belongs with the circuit model in QICLean.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Cut

variable {V : Type*} [Fintype V]
  {ι : Type*} {R : Finset (V × V)} {k : ℕ}

/-- If fewer than `n - 1` pairs must agree on `n` sites, there is a
nonconstant coloring agreeing on every specified pair. -/
theorem exists_free_color (o : V) (h : R.card + 1 < Fintype.card V) :
    ∃ d : V → Bool, (∀ e ∈ R, d e.1 = d e.2) ∧ ¬ ∀ v, d v = d o := by
  classical
  let F := fun f : V → Bool ↦ (f o, fun e : R ↦ f e.val.1 ^^ f e.val.2)
  have hc : Fintype.card (Bool × (R → Bool)) < Fintype.card (V → Bool) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_bool, mul_comm, ← pow_succ]
    exact Nat.pow_lt_pow_right (by decide) h
  obtain ⟨a, b, hn, he⟩ := Fintype.exists_ne_map_eq_of_card_lt F hc
  obtain ⟨ho, ht⟩ := Prod.mk.inj he
  refine ⟨fun v ↦ a v ^^ b v, fun e he ↦ ?_, fun h ↦ hn (funext fun v ↦ ?_)⟩
  · exact (show ∀ p q r s : Bool, (p ^^ q) = (r ^^ s) → (p ^^ r) = (q ^^ s)
      by decide) _ _ _ _ (congrFun ht ⟨e, he⟩)
  exact (show ∀ p q r s : Bool, p = q → (r ^^ s) = (p ^^ q) → r = s
    by decide) _ _ _ _ ho (h v)

/-- Select independent tests from any generating family of pair comparisons. -/
theorem many_disagreements (o : V) (a : ι → V × V)
    (ha : ∀ p : V → Bool, (∀ i, p (a i).1 = p (a i).2) → ∀ v, p v = p o)
    (hk : k ≤ Fintype.card V - (R.card + 1)) :
    ∃ (p : V → Bool) (S : Finset ι), S.card = k ∧ (∀ e ∈ R, p e.1 = p e.2) ∧
      ∀ i ∈ S, p (a i).1 ≠ p (a i).2 := by
  classical
  induction k with
  | zero => exact ⟨fun _ ↦ false, ∅, rfl, fun _ _ ↦ rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p, S, hs, hp, ht⟩ := ih (by omega)
    have hlt : (R ∪ S.image a).card + 1 < Fintype.card V := by
      have h1 := card_union_le R (S.image a)
      have h2 := card_image_le (s := S) (f := a)
      omega
    obtain ⟨d, hd, hn⟩ := exists_free_color o hlt
    obtain ⟨i, hi⟩ := not_forall.1 (mt (ha d) hn)
    have hsame j (hj : j ∈ S) := hd _ (mem_union_right R (mem_image_of_mem a hj))
    have hi' : i ∉ S := fun h ↦ hi (hsame _ h)
    have hc : (insert i S).card = k + 1 := by rw [card_insert_of_notMem hi', hs]
    by_cases he : p (a i).1 = p (a i).2
    · refine ⟨fun v ↦ p v ^^ d v, insert i S, hc, fun e h ↦ ?_, fun j hj ↦ ?_⟩
      all_goals dsimp only
      · rw [hp _ h, hd _ (mem_union_left _ h)]
      rcases mem_insert.1 hj with rfl | h
      · rw [he]
        exact (show ∀ a b c : Bool, b ≠ c → (a ^^ b) ≠ (a ^^ c) by decide) _ _ _ hi
      rw [hsame _ h]
      exact (show ∀ a b c : Bool, a ≠ b → (a ^^ c) ≠ (b ^^ c) by decide) _ _ _ (ht j h)
    exact ⟨p, insert i S, hc, hp, fun j hj ↦ (mem_insert.1 hj).elim
      (fun h ↦ h.symm ▸ he) (ht j)⟩

end QuantumCircuit.Cut

end
