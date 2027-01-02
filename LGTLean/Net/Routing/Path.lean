/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Finset.Card

/-!
# A calculus of reversible changes of local information

A record is specified by the relation of indistinguishability on
the possible inputs and a storage test. Each change preserves the
joint information at two sites. Single-site changes are free.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S T Ω : Type*} {A B C : S → T} {i j : S} {n m : ℕ}
  {fit : T → Prop} {same : T → Ω → Ω → Prop}

/-- A preview of a reversible program. It need not decide how records
are represented on the physical registers. -/
inductive Path (fit : T → Prop) (same : T → Ω → Ω → Prop) :
    ℕ → (S → T) → (S → T) → Prop
  | refl {A : S → T} : Path fit same 0 A A
  | trans {n m : ℕ} {A B C : S → T} :
      Path fit same n A B → Path fit same m B C → Path fit same (n + m) A C
  | mono {n m : ℕ} {A B : S → T} : Path fit same n A B → n ≤ m → Path fit same m A B
  | step {i j : S} {n : ℕ} {A B : S → T} (hc : i = j ∨ 1 ≤ n)
      (ha : fit (A i) ∧ fit (A j)) (hb : fit (B i) ∧ fit (B j))
      (hfix : ∀ k, k ≠ i → k ≠ j → A k = B k)
      (h : ∀ x y, (same (A i) x y ∧ same (A j) x y) ↔
        (same (B i) x y ∧ same (B j) x y)) : Path fit same n A B

theorem Path.symm (h : Path fit same n A B) : Path fit same n B A := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih ih' => rw [Nat.add_comm]; exact ih'.trans ih
  | mono _ hn ih => exact ih.mono hn
  | step hc ha hb he h =>
    exact .step hc hb ha (fun k h h' ↦ (he k h h').symm) fun x y ↦ (h x y).symm

theorem Path.local (i : S) (ha : fit (A i)) (hb : fit (B i))
    (he : ∀ k, k ≠ i → A k = B k) (h : ∀ x y, same (A i) x y ↔ same (B i) x y) :
    Path fit same 0 A B :=
  .step (i := i) (j := i) (Or.inl rfl) ⟨ha, ha⟩ ⟨hb, hb⟩ (fun k h _ ↦ he k h)
    fun x y ↦ by simp only [h]

theorem Path.change (i j : S) (ha : fit (A i) ∧ fit (A j)) (hb : fit (B i) ∧ fit (B j))
    (he : ∀ k, k ≠ i → k ≠ j → A k = B k)
    (h : ∀ x y, (same (A i) x y ∧ same (A j) x y) ↔ (same (B i) x y ∧ same (B j) x y)) :
    Path fit same 1 A B :=
  .step (Or.inr le_rfl) ha hb he h

/-- Compute an extra record at one site from the old contents of two
sites, without modifying the second site. It may equal the first. -/
theorem Path.refine (i j : S) (ha : fit (A i) ∧ fit (A j)) (hb : fit (B i))
    (he : ∀ k, k ≠ i → A k = B k)
    (hs : ∀ x y, same (B i) x y → same (A i) x y)
    (h : ∀ x y, same (A i) x y → same (A j) x y → same (B i) x y) :
    Path fit same 1 A B := by
  by_cases hij : j = i
  · subst j
    exact (Path.local i ha.1 hb he (fun x y ↦ ⟨fun he ↦ h x y he he, hs x y⟩)).mono
      (Nat.zero_le _)
  have hj := he j hij
  refine .change i j ha ⟨hb, hj ▸ ha.2⟩ (fun k hk _ ↦ he k hk) (fun x y ↦ ?_)
  rw [← hj]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h x y h1 h2, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hs x y h1, h2⟩⟩

end ManyBody.Routing

end
