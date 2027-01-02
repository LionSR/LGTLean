/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Path
import LGTLean.Net.Routing.Extend
import LGTLean.Net.ReversibleUpdate

/-!
# Compiling reversible data movement into unitary gates

The physical geometry offers every pair of sites at cost one and
all local permutations for free. No measurements are needed.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S R Ω : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]
  {X Y Z : Ω → S → R} {i j : S} {k m : ℕ}

/-- All-to-all two-site interactions. A repeated site is a private gate. -/
abbrev pairs (S : Type) [DecidableEq S] : QuantumCircuit.Geometry S where
  Cell := S × S
  cell z := {z.1, z.2}
  cost z := if z.1 = z.2 then 0 else 1

/-- Move every promised basis state to its destination, with no phase. -/
def Moves (n : ℕ) (X Y : Ω → S → R) :=
  ∃ (U : Matrix (S → R) (S → R) ℂ) (F : (S → R) → S → R),
    IsGateProduct (X := fun _ ↦ R) (pairs S) n U ∧ Implements U F ∧ ∀ x, F (X x) = Y x

theorem Moves.refl : Moves 0 X X :=
  ⟨1, id, IsGateProduct.one .., implements_one, fun _ ↦ rfl⟩

theorem Moves.trans (h : Moves k X Y) (h' : Moves m Y Z) : Moves (k + m) X Z := by
  obtain ⟨U, f, hu, hf, h⟩ := h
  obtain ⟨V, g, hv, hg, h'⟩ := h'
  exact ⟨V * U, g ∘ f, (hv.mul hu).mono (Nat.add_comm ..).le, hg.mul hf,
    fun x ↦ by rw [Function.comp_apply, h, h']⟩

theorem Moves.mono (h : Moves k X Y) (hm : k ≤ m) : Moves m X Y := by
  obtain ⟨U, f, hu, hf, h⟩ := h
  exact ⟨U, f, hu.mono hm, hf, h⟩

theorem Moves.step (i j : S) (hc : i = j ∨ 1 ≤ k)
    (he : ∀ x s, s ≠ i → s ≠ j → X x s = Y x s)
    (h : ∀ x y, (X x i = X y i ∧ X x j = X y j) ↔ (Y x i = Y y i ∧ Y x j = Y y j)) :
    Moves k X Y := by
  have hh (x y) : (∀ s ∈ ({i, j} : Finset S), X x s = X y s) ↔
      ∀ s ∈ ({i, j} : Finset S), Y x s = Y y s := by simpa using h x y
  obtain ⟨e, hf, hfix, hloc⟩ := local_perm {i, j} hh (fun x s hs ↦ he x s
    (fun h ↦ hs (by simp [h])) (fun h ↦ hs (by simp [h])))
  have ht := perm_supported (X := fun _ ↦ R) e {i, j} hfix hloc
  have hu := Unitary.star_mem
    (show e.permMatrix ℂ ∈ unitary (Matrix (S → R) (S → R) ℂ)
      from e.permMatrix_mem_unitaryGroup)
  refine ⟨(e.permMatrix ℂ)ᴴ, e, ?_, fun f ↦ ?_, hf⟩
  · apply (IsGateProduct.of_mem_supportedOperators (Γ := pairs S) (b := (i, j))
      (X := fun _ ↦ R) hu (star_mem ht)).mono
    change (if i = j then 0 else 1) ≤ _
    split
    · exact Nat.zero_le _
    rename_i hne
    exact hc.resolve_left hne
  rw [conjTranspose_conjTranspose]
  exact permMatrix_mulVec e


/-- The bound of the reversible program is a bound on actual two-site
gates. The same circuit works for every input, including superpositions. -/
theorem Path.compile {T : Type*} {fit : T → Prop} {same : T → Ω → Ω → Prop}
    {A B : S → T} (h : Path fit same k A B) (code : T → Ω → R)
    (hc : ∀ t, fit t → ∀ x y, code t x = code t y ↔ same t x y) :
    Moves k (fun x i ↦ code (A i) x) (fun x i ↦ code (B i) x) := by
  induction h with
  | refl => exact .refl
  | trans _ _ ih ih' => exact ih.trans ih'
  | mono _ hn ih => exact ih.mono hn
  | @step i j n A B hh ha hb he hp =>
    refine Moves.step i j hh (fun x s h1 h2 ↦ congrArg (fun t ↦ code t x) (he s h1 h2))
      fun x y ↦ ?_
    simp only [hc _ ha.1, hc _ ha.2, hc _ hb.1, hc _ hb.2]
    exact hp x y

end ManyBody.Routing

end
