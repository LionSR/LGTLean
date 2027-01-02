/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Diagram
import LGTLean.Net.Crossing.Coloring
import Mathlib.Data.Fintype.Sum

/-!
# Counting components from terminal comparisons

The selected edges already force agreement on all internal wires.
Adding all the terminal comparisons then forces a constant binary
coloring. Hence the number of components is at most one more than
the largest number of simultaneous terminal disagreements.

This graph argument belongs with the circuit estimates in QICLean.
-/

open Finset

noncomputable section

namespace QuantumCircuit.Wiring

variable {V I : Type} [Fintype I] (d : Diagram V)

theorem components (F : Finset d.Edge)
    (hf : ∀ p : d.Node → Bool, (∀ e ∈ F, p (d.ends e).1 = p (d.ends e).2) →
      ∀ e, p (d.ends e).1 = p (d.ends e).2)
    (o : V) (a : I → V × V)
    (hc : ∀ p : V → Bool, (∀ i, p (a i).1 = p (a i).2) → ∀ v, p v = p o)
    {k : ℕ} (hb : ∀ p : d.Node → Bool, splits d.ends p = 0 → splits a (p ∘ d.output) ≤ k) :
    Fintype.card d.Node ≤ F.card + 1 + k := by
  let b : d.Edge ⊕ I → d.Node × d.Node :=
    Sum.elim d.ends (fun i ↦ (d.output (a i).1, d.output (a i).2))
  have h (p : d.Node → Bool) (hp : ∀ i, p (b i).1 = p (b i).2) (v : d.Node) :
      p v = p (d.output o) :=
    d.rooted p (fun e ↦ hp (.inl e)) _ (hc (p ∘ d.output) (fun i ↦ hp (.inr i))) v
  obtain ⟨p, S, hs, he, hd⟩ := Cut.many_disagreements (d.output o) b h
    (R := F.image d.ends) le_rfl
  have hz := (splits_eq_zero d.ends p).2 (hf p (fun e he' ↦ he _ (mem_image_of_mem _ he')))
  have ht : S.card ≤ splits b p := by
    rw [splits_eq]
    exact card_le_card fun i hi ↦ mem_filter.2 ⟨mem_univ _, hd i hi⟩
  have hh : splits b p = splits d.ends p + splits a (p ∘ d.output) := by
    rw [splits, Fintype.sum_sum_type]
    rfl
  rw [hh, hz, zero_add] at ht
  have := ht.trans (hb p hz)
  have := card_image_le (s := F) (f := d.ends)
  omega

end QuantumCircuit.Wiring

end
