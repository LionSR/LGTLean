/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod

/-!
# Choosing many variables determined by the others

Let `V` be a set of variables, `I` a finite set, and `S` a finite set of pairs `(v, i)`. The pair
`(v, i)` stands for a test that determines the variable `v` from the other variables of a finite
set `W (v, i)` containing `v`. If each `W (v, i)` has at most `s` elements, there is a set `T` of
variables with

    |S| ≤ s |I| |T|

such that the variables outside `T` determine all of them. Determination is expressed by a
predicate `P` on variables, for example equality of the values of two solutions: if `P` holds
outside `T` and each test in `S` propagates it, from `W (v, i)` without `v` to `v`, then `P` holds
everywhere.

The set `T` is chosen greedily. Having taken a pair `(v, i)`, discard all pairs whose variable
lies in `W (v, i)`; these are at most `s |I|`.

## Main results

* `ManyBody.Crossing.triangular`.
-/

open Finset

noncomputable section

namespace ManyBody.Crossing

variable {V I : Type*} [DecidableEq V] [Fintype I]

/-- Let `S` be a finite set of pairs `(v, i)` and `W (v, i)` finite sets containing `v` with at
most `s` elements. There is a set `T` of first components of `S` with `|S| ≤ s |I| |T|` such that
every predicate `P` holds everywhere if it holds outside `T` and if, for each `(v, i) ∈ S`, it
holds at `v` whenever it holds at the other elements of `W (v, i)`. -/
theorem triangular (S : Finset (V × I)) (W : V × I → Finset V) {s : ℕ}
    (hm : ∀ i, i.1 ∈ W i) (hc : ∀ i, (W i).card ≤ s) :
    ∃ T : Finset V, T ⊆ S.image Prod.fst ∧ S.card ≤ s * Fintype.card I * T.card ∧
      ∀ P : V → Prop, (∀ v ∉ T, P v) →
        (∀ i ∈ S, (∀ v ∈ W i, v ≠ i.1 → P v) → P i.1) → ∀ v, P v := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨i, hi⟩ := hn
      let B := W i ×ˢ (univ : Finset I)
      have hmem (j : V × I) : j ∈ B ↔ j.1 ∈ W i := by simp [B]
      have hb : B.card ≤ s * Fintype.card I := by
        rw [show B = W i ×ˢ (univ : Finset I) from rfl, card_product, card_univ]
        exact Nat.mul_le_mul_right _ (hc i)
      have hs : S \ B ⊂ S := ⟨sdiff_subset, fun h ↦
        (mem_sdiff.1 (h hi)).2 ((hmem i).2 (hm i))⟩
      obtain ⟨T, ht, ht', hp⟩ := ih _ hs
      have hn (v) (hv : v ∈ W i) : v ∉ T := by
        intro h
        obtain ⟨j, hj, rfl⟩ := mem_image.1 (ht h)
        exact (mem_sdiff.1 hj).2 ((hmem j).2 hv)
      refine ⟨insert i.1 T, insert_subset (mem_image_of_mem _ hi)
        (ht.trans (image_mono Prod.fst hs.1)), ?_, fun P hP hstep ↦ ?_⟩
      · rw [card_insert_of_notMem (hn _ (hm _)), Nat.mul_add, Nat.mul_one]
        exact card_le_card_sdiff_add_card.trans (Nat.add_le_add ht' hb)
      have ho : P i.1 := hstep _ hi (fun v hv he ↦ hP v
        (fun h ↦ (mem_insert.1 h).elim he (hn _ hv)))
      refine hp P (fun v h ↦ ?_) (fun j hj ↦ hstep j (hs.1 hj))
      by_cases hv : v = i.1
      · exact hv.symm ▸ ho
      exact hP _ (by simp [h, hv])
    rw [not_nonempty_iff_eq_empty.1 hn]
    exact ⟨∅, empty_subset _, by simp, fun P h _ v ↦ h v (notMem_empty _)⟩

end ManyBody.Crossing

end
