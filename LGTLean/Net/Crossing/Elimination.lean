/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Prod

/-!
# Selecting a triangular subsystem of local equations

If each of several tests determines one variable from at most `s-1`
others, with at most `t` tests per variable, one can eliminate at
least a fraction `1/(s t)` of the number of tests in variables.
Dependency sets can overlap.

This belongs with local constraint systems in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody.Crossing

variable {V I : Type*} [DecidableEq V] [Fintype I]

/-- Pick variables whose values are determined by all the others.
The predicate in the conclusion can be agreement of any two solutions. -/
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
