/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestMerge

/-!
# A terminal-weighted partition of a forest

Cut one edge whenever the detached part already contains at least
`t` terminals. Smaller parts are merged into the adjacent node.
Both the block capacity and the charge for every cut refer only to
the output terminals, irrespective of the size of the forest.
-/

open Finset QuantumCircuit.Wiring

noncomputable section

namespace LGT.Lattice

variable {V E A : Type*} [DecidableEq V] [DecidableEq E] [Fintype A]
  {Λ : Lattice V E} {D S : Finset E} {e : E}

variable {U : Finset V} {w : List (E × Bool)} {t B : ℕ}

private theorem endpoints_sub (Λ : Lattice V E) (e : E) (D : Finset E) :
    Λ.endpoints D ⊆ Λ.endpoints (insert e D) := by
  simp only [endpoints, image_insert]
  exact union_subset_union (subset_insert ..) (subset_insert ..)

theorem Peels.partition (h : Λ.Peels D U w) (f : A → V) (hf : Λ.Fits D t B f) :
    ∃ g : V → V, (∀ x, load (g ∘ f) x ≤ B) ∧
      t * Λ.changes D g ≤ ∑ v ∈ Λ.endpoints D, load f v := by
  induction h generalizing f with
  | nil =>
    exact ⟨id, fun x ↦ le_trans (Nat.le_add_right ..) (hf x), by simp [changes]⟩
  | @cons e s D S w he hd hv h ih =>
    have hs := endpoints_sub Λ e D
    have hu := Λ.tip_mem (mem_insert_self e D) s
    by_cases ht : load f (Λ.tip e s) < t
    · obtain ⟨g, hg, hc⟩ := ih _ (hf.merge he ht)
      refine ⟨g ∘ Function.update id (Λ.tip e s) (Λ.tip e (!s)), hg, ?_⟩
      rw [changes_merge g he hv]
      exact hc.trans (sum_load_redirect f _ hu hs)
    obtain ⟨g, hg, hc⟩ := ih f hf.drop
    refine ⟨g, hg, ?_⟩
    have hm : ∑ v ∈ insert (Λ.tip e s) (Λ.endpoints D), load f v ≤
        ∑ v ∈ Λ.endpoints (insert e D), load f v :=
      sum_le_sum_of_subset (insert_subset hu hs)
    rw [sum_insert hv] at hm
    refine le_trans ?_ hm
    rw [changes, sum_insert he, mul_add]
    exact Nat.add_le_add
      (by split <;> simp only [mul_zero, mul_one] <;> omega) hc

variable [Finite V] in
theorem ForestOn.partition (h : Λ.ForestOn D) (o : V) (f : A → V)
    (hf : Λ.Fits D t B f) :
    ∃ g : V → V, (∀ x, load (g ∘ f) x ≤ B) ∧
      t * Λ.changes D g ≤ Fintype.card A := by
  classical
  obtain ⟨_, _, hp, -⟩ := h.schedule o
  obtain ⟨g, hg, hc⟩ := hp.partition f hf
  exact ⟨g, hg, hc.trans (sum_load_le ..)⟩

end LGT.Lattice

end
