/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestMerge

/-!
# Dividing a forest into blocks with a bounded number of terminals

Let `f : A → V` place finitely many terminals at the vertices of a lattice and let `D` be a forest
of links (`ForestOn`). A map `g : V → V` divides the vertices into blocks, its fibres;
`load (g ∘ f) x` is the number of terminals in the block of `x`, and `Λ.changes D g` the number of
links of `D` between different blocks. Suppose that at every vertex the number of terminals plus
`t - 1` times the number of ends of links of `D` is at most `B` (`Fits D t B f`,
`LGTLean/Gauge/ForestMerge.lean`). Then there is a `g` with

    load (g ∘ f) x ≤ B for all x,    t · Λ.changes D g ≤ |A|.

Neither bound contains the number of vertices. One removes leaves one after the other: if at least
`t` terminals have been collected at a leaf, its link is cut; otherwise the terminals are moved to
the other end of the link.

## Main results

* `LGT.Lattice.ForestOn.partition`.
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

/-- The division for links `D` in an order in which leaves are removed (`Peels`): each block has at
most `B` terminals, and `t` times the number of cut links is at most the number of the terminals at
the endpoints of `D`. -/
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
/-- **Division of a forest.** If `Fits D t B f`, the vertices can be divided into blocks with at
most `B` terminals each, such that `t` times the number of the links of the forest between different
blocks is at most the number of all terminals. -/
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
