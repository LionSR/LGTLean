/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestPartition
import LGTLean.Gauge.ForestBasis
import LGTLean.Net.Wiring.RootedCuts

/-!
# The cost of separating a branch into small output blocks

Choose a maximal forest of the wiring. Its cuts cost at most one
edge per `t` terminals. All remaining wires are accounted for by
the join count and the allowed number of independent components.
-/

open Finset QuantumCircuit.Wiring

noncomputable section

namespace LGT.Lattice.Wiring

variable {V I : Type} [Fintype V] [Fintype I]
  (d : Diagram V) {a w k t : ℕ}

/-- Orientations come from the order of circuit layers. -/
def graph (d : Diagram V) : Lattice d.Node d.Edge :=
  ⟨fun e ↦ (d.ends e).1, fun e ↦ (d.ends e).2⟩

private theorem incidents (F : Finset d.Edge) (v : d.Node) :
    (graph d).incidences F v ≤ d.degree v := by
  have h : (graph d).incidences univ v ≤ d.degree v := by
    rw [incidences, sum_add_distrib]
    exact Nat.le_add_right ..
  exact le_trans (sum_le_sum_of_subset (subset_univ _)) h

private theorem capacity (ha : 0 < a) (ht : 0 < t) (h : d.Budget a w)
    (F : Finset d.Edge) : (graph d).Fits F t (2 * a * t) d.output := by
  intro v
  have hi := (incidents d F v).trans (h.ports v)
  have he : 2 * a * t = 2 * a + (t - 1) * (2 * a) := by
    rw [mul_comm (t - 1), ← mul_one_add, Nat.add_comm 1, Nat.sub_add_cancel ht]
  rw [he]
  exact Nat.add_le_add ((load_inj _ _).trans (by omega)) (Nat.mul_le_mul_left _ hi)

omit [Fintype V] in
private theorem chords (F : Finset d.Edge) (g : d.Node → d.Node) :
    splits d.ends g + F.card ≤ (graph d).changes F g + Fintype.card d.Edge := by
  have hh : (graph d).changes (univ \ F) g ≤ (univ \ F).card := by
    unfold changes
    simp only [← ite_not (_ = _) 1 0, sum_boole, Nat.cast_id]
    exact card_filter_le ..
  have he : (graph d).changes (univ \ F) g + (graph d).changes F g = splits d.ends g :=
    sum_sdiff (subset_univ F)
  rw [card_sdiff_of_subset (subset_univ _), card_univ] at hh
  have := card_le_univ F
  omega

theorem partition (ha : 0 < a) (ht : 0 < t) (h : d.Budget a w)
    (o : V) (b : I → V × V)
    (hc : ∀ p : V → Bool, (∀ i, p (b i).1 = p (b i).2) → ∀ v, p v = p o)
    (hs : ∀ p : d.Node → Bool, splits d.ends p = 0 → splits b (p ∘ d.output) ≤ k) :
    ∃ g : d.Node → d.Node, (∀ x, load (g ∘ d.output) x ≤ 2 * a * t) ∧
      t * (Fintype.card V + splits d.ends g) ≤ t * (w + 1 + k) + Fintype.card V := by
  classical
  obtain ⟨F, -, hf, hp⟩ := forest_basis (graph d) univ
  have hn := components d F (fun p he e ↦ hp p he e (mem_univ e)) o b hc hs
  obtain ⟨g, hg, hm⟩ := hf.partition (d.output o) d.output (capacity d ha ht h F)
  refine ⟨g, hg, ?_⟩
  have h0 := h.count
  have h1 := chords d F g
  have h2 : Fintype.card V + splits d.ends g ≤ w + 1 + k + (graph d).changes F g := by
    omega
  refine (Nat.mul_le_mul_left _ h2).trans ?_
  rw [mul_add]
  exact Nat.add_le_add_left hm _

end LGT.Lattice.Wiring

end
