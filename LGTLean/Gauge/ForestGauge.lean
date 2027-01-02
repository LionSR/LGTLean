/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Sublattice
import LGTLean.Gauge.Forest

/-!
# Gauge fixing on a forest of links

Let `s` be a set of links of a lattice without cycles (`(Λ.sublattice s id).IsForest`), and let
`u : E → G` be a configuration with values in an arbitrary group. Then there is a gauge
transformation `g` with `(g (src e))⁻¹ u e g (dst e) = 1` for all `e ∈ s`. The lattice need not be
connected, and no spanning tree is chosen. The condition on `s` is used in the form that every
closed path in `s` has the flow zero, that is, follows each link equally often in both directions.
The action on configurations follows arXiv:1409.3085v2, lines
356–362.

## Main results

* `LGT.Lattice.exists_gauge_one_of_isForest`, `LGT.Lattice.exists_potential_of_flow_eq_zero`.
-/

open Finset

namespace LGT.Lattice

variable {V E G : Type*} [DecidableEq E] {Λ : Lattice V E} {s : Finset E}

/-- A closed path with links in a forest follows each link equally often forwards and backwards. -/
theorem flow_eq_zero_of_links_subset [Finite V] (hf : (Λ.sublattice s id).IsForest)
    {x : V} (p : Λ.Path x x) (hp : p.links ⊆ s) : p.flow = 0 := by
  have he := hf.flow_eq_zero x (p.toSublattice s id hp)
  funext e
  by_cases h : e ∈ s
  · rw [← p.flow_toSublattice s id hp ⟨e, h⟩, he]
    rfl
  exact p.flow_eq_zero_of_notMem_links fun he ↦ h (hp he)

variable [Group G]

/-- If every closed path in `s` has the flow zero, every function `u` with values in a group has the
form `u e = g (src e) (g (dst e))⁻¹` on `s`. The group need not be commutative. -/
theorem exists_potential_of_flow_eq_zero
    (hf : ∀ x (p : Λ.Path x x), p.links ⊆ s → p.flow = 0) (u : E → G) :
    ∃ g : V → G, ∀ e ∈ s, g (Λ.src e) = u e * g (Λ.dst e) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp⟩
  | @insert e s he ih =>
    obtain ⟨g, hg⟩ := ih fun x p hp ↦ hf x p (hp.trans (subset_insert _ _))
    let S := fun v ↦ ∃ p : Λ.Path v (Λ.src e), p.links ⊆ s
    have hs : S (Λ.src e) := ⟨.nil _, empty_subset _⟩
    have ht : ¬ S (Λ.dst e) := by
      rintro ⟨p, hp⟩
      have hh := congrFun (hf _ (.forward e p) (insert_subset_insert e hp)) e
      have hn : e ∉ p.links := fun h ↦ he (hp h)
      simp [Path.flow, p.flow_eq_zero_of_notMem_links hn] at hh
    have hi (a : E) (ha : a ∈ s) : S (Λ.src a) ↔ S (Λ.dst a) := by
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨.backward a p, insert_subset ha hp⟩
      rintro ⟨p, hp⟩
      exact ⟨.forward a p, insert_subset ha hp⟩
    let h := (g (Λ.src e))⁻¹ * (u e * g (Λ.dst e))
    refine ⟨fun v ↦ if S v then g v * h else g v, fun a ha ↦ ?_⟩
    rcases mem_insert.mp ha with rfl | ha
    · simp [hs, ht, h]
    simp only [hi a ha, hg a ha]
    split <;> simp only [mul_assoc]

/-- **Gauge fixing on a forest.** For every configuration some gauge transformation makes all links
of the forest equal to `1`. -/
theorem exists_gauge_one_of_isForest [Finite V] (hf : (Λ.sublattice s id).IsForest)
    (u : E → G) :
    ∃ g : V → G, ∀ e ∈ s, (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) = 1 := by
  obtain ⟨g, hg⟩ := exists_potential_of_flow_eq_zero
    (fun _ p hp ↦ flow_eq_zero_of_links_subset hf p hp) u
  exact ⟨g, fun e he ↦ by rw [mul_assoc, ← hg e he, inv_mul_cancel]⟩

/-- The holonomy of a path depends only on the values on its links. -/
theorem Path.holonomy_eq_of_eq_on_links
    {u v : E → G} : ∀ {x y : V} (p : Λ.Path x y),
    (∀ e ∈ p.links, u e = v e) → p.holonomy u = p.holonomy v
  | _, _, .nil _, _ => rfl
  | _, _, .forward e p, h => by
    rw [Lattice.Path.holonomy, Lattice.Path.holonomy, h e (Finset.mem_insert_self _ _),
      p.holonomy_eq_of_eq_on_links (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]
  | _, _, .backward e p, h => by
    rw [Lattice.Path.holonomy, Lattice.Path.holonomy, h e (Finset.mem_insert_self _ _),
      p.holonomy_eq_of_eq_on_links (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]

end LGT.Lattice
