/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestGauge
import LGTLean.Gauge.PathNodup

/-!
# Prescribing holonomies on paths with disjoint links

Every nonempty path without repeated links can realize every holonomy.
Two such paths with disjoint links can realize two prescribed group elements
at once. They may share vertices. This is the nonvanishing step in the
screening question of arXiv:1701.06941, §4.2, lines 1757–1768.
-/

namespace LGT.Lattice.Path

variable {V E G : Type*} [DecidableEq E] [Group G] {Λ : Lattice V E} {x y z w : V}

/-- Vary the first link and set all others to the identity. -/
theorem surjective_holonomy (p : Λ.Path x y) (hn : 0 < p.length)
    (hp : p.links.card = p.length) :
    Function.Surjective (fun u : E → G ↦ p.holonomy u) := by
  intro g
  have h := nodup_linkList_of_card hp
  cases p with
  | nil => simp [length] at hn
  | forward e p =>
    rw [linkList_forward, List.nodup_cons] at h
    let u : E → G := Function.update 1 e g
    have hu : p.holonomy u = 1 := by
      refine (p.holonomy_eq_of_eq_on_links (v := 1) fun f hf ↦ ?_).trans (p.holonomy_one)
      rw [links_eq_toFinset_linkList, List.mem_toFinset] at hf
      exact Function.update_of_ne (show f ≠ e from fun a ↦ h.1 (a ▸ hf)) _ _
    exact ⟨u, by simp only [holonomy, hu, mul_one, u, Function.update_self]⟩
  | backward e p =>
    rw [linkList_backward, List.nodup_cons] at h
    let u : E → G := Function.update 1 e g⁻¹
    have hu : p.holonomy u = 1 := by
      refine (p.holonomy_eq_of_eq_on_links (v := 1) fun f hf ↦ ?_).trans (p.holonomy_one)
      rw [links_eq_toFinset_linkList, List.mem_toFinset] at hf
      exact Function.update_of_ne (show f ≠ e from fun a ↦ h.1 (a ▸ hf)) _ _
    exact ⟨u, by simp only [holonomy, hu, mul_one, u, Function.update_self, inv_inv]⟩

/-- Two paths can meet at vertices. Only their link sets need to be disjoint. -/
theorem exists_holonomy_eq_pair (p : Λ.Path x y) (q : Λ.Path z w) (hp : 0 < p.length)
    (hq : 0 < q.length) (hp' : p.links.card = p.length) (hq' : q.links.card = q.length)
    (hd : Disjoint p.links q.links) (g h : G) :
    ∃ u : E → G, p.holonomy u = g ∧ q.holonomy u = h := by
  obtain ⟨a, ha⟩ := p.surjective_holonomy hp hp' g
  obtain ⟨b, hb⟩ := q.surjective_holonomy hq hq' h
  refine ⟨fun e ↦ if e ∈ p.links then a e else b e, ?_, ?_⟩
  · exact (p.holonomy_eq_of_eq_on_links (v := a) fun _ he ↦ ite_eq_left he).trans ha
  · exact (q.holonomy_eq_of_eq_on_links (v := b) fun _ he ↦
      ite_eq_right (Finset.disjoint_left.mp hd.symm he)).trans hb

end LGT.Lattice.Path
