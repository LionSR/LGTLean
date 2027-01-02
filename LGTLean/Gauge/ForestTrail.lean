/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestGauge
import LGTLean.Gauge.PathNodup
import LGTLean.Gauge.SpanningTree
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# Uniqueness of the path between two vertices of a forest

Let `s` be a set of links without cycles (`(Λ.sublattice s id).IsForest`) in a lattice with finitely
many vertices. Two paths in `s` with the same ends have the same holonomy for every configuration
with values in any group. Two paths in `s` with the same ends that use no link twice are equal. For
the proof one takes the configuration that assigns to each link the corresponding generator of the
free group: a path without repeated links gives a reduced word, from which its steps can be read
off.

## Main results

* `LGT.Lattice.Path.holonomy_eq_of_isForest`, `LGT.Lattice.Path.eq_of_isForest`.
-/

namespace LGT.Lattice.Path

variable {V E : Type*} {Λ : Lattice V E}

private theorem sigma_eq_of_steps_eq {x y : V} (p : Λ.Path x y) :
    ∀ {z : V} (q : Λ.Path z y), p.steps = q.steps →
      (⟨x, p⟩ : Σ v, Λ.Path v y) = ⟨z, q⟩ := by
  induction p with
  | nil x =>
    intro z q h
    cases q <;> simp_all
  | forward e p ih =>
    intro z q h
    cases q with
    | nil => simp at h
    | backward => simp at h
    | forward f r =>
      simp only [steps, List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, hr⟩ := h
      have hh := Sigma.mk.inj_iff.mp (ih r hr)
      rw [eq_of_heq hh.2]
  | backward e p ih =>
    intro z q h
    cases q with
    | nil => simp at h
    | forward => simp at h
    | backward f r =>
      simp only [steps, List.cons.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, hr⟩ := h
      have hh := Sigma.mk.inj_iff.mp (ih r hr)
      rw [eq_of_heq hh.2]

/-- A path with given ends is determined by the list of its links and the directions in which it
follows them. -/
theorem steps_injective {x y : V} : Function.Injective (steps (Λ := Λ) (x := x) (y := y)) :=
  fun p q h ↦ eq_of_heq (Sigma.mk.inj_iff.mp (sigma_eq_of_steps_eq p q h)).2

/-- The word of the steps of a path in the free group on the links is its holonomy for the
configuration `e ↦ e⁻¹`. The inverse appears because `steps` marks the links followed backwards with
`true`. -/
theorem mk_steps : ∀ {x y : V} (p : Λ.Path x y),
    FreeGroup.mk p.steps = p.holonomy (fun e ↦ (FreeGroup.of e)⁻¹)
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [holonomy, ← mk_steps p, ← FreeGroup.mk_eq_inv_of, FreeGroup.mul_mk]
    rfl
  | _, _, .backward e p => by
    rw [holonomy, ← mk_steps p, inv_inv, ← FreeGroup.mk_eq_of, FreeGroup.mul_mk]
    rfl

variable [DecidableEq E] {x y : V} {s : Finset E}

/-- The word of a path without repeated links is reduced. -/
theorem isReduced_steps {p : Λ.Path x y} (hp : p.links.card = p.length) :
    FreeGroup.IsReduced p.steps := by
  have hh := nodup_linkList_of_card hp
  rw [linkList, List.Nodup, List.pairwise_map] at hh
  exact (hh.imp (fun h he ↦ (h he).elim)).isChain

/-- Two paths with the same ends and with links in a common forest have the same holonomy. -/
theorem holonomy_eq_of_isForest [Finite V] {G : Type*} [Group G]
    (hf : (Λ.sublattice s id).IsForest) {p q : Λ.Path x y}
    (hp : p.links ⊆ s) (hq : q.links ⊆ s) (u : E → G) :
    p.holonomy u = q.holonomy u := by
  obtain ⟨g, hg⟩ := exists_potential_of_flow_eq_zero
    (fun _ r hr ↦ flow_eq_zero_of_links_subset hf r hr) u
  let v := fun e ↦ g (Λ.src e) * (1 : E → G) e * (g (Λ.dst e))⁻¹
  have he (e) (h : e ∈ s) : u e = v e := by simp [v, hg e h]
  rw [p.holonomy_eq_of_eq_on_links (v := v) (fun e h ↦ he e (hp h)),
    q.holonomy_eq_of_eq_on_links (v := v) (fun e h ↦ he e (hq h))]
  simp only [v, holonomy_conj, holonomy_one]

/-- Two paths with the same ends, without repeated links and with links in a common forest, are
equal. -/
theorem eq_of_isForest [Finite V] (hf : (Λ.sublattice s id).IsForest)
    {p q : Λ.Path x y} (hp : p.links.card = p.length) (hq : q.links.card = q.length)
    (hs : p.links ⊆ s) (ht : q.links ⊆ s) : p = q := by
  have hw : FreeGroup.mk p.steps = FreeGroup.mk q.steps := by
    rw [mk_steps, mk_steps]
    exact holonomy_eq_of_isForest hf hs ht _
  obtain ⟨r, hr, hr'⟩ := FreeGroup.Red.exact.mp hw
  exact steps_injective (((isReduced_steps hp).red_iff_eq.mp hr).symm.trans
    ((isReduced_steps hq).red_iff_eq.mp hr'))

end LGT.Lattice.Path
