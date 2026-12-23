/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import Mathlib.Data.Finset.Card

/-!
# Leafless sets of links

In a gauge-invariant state of a pure gauge theory without charges no link carries electric flux
into a vertex that no other flux touches: the representation of the gauge group at that vertex
would be a nontrivial irreducible one, without an invariant vector. The links that carry flux form
a *leafless* set. For an abelian group the Gauss law gives more, since the flux through every cut
vanishes, and the links that carry flux form a bridgeless set
(`LGT.Lattice.IsDivergenceFree.isBridgeless`). For a nonabelian group they need not: two loops
joined by a link in the adjoint representation carry an invariant state.

This file proves that a nonempty finite leafless set contains a nonempty bridgeless set. A lower
bound on the number of links of a nonempty bridgeless set, such as the four links of a plaquette on
the square lattice, is therefore also one for the leafless sets.

The statement is elementary graph theory: a finite graph without a vertex of degree one that has an
edge contains a cycle. The source of its use, "in order to respect Gauss's law … the eigenstates of
`H_E` … will contain a flux line", is arXiv:1503.02312v2, file `progrep.tex`, lines 1133–1135.

## Main definitions

* `LGT.Lattice.IsLeafless` — a link of the set that ends at a vertex is not the only one there.

## Main results

* `LGT.Lattice.IsLeafless.exists_isBridgeless_subset` — a nonempty leafless set contains a
  nonempty bridgeless set.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E)

/-- **A leafless set of links**: if exactly one end of a link of the set is the vertex `v`, then
another link of the set touches `v`. -/
def IsLeafless (c : E → Prop) : Prop :=
  ∀ (v : V) (e : E), c e → ¬ (Λ.src e = v ↔ Λ.dst e = v) →
    ∃ e', e' ≠ e ∧ c e' ∧ (Λ.src e' = v ∨ Λ.dst e' = v)

variable {Λ}

theorem IsBridgeless.isLeafless {c : E → Prop} (hc : Λ.IsBridgeless c) : Λ.IsLeafless c := by
  intro v e he hv
  obtain ⟨e', h1, h2, h3⟩ := hc (· = v) e he hv
  exact ⟨e', h1, h2, by tauto⟩

/-- A nonempty finite set of links that is leafless except at one vertex contains a nonempty
bridgeless set. If a cut is crossed by one link of the set only, the links on the side of the cut
away from the exceptional vertex form a smaller set, nonempty, that is leafless except at the end
of the crossing link. -/
theorem exists_isBridgeless_subset_of_forall_ne (X : Finset E) (r : V)
    (hne : X.Nonempty) (hX : ∀ v ≠ r, ∀ e ∈ X, ¬ (Λ.src e = v ↔ Λ.dst e = v) →
      ∃ e' ∈ X, e' ≠ e ∧ (Λ.src e' = v ∨ Λ.dst e' = v)) :
    ∃ Y ⊆ X, Y.Nonempty ∧ Λ.IsBridgeless (· ∈ Y) := by
  classical
  induction X using Finset.strongInduction generalizing r with
  | H X ih =>
  by_cases hb : Λ.IsBridgeless (· ∈ X)
  · exact ⟨X, subset_rfl, hne, hb⟩
  -- a cut crossed by one link only, with the exceptional vertex on the other side
  obtain ⟨A, e, he, hA, hr, hcut⟩ : ∃ (A : V → Prop) (e : E), e ∈ X ∧
      ¬ (A (Λ.src e) ↔ A (Λ.dst e)) ∧ ¬ A r ∧
      ∀ e' ∈ X, e' ≠ e → (A (Λ.src e') ↔ A (Λ.dst e')) := by
    rw [IsBridgeless] at hb
    push Not at hb
    obtain ⟨A, e, he, hA, h⟩ := hb
    have h' : ∀ e' ∈ X, e' ≠ e → (A (Λ.src e') ↔ A (Λ.dst e')) := fun e' h1 h2 ↦ by
      have := h e' h2 h1
      tauto
    by_cases hr : A r
    · refine ⟨fun v ↦ ¬ A v, e, he, by tauto, not_not.mpr hr, fun e' h1 h2 ↦ ?_⟩
      have := h' e' h1 h2
      tauto
    · exact ⟨A, e, he, by tauto, hr, h'⟩
  -- the end of the crossing link inside the cut
  obtain ⟨u, hu, hue, hun⟩ : ∃ u, A u ∧ ¬ (Λ.src e = u ↔ Λ.dst e = u) ∧
      ∀ v, A v → (Λ.src e = v ∨ Λ.dst e = v) → v = u := by
    by_cases hs : A (Λ.src e)
    · have hd : ¬ A (Λ.dst e) := by tauto
      refine ⟨Λ.src e, hs, fun h ↦ hd ((h.mp rfl).symm ▸ hs), ?_⟩
      rintro v hv (h | h)
      · exact h.symm
      · exact absurd (h.symm ▸ hv) hd
    · have hd : A (Λ.dst e) := by tauto
      refine ⟨Λ.dst e, hd, fun h ↦ hs ((h.mpr rfl).symm ▸ hd), ?_⟩
      rintro v hv (h | h)
      · exact absurd (h.symm ▸ hv) hs
      · exact h.symm
  have hside : ∀ e' ∈ X, e' ≠ e → ∀ v, A v → (Λ.src e' = v ∨ Λ.dst e' = v) →
      A (Λ.src e') ∧ A (Λ.dst e') := by
    rintro e' h1 h2 v hv (rfl | rfl)
    · exact ⟨hv, (hcut e' h1 h2).mp hv⟩
    · exact ⟨(hcut e' h1 h2).mpr hv, hv⟩
  set Y : Finset E := {e' ∈ X | A (Λ.src e') ∧ A (Λ.dst e')} with hY
  have heY : e ∉ Y := fun h ↦ hA (iff_of_true (Finset.mem_filter.mp h).2.1
    (Finset.mem_filter.mp h).2.2)
  obtain ⟨Z, hZY, hZ⟩ := ih Y ((Finset.filter_subset _ _).ssubset_of_mem_notMem he heY) u (by
      obtain ⟨e', h1, h2, h3⟩ := hX u (fun h ↦ hr (h ▸ hu)) e he hue
      exact ⟨e', Finset.mem_filter.mpr ⟨h1, hside e' h1 h2 u hu h3⟩⟩)
    (fun v hv f hf hfv ↦ by
      obtain ⟨hf1, hf2, hf3⟩ := Finset.mem_filter.mp hf
      have hAv : A v := by
        by_cases h : Λ.src f = v
        · exact h ▸ hf2
        · have h' : Λ.dst f = v := by tauto
          exact h' ▸ hf3
      obtain ⟨f', h1, h2, h3⟩ := hX v (fun h ↦ hr (h ▸ hAv)) f hf1 hfv
      have h4 : f' ≠ e := fun h ↦ hv (hun v hAv (h ▸ h3))
      exact ⟨f', Finset.mem_filter.mpr ⟨h1, hside f' h1 h4 v hAv h3⟩, h2, h3⟩)
  exact ⟨Z, hZY.trans (Finset.filter_subset _ _), hZ⟩

/-- **A nonempty finite leafless set of links contains a nonempty bridgeless set.** -/
theorem IsLeafless.exists_isBridgeless_subset {X : Finset E} (hX : Λ.IsLeafless (· ∈ X))
    (hne : X.Nonempty) : ∃ Y ⊆ X, Y.Nonempty ∧ Λ.IsBridgeless (· ∈ Y) := by
  classical
  obtain ⟨e, he⟩ := hne
  refine exists_isBridgeless_subset_of_forall_ne X (Λ.src e) ⟨e, he⟩ fun v _ e' he' hv ↦ ?_
  obtain ⟨f, h1, h2, h3⟩ := hX v e' he' hv
  exact ⟨f, h2, h1, h3⟩

end Lattice

end LGT
