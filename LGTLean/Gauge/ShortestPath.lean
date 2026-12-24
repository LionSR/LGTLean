/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube

/-!
# Shortest paths, and the energy of the flux tube along a path

A shortest path between two vertices of a lattice follows no link twice. For such a path of `n`
links the flux `a` sent along it is `±a` on `n` links and zero elsewhere, so an even electric
energy `h` with `h 0 = 0` gives it the energy `n h(a)`. For `h` the square of an integer this is
`LGT.Lattice.Path.sum_flow_sq_eq_length`.

## Main results

* `LGT.Lattice.Path.card_links_eq_length_of_shortest` — a shortest path follows no link twice.
* `LGT.Lattice.Path.exists_shortest` — vertices joined by a path are joined by a shortest one.
* `LGT.Lattice.Path.sum_flow_smul_eq_length_mul` — the energy of the flux tube along a path.
-/

namespace LGT

namespace Lattice

namespace Path

variable {V E : Type*} {Λ : Lattice V E}

/-- Two vertices joined by a path are joined by a shortest one. -/
theorem exists_shortest {x y : V} (h : Nonempty (Λ.Path x y)) :
    ∃ p : Λ.Path x y, ∀ r : Λ.Path x y, p.length ≤ r.length := by
  obtain ⟨p, -, hp⟩ := WellFounded.has_min (measure (length : Λ.Path x y → ℕ)).wf Set.univ
    ⟨h.some, Set.mem_univ _⟩
  exact ⟨p, fun r ↦ not_lt.mp (hp r (Set.mem_univ r))⟩

variable [DecidableEq E]

/-- Both ends of a link of a path are joined to the end of the path by paths that are no longer. -/
theorem exists_length_le_of_mem_links {e : E} : ∀ {x y : V} (p : Λ.Path x y),
    e ∈ p.links → (∃ r : Λ.Path (Λ.src e) y, r.length ≤ p.length) ∧
      ∃ r : Λ.Path (Λ.dst e) y, r.length ≤ p.length
  | _, _, .nil _, h => by simp [links] at h
  | _, _, .forward e' p, h => by
    by_cases he : e = e'
    · subst he
      exact ⟨⟨.forward e p, le_rfl⟩, ⟨p, Nat.le_succ _⟩⟩
    · obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := exists_length_le_of_mem_links p
        ((Finset.mem_insert.mp h).resolve_left he)
      exact ⟨⟨r, hr.trans (Nat.le_succ _)⟩, ⟨r', hr'.trans (Nat.le_succ _)⟩⟩
  | _, _, .backward e' p, h => by
    by_cases he : e = e'
    · subst he
      exact ⟨⟨p, Nat.le_succ _⟩, ⟨.backward e p, le_rfl⟩⟩
    · obtain ⟨⟨r, hr⟩, ⟨r', hr'⟩⟩ := exists_length_le_of_mem_links p
        ((Finset.mem_insert.mp h).resolve_left he)
      exact ⟨⟨r, hr.trans (Nat.le_succ _)⟩, ⟨r', hr'.trans (Nat.le_succ _)⟩⟩

/-- **A shortest path follows no link twice.** -/
theorem card_links_eq_length_of_shortest : ∀ {x y : V} (p : Λ.Path x y),
    (∀ r : Λ.Path x y, p.length ≤ r.length) → p.links.card = p.length
  | _, _, .nil _, _ => by simp [links, length]
  | _, _, .forward e p, h => by
    have he : e ∉ p.links := fun he ↦ by
      obtain ⟨⟨r, hr⟩, -⟩ := exists_length_le_of_mem_links p he
      have := h r
      simp only [length] at this
      omega
    rw [links, Finset.card_insert_of_notMem he, length, card_links_eq_length_of_shortest p
      fun r ↦ by simpa [length] using h (.forward e r)]
  | _, _, .backward e p, h => by
    have he : e ∉ p.links := fun he ↦ by
      obtain ⟨-, ⟨r, hr⟩⟩ := exists_length_le_of_mem_links p he
      have := h r
      simp only [length] at this
      omega
    rw [links, Finset.card_insert_of_notMem he, length, card_links_eq_length_of_shortest p
      fun r ↦ by simpa [length] using h (.backward e r)]

/-- **The energy of a flux tube**: along a path that follows no link twice, the flux `a` has the
energy `length · h(a)`, for an even function `h` with `h 0 = 0`. -/
theorem sum_flow_smul_eq_length_mul [Fintype E] {F R : Type*} [AddCommGroup F]
    [CommRing R] {h : F → R}
    (h0 : h 0 = 0) (hneg : ∀ a, h (-a) = h a) (a : F) : ∀ {x y : V} (p : Λ.Path x y),
    p.links.card = p.length → ∑ e, h (p.flow e • a) = p.length * h a
  | _, _, .nil _, _ => by simp [flow, length, h0]
  | _, _, .forward e p, hp => by
    obtain ⟨he, hp'⟩ := notMem_links_of_card p e hp
    have hz := flow_eq_zero_of_notMem_links p he
    have h1 : ∀ e', h ((forward e p).flow e' • a) =
        (if e' = e then h a else 0) + h (p.flow e' • a) := fun e' ↦ by
      by_cases hee : e' = e
      · subst hee
        simp [flow, hz, h0]
      · simp [flow, hee]
    simp only [h1, Finset.sum_add_distrib, sum_flow_smul_eq_length_mul h0 hneg a p hp', length]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    ring
  | _, _, .backward e p, hp => by
    obtain ⟨he, hp'⟩ := notMem_links_of_card p e hp
    have hz := flow_eq_zero_of_notMem_links p he
    have h1 : ∀ e', h ((backward e p).flow e' • a) =
        (if e' = e then h a else 0) + h (p.flow e' • a) := fun e' ↦ by
      by_cases hee : e' = e
      · subst hee
        simp [flow, hz, h0, hneg]
      · simp [flow, hee]
    simp only [h1, Finset.sum_add_distrib, sum_flow_smul_eq_length_mul h0 hneg a p hp', length]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    push_cast
    ring

end Path

end Lattice

end LGT
