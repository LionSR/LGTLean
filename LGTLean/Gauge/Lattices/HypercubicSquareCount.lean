/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicTorusBridgeless

/-!
# The numbers of plaquettes of the hypercubic torus

* `LGT.two_mul_card_plane` — there are `d (d - 1) / 2` planes.
* `LGT.card_filter_mem_links_hypercubicSquares` — **every link of `(ℤ/L)^d`, `L ≥ 2`, is in exactly
  `2 (d - 1)` plaquettes**, every square being counted once.
* `LGT.holonomy_hypercubicSquares_unique` — each of the four links of a plaquette determines its
  holonomy: at most one value of the link makes it trivial.
-/

open Finset

namespace LGT

variable {L d : ℕ}

theorem two_mul_card_plane : 2 * Fintype.card (Plane d) = d * (d - 1) := by
  have h1 : Fintype.card (Plane d) = #(univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2) :=
    Fintype.card_subtype _
  have h2 : #(univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1) =
      #(univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2) :=
    card_nbij' Prod.swap Prod.swap (fun p hp ↦ by simpa using hp) (fun p hp ↦ by simpa using hp)
      (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  have h3 : #(univ.filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2) = d * d - d := by
    rw [← card_ne_directions, Fintype.card_subtype]
  have h4 : (univ.filter fun p : Fin d × Fin d ↦ p.1 ≠ p.2) =
      (univ.filter fun p ↦ p.1 < p.2) ∪ univ.filter fun p ↦ p.2 < p.1 := by
    rw [← filter_or]
    exact filter_congr fun p _ ↦ lt_or_lt_iff_ne.symm
  rw [h4, card_union_of_disjoint (disjoint_filter.2 fun p _ h ↦ h.asymm), h2, ← h1] at h3
  rw [Nat.mul_sub, mul_one]
  omega

/-- **Every link lies in exactly `2 (d - 1)` plaquettes**, every square being counted once. -/
theorem card_filter_mem_links_hypercubicSquares [NeZero L] [Fact (1 < L)]
    (e : (Fin d → ZMod L) × Fin d) :
    #{p | e ∈ (hypercubicSquares L d p).2.links} = 2 * (d - 1) := by
  -- the sum over the links is that of four links for every plaquette
  have h1 : ∑ e : (Fin d → ZMod L) × Fin d, #{p | e ∈ (hypercubicSquares L d p).2.links} =
      ∑ _e : (Fin d → ZMod L) × Fin d, 2 * (d - 1) := by
    simp only [card_filter]
    rw [sum_comm]
    have h2 : ∀ p, ∑ e : (Fin d → ZMod L) × Fin d,
        (if e ∈ (hypercubicSquares L d p).2.links then 1 else 0) = 4 := fun p ↦ by
      rw [← card_filter, filter_mem_eq_inter, univ_inter, card_links_hypercubicSquares]
    rw [sum_congr rfl fun p _ ↦ h2 p, sum_const, sum_const, card_univ, card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    have h3 := two_mul_card_plane (d := d)
    calc _ = Fintype.card (Fin d → ZMod L) * (2 * (2 * Fintype.card (Plane d))) := by ring
      _ = _ := by rw [h3]; ring
  exact (sum_eq_sum_iff_of_le fun e _ ↦ card_filter_mem_links_hypercubicSquares_le e).1 h1 e
    (mem_univ e)

/-- **Each link of a plaquette determines the holonomy.** -/
theorem holonomy_hypercubicSquares_unique [Fact (1 < L)] {G : Type*} [Group G]
    (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) {e : (Fin d → ZMod L) × Fin d}
    (he : e ∈ (hypercubicSquares L d p).2.links) (g : (Fin d → ZMod L) × Fin d → G) {h h' : G}
    (h1 : (hypercubicSquares L d p).2.holonomy (Function.update g e h) = 1)
    (h2 : (hypercubicSquares L d p).2.holonomy (Function.update g e h') = 1) : h = h' := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩ := p
  have hne : μ ≠ ν := (show μ < ν from hμν).ne
  have hs := single_one_ne_zero (L := L) (d := d)
  have h3 := h1.trans h2.symm
  change (hypercubicPlaquette x μ ν).holonomy _ = (hypercubicPlaquette x μ ν).holonomy _ at h3
  change e ∈ (hypercubicPlaquette x μ ν).links at he
  rw [holonomy_hypercubicPlaquette, holonomy_hypercubicPlaquette] at h3
  simp only [links_hypercubicPlaquette, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl <;>
    simpa [Function.update_apply, Prod.ext_iff, hne, hne.symm, hs] using h3

end LGT
