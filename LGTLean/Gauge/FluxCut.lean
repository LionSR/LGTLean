/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Order.Lattice.Nat

/-!
# Sets of links meeting every cut between two vertices

A set `A` of vertices with `x ∈ A` and `y ∉ A` separates `x` from `y`; its boundary links are the
links with exactly one end in `A`. A set `T` of links that contains a boundary link of every such
`A` contains a path from `x` to `y`, so it has at least as many links as the distance from `x` to
`y`. This file proves the count in the form used for flux tubes in `LGTLean/Gauge/FluxTube.lean`:
for every potential `φ` of slope at most one, `φ(y) - φ(x) ≤ |T|`. The cuts used are the level
sets `{v | φ v < k}` for `φ(x) < k ≤ φ(y)`; their boundary links are disjoint, since a link of slope
at most one crosses the level `k` only when its ends take the values `k - 1` and `k`.

For the graph distance from `x` as potential the bound is `dist(x, y) ≤ |T|`; for charges on a
straight line of the square lattice the coordinate along the line is such a potential.

This is the combinatorial half of the minimality of the strong-coupling flux tube for a
non-abelian gauge group, arXiv:1503.02312v2, lines 1131–1137 ("The minimal energy is obtained
for the direct line"): the links carrying flux meet every cut separating the charges. The source
asserts the minimality; the argument by cuts is ours.

## Main results

* `LGT.Lattice.sub_le_card_of_forall_cut` — `φ(y) - φ(x) ≤ |T|` for a set of links meeting every
  cut separating `x` from `y`.
* `LGT.Lattice.le_card_of_forall_cut` — such a set has at least as many links as a shortest path
  from `x` to `y`.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E)

/-- A link of slope at most one that crosses the level `k` of a potential, with exactly one end
below `k`, has its larger end value equal to `k`. -/
theorem eq_max_of_crossing {φ : V → ℤ} {e : E} (hφ : |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) {k : ℤ}
    (hk : φ (Λ.src e) < k ↔ ¬φ (Λ.dst e) < k) : k = max (φ (Λ.src e)) (φ (Λ.dst e)) := by
  rw [abs_le] at hφ
  by_cases h : φ (Λ.src e) < k
  · have := hk.mp h
    rw [max_eq_right (by omega)]
    omega
  · have := not_not.mp (mt hk.mpr h)
    rw [max_eq_left (by omega)]
    omega

/-- **A set of links meeting every cut between `x` and `y` is at least as large as their
distance.** If every set of vertices containing `x` but not `y` has a boundary link in `T`, then
`φ(y) - φ(x) ≤ |T|` for every potential `φ` that changes by at most one along every link. -/
theorem sub_le_card_of_forall_cut (T : Finset E) {x y : V} (φ : V → ℤ)
    (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    (hT : ∀ A : Set V, x ∈ A → y ∉ A → ∃ e ∈ T, (Λ.src e ∈ A ↔ Λ.dst e ∉ A)) :
    φ y - φ x ≤ T.card := by
  rcases (Finset.Ioc (φ x) (φ y)).eq_empty_or_nonempty with h | ⟨k₀, hk₀⟩
  · rw [Finset.Ioc_eq_empty_iff, not_lt] at h
    have := T.card.cast_nonneg (α := ℤ)
    omega
  have hcut : ∀ k ∈ Finset.Ioc (φ x) (φ y),
      ∃ e ∈ T, (Λ.src e ∈ {v | φ v < k} ↔ Λ.dst e ∉ {v | φ v < k}) := fun k hk ↦ by
    rw [Finset.mem_Ioc] at hk
    exact hT {v | φ v < k} hk.1 (not_lt.mpr hk.2)
  obtain ⟨e₀, -⟩ := hcut k₀ hk₀
  have : Nonempty E := ⟨e₀⟩
  choose! f hfT hf using hcut
  have hinj : Set.InjOn f (Finset.Ioc (φ x) (φ y)) := fun k hk k' hk' hkk' ↦ by
    have h1 := Λ.eq_max_of_crossing (hφ (f k)) (hf k hk)
    have h2 := Λ.eq_max_of_crossing (hφ (f k')) (hf k' hk')
    rw [h1, h2, hkk']
  have hcard := Finset.card_le_card_of_injOn f (fun k hk ↦ hfT k hk) hinj
  rw [Int.card_Ioc] at hcard
  have := Int.self_le_toNat (φ y - φ x)
  omega

/-- **A set of links that meets every cut separating `x` from `y` has at least as many links as a
shortest path from `x` to `y`**: if every path from `x` to `y` has length at least `R`, the set has
at least `R` links. If no path joins `x` to `y` there is no such set. -/
theorem le_card_of_forall_cut (T : Finset E) {x y : V} {R : ℕ}
    (hR : ∀ p : Λ.Path x y, R ≤ p.length)
    (hT : ∀ A : Set V, x ∈ A → y ∉ A → ∃ e ∈ T, (Λ.src e ∈ A ↔ Λ.dst e ∉ A)) :
    R ≤ T.card := by
  -- the distance from `x`, cut off at `R`
  let s : V → Set ℕ := fun v ↦ {n | n = R ∨ ∃ p : Λ.Path x v, p.length = n}
  have hs : ∀ v, sInf (s v) ∈ s v := fun v ↦ Nat.sInf_mem ⟨R, Or.inl rfl⟩
  have step : ∀ {v w : V} (q : Λ.Path v w), q.length = 1 → sInf (s w) ≤ sInf (s v) + 1 := by
    intro v w q hq
    rcases hs v with h | ⟨p, hp⟩
    · rw [h]
      exact (Nat.sInf_le (Or.inl rfl)).trans (Nat.le_succ R)
    · exact Nat.sInf_le (Or.inr ⟨p.append q, by rw [Path.length_append, hp, hq]⟩)
  have hφ : ∀ e, |((sInf (s (Λ.src e)) : ℕ) : ℤ) - (sInf (s (Λ.dst e)) : ℕ)| ≤ 1 := fun e ↦ by
    have h1 := step (.forward e (.nil _)) rfl
    have h2 := step (.backward e (.nil _)) rfl
    rw [abs_le]
    omega
  have h := Λ.sub_le_card_of_forall_cut T (fun v ↦ ((sInf (s v) : ℕ) : ℤ)) hφ hT
  have hx : sInf (s x) = 0 := Nat.le_zero.mp (Nat.sInf_le (Or.inr ⟨.nil x, rfl⟩))
  have hy : R ≤ sInf (s y) := by
    rcases hs y with h | ⟨p, hp⟩
    · exact h.ge
    · exact hp ▸ hR p
  simp only [hx] at h
  omega

end Lattice

end LGT
