/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ShortestPath
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Minimum weight paths

For positive link costs, removing repeated links can only help.
We minimize over paths that traverse each link at most once.
The supports form a finite family even when distinct paths have
the same support.
-/

open Finset

namespace LGT.Lattice

variable {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {x y : V} {w : E → ℝ}

/-- A path using every link at most once with minimum total
weight among such paths. -/
def Path.IsMinWeight (p : Λ.Path x y) (w : E → ℝ) : Prop :=
  p.links.card = p.length ∧
    ∀ q : Λ.Path x y, q.links.card = q.length → ∑ e ∈ p.links, w e ≤ ∑ e ∈ q.links, w e

theorem Path.isMinWeight_one_of_shortest (p : Λ.Path x y)
    (hp : ∀ q : Λ.Path x y, p.length ≤ q.length) : p.IsMinWeight (fun _ ↦ 1) := by
  have he := p.card_links_eq_length_of_shortest hp
  refine ⟨he, fun q hq ↦ ?_⟩
  simpa only [sum_const, nsmul_eq_mul, mul_one, he, hq, Nat.cast_le] using hp q

theorem Path.IsMinWeight.weight_eq {p q : Λ.Path x y} (hp : p.IsMinWeight w)
    (hq : q.IsMinWeight w) : ∑ e ∈ p.links, w e = ∑ e ∈ q.links, w e :=
  le_antisymm (hp.2 q hq.1) (hq.2 p hp.1)

variable [Finite E]

theorem exists_minWeightPath (h : Nonempty (Λ.Path x y)) (w : E → ℝ) :
    ∃ p : Λ.Path x y, p.IsMinWeight w := by
  obtain ⟨p, hp⟩ := Path.exists_shortest h
  let _ := Fintype.ofFinite E
  let S := {s : Finset E | ∃ q : Λ.Path x y, q.links.card = q.length ∧ q.links = s}
  have hs : S.Nonempty := ⟨_, p, p.card_links_eq_length_of_shortest hp, rfl⟩
  obtain ⟨s, ⟨q, hq, rfl⟩, hmin⟩ := Set.exists_min_image S
    (fun s ↦ ∑ e ∈ s, w e) (Set.toFinite _) hs
  exact ⟨q, hq, fun r hr ↦ hmin _ ⟨r, hr, rfl⟩⟩

omit [Finite E] in
/-- At unit weights this criterion is precisely shortest length,
including in comparison to paths with repetitions. -/
theorem Path.isMinWeight_one_iff (p : Λ.Path x y) :
    p.IsMinWeight (fun _ ↦ 1) ↔ ∀ q : Λ.Path x y, p.length ≤ q.length := by
  refine ⟨fun hp ↦ ?_, p.isMinWeight_one_of_shortest⟩
  obtain ⟨q, hq⟩ := Path.exists_shortest ⟨p⟩
  have he := hp.weight_eq (q.isMinWeight_one_of_shortest hq)
  simp only [sum_const, nsmul_eq_mul, mul_one, hp.1, q.card_links_eq_length_of_shortest hq,
    Nat.cast_inj] at he
  rw [he]
  exact hq

end LGT.Lattice
