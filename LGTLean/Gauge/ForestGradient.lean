/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestWalk

/-!
# Gauge transformations between configurations on a forest

Let `S` be a forest of links of a lattice (`ForestOn`, `LGTLean/Gauge/ForestLeaf.lean`) and `G` any
group. For any two configurations `x, y : E → G` there is a function `k` on the vertices, equal to
`1` at a prescribed vertex, with

    k (src e) · x e · (k (dst e))⁻¹ = y e    for all e ∈ S.

One removes a leaf, solves the equations for the other links, and then chooses `k` at the vertex of
the leaf. Conversely, if for one nontrivial finite group every `y` has this form with `x = 1`, then
`S` is a forest.

## Main results

* `LGT.Lattice.ForestOn.transport_fixed`, `LGT.Lattice.forestOn_iff_gradient`.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E G : Type*} [DecidableEq E] [Finite V] [Group G]
  {Λ : Lattice V E} {S : Finset E}

/-- On a forest any configuration `x` can be transformed into any other `y` by a gauge
transformation `k` with `k o = 1` at a prescribed vertex `o`. -/
theorem ForestOn.transport_fixed (h : Λ.ForestOn S) (o : V) (x y : E → G) :
    ∃ k : V → G, k o = 1 ∧ ∀ e ∈ S, k (Λ.src e) * x e * (k (Λ.dst e))⁻¹ = y e := by
  classical
  obtain ⟨S, w, hw, ho⟩ := h.schedule o
  exact ⟨Λ.walk x y w, hw.walk_outside x y ho, hw.walk_solves x y⟩

/-- On a forest any configuration can be transformed into any other by a gauge transformation. -/
theorem ForestOn.transport (h : Λ.ForestOn S) (x y : E → G) :
    ∃ k : V → G, ∀ e ∈ S, k (Λ.src e) * x e * (k (Λ.dst e))⁻¹ = y e := by
  by_cases hn : S.Nonempty
  · obtain ⟨e, -⟩ := hn
    obtain ⟨k, -, hk⟩ := h.transport_fixed (Λ.src e) x y
    exact ⟨k, hk⟩
  exact ⟨1, fun a ha ↦ (hn ⟨a, ha⟩).elim⟩

/-- For a nontrivial finite group `G`, a set `S` of links is a forest if and only if every function
`y : E → G` has the form `y e = k (src e) (k (dst e))⁻¹` on `S`. -/
theorem forestOn_iff_gradient (G : Type*) [Group G] [Finite G] [Nontrivial G] :
    Λ.ForestOn S ↔
      ∀ y : E → G, ∃ k : V → G, ∀ e ∈ S, k (Λ.src e) * (k (Λ.dst e))⁻¹ = y e := by
  classical
  constructor
  · intro h y
    simpa using h.transport (1 : E → G) y
  intro h
  let := Fintype.ofFinite G
  rw [forestOn_iff_card]
  intro D hd hn
  let T := Λ.endpoints D
  obtain ⟨o, ho⟩ := endpoints_nonempty (Λ := Λ) hn
  let i := fun k : T.erase o → G ↦ fun v ↦ if hv : v ∈ T.erase o then k ⟨v, hv⟩ else 1
  let f := fun k : T.erase o → G ↦ fun e : D ↦ i k (Λ.src e) * (i k (Λ.dst e))⁻¹
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨k, hk⟩ := h (fun e ↦ if he : e ∈ D then y ⟨e, he⟩ else 1)
    let p := fun v : T.erase o ↦ k v * (k o)⁻¹
    have hp (v) (hv : v ∈ T) : i p v = k v * (k o)⁻¹ := by
      by_cases he : v = o
      · simp [he, i]
      simp [i, p, he, hv]
    refine ⟨p, funext fun e ↦ ?_⟩
    change i p (Λ.src e) * (i p (Λ.dst e))⁻¹ = _
    rw [hp _ (src_mem_endpoints e.property), hp _ (dst_mem_endpoints e.property)]
    simpa [e.property, mul_assoc] using hk e (hd e.property)
  have h' := Fintype.card_le_of_surjective f hf
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Nat.pow_le_pow_iff_right Fintype.one_lt_card, card_erase_of_mem ho] at h'
  have := card_pos.2 (show (Λ.endpoints D).Nonempty from ⟨o, ho⟩)
  omega

end LGT.Lattice

end
