/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ForestWalk

/-!
# Solving nonabelian gauge constraints on forests

On a forest one can transform any link values into any others, even
for an infinite group. For every nontrivial finite group it is enough
to check that the orbit of the identity fills the selected coordinates.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E G : Type*} [DecidableEq E] [Finite V] [Group G]
  {Λ : Lattice V E} {S : Finset E}

/-- Adjust the gauge at a leaf after solving the smaller problem. -/
theorem ForestOn.transport_fixed (h : Λ.ForestOn S) (o : V) (x y : E → G) :
    ∃ k : V → G, k o = 1 ∧ ∀ e ∈ S, k (Λ.src e) * x e * (k (Λ.dst e))⁻¹ = y e := by
  classical
  obtain ⟨S, w, hw, ho⟩ := h.schedule o
  exact ⟨Λ.walk x y w, hw.walk_outside x y ho, hw.walk_solves x y⟩

theorem ForestOn.transport (h : Λ.ForestOn S) (x y : E → G) :
    ∃ k : V → G, ∀ e ∈ S, k (Λ.src e) * x e * (k (Λ.dst e))⁻¹ = y e := by
  by_cases hn : S.Nonempty
  · obtain ⟨e, -⟩ := hn
    obtain ⟨k, -, hk⟩ := h.transport_fixed (Λ.src e) x y
    exact ⟨k, hk⟩
  exact ⟨1, fun a ha ↦ (hn ⟨a, ha⟩).elim⟩

/-- Trivial holonomy on a subgraph puts no constraint on its individual
edge labels precisely when it is a forest. -/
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
