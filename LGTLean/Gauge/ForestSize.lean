/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Forest
import LGTLean.Gauge.Sublattice
import LGTLean.Gauge.PathVertices
import Mathlib.Data.ZMod.Basic

/-!
# Counting the vertices of every subforest

For finite multigraphs the closed-path definition of a forest is equivalent
to a strict incidence bound on every nonempty set of edges. No assumption
excluding loops or parallel edges is needed. We count independent fluxes
over a two-element group for the forward implication.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} {Λ : Lattice V E}

section Counting

variable {A : Type*} [CommGroup A] [Finite A] [Nontrivial A] [Fintype V]
  {D : Finset E} {T : Finset V}

/-- One coordinate can be recovered from all the others by neutrality. -/
@[to_additive
  /-- One coordinate can be recovered from all the others by charge conservation. -/]
theorem card_lt_of_prod_one (hT : T.Nonempty) {f : (D → A) → V → A}
    (hf : Function.Injective f) (hs : ∀ z v, v ∉ T → f z v = 1)
    (hn : ∀ z, ∏ v, f z v = 1) : D.card < T.card := by
  classical
  let := Fintype.ofFinite A
  obtain ⟨o, ho⟩ := hT
  let g := fun z : D → A ↦ fun v : T.erase o ↦ f z v
  have hg : Function.Injective g := by
    intro a b h
    have he (v) (hv : v ≠ o) : f a v = f b v := by
      by_cases h' : v ∈ T
      · exact congrFun h ⟨v, mem_erase.2 ⟨hv, h'⟩⟩
      rw [hs a v h', hs b v h']
    apply hf
    funext v
    by_cases hv : v = o
    · subst v
      have hp := prod_congr (s₁ := univ.erase o) rfl fun i hi ↦ he i (ne_of_mem_erase hi)
      have h1 := (hn a).trans (hn b).symm
      rw [← mul_prod_erase _ _ (mem_univ o), ← mul_prod_erase _ (f b) (mem_univ o),
        hp] at h1
      exact mul_right_cancel h1
    exact he v hv
  have h := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe,
    Nat.pow_le_pow_iff_right Fintype.one_lt_card, card_erase_of_mem ho] at h
  have := card_pos.2 (show T.Nonempty from ⟨o, ho⟩)
  omega

end Counting

variable [DecidableEq V]

theorem src_mem_endpoints {D : Finset E} {e : E} (h : e ∈ D) :
    Λ.src e ∈ Λ.endpoints D := mem_union_left _ (mem_image_of_mem _ h)

theorem dst_mem_endpoints {D : Finset E} {e : E} (h : e ∈ D) :
    Λ.dst e ∈ Λ.endpoints D := mem_union_right _ (mem_image_of_mem _ h)

theorem endpoints_nonempty {D : Finset E} (h : D.Nonempty) : (Λ.endpoints D).Nonempty := by
  obtain ⟨e, he⟩ := h
  exact ⟨Λ.src e, src_mem_endpoints he⟩

variable [Finite V]

/-- Injectivity for just one nontrivial finite coefficient group suffices. -/
theorem card_lt_of_divergence_injective [Fintype E] {A : Type*}
    [AddCommGroup A] [Finite A] [Nontrivial A]
    (h : Function.Injective (Λ.divergence (X := A))) {D : Finset E} (hD : D.Nonempty) :
    D.card < (Λ.endpoints D).card := by
  classical
  let := Fintype.ofFinite V
  let i := fun f : D → A ↦ fun e ↦ if he : e ∈ D then f ⟨e, he⟩ else 0
  have hi : Function.Injective i := by
    intro a b he
    funext e
    simpa [i, e.property] using congrFun he e.val
  refine card_lt_of_sum_zero (endpoints_nonempty hD) (h.comp hi) ?_
    (fun f ↦ sum_divergence (i f))
  intro f v hv
  rw [Function.comp_apply, divergence, ← sum_sub_distrib]
  refine sum_eq_zero fun e _ ↦ ?_
  by_cases he : e ∈ D
  · rw [ite_eq_right (show Λ.src e ≠ v from fun h ↦ hv (h ▸ src_mem_endpoints he)),
      ite_eq_right (show Λ.dst e ≠ v from fun h ↦ hv (h ▸ dst_mem_endpoints he)), sub_self]
  simp [i, he]

theorem IsForest.card_lt [Finite E] [DecidableEq E] (h : Λ.IsForest) {D : Finset E}
    (hD : D.Nonempty) :
    D.card < (Λ.endpoints D).card := by
  let := Fintype.ofFinite E
  exact card_lt_of_divergence_injective (A := ZMod 2) h.divergence_injective hD

variable [DecidableEq E]

omit [Finite V] in
private theorem path_endpoints {x y : V} (p : Λ.Path x y) {e : E} (h : e ∈ p.links) :
    Λ.src e ∈ p.vertices ∧ Λ.dst e ∈ p.vertices := by
  induction p with
  | nil => simp [Path.links] at h
  | forward f p ih =>
    rw [Path.links, mem_insert] at h
    rw [Path.vertices]
    rcases h with rfl | h
    · exact ⟨mem_insert_self .., mem_insert_of_mem p.fst_mem_vertices⟩
    exact ⟨mem_insert_of_mem (ih h).1, mem_insert_of_mem (ih h).2⟩
  | backward f p ih =>
    rw [Path.links, mem_insert] at h
    rw [Path.vertices]
    rcases h with rfl | h
    · exact ⟨mem_insert_of_mem p.fst_mem_vertices, mem_insert_self ..⟩
    exact ⟨mem_insert_of_mem (ih h).1, mem_insert_of_mem (ih h).2⟩

omit [Finite V] in
theorem isForest_of_card_lt (h : ∀ D : Finset E, D.Nonempty → D.card < (Λ.endpoints D).card) :
    Λ.IsForest := by
  intro x p hp
  by_contra hn
  have hsub : Λ.endpoints p.links ⊆ p.vertices := by
    intro v hv
    rcases mem_union.1 hv with hv | hv <;> obtain ⟨e, he, rfl⟩ := mem_image.1 hv
    · exact (path_endpoints p he).1
    exact (path_endpoints p he).2
  have he := h p.links (card_pos.1 (by omega))
  exact he.not_ge ((card_le_card hsub).trans ((p.card_vertices_loop_le hn).trans_eq hp.symm))

end LGT.Lattice

end
