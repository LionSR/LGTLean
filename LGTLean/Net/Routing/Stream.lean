/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Parallel
import LGTLean.Net.Routing.Near

/-!
# Simultaneous controlled updates along pairs of sites

Let `V` be a finite set of sites, each with the same finite set `G` of basis labels, and let `Γ`
be a circuit geometry in which every pair allowed by a relation `A` is a cell of cost at most one
(`HasBlocks Γ (Pair A)`). Let `T` be a finite set of operations. The operation `i` reads the
source `s i` and replaces the label at the target `t i` by `f i (x (s i)) (x (t i))`, where
`f i g` is injective for every `g`. Sources are pairwise distinct, targets are pairwise distinct,
and `A (t i) (s i)` holds.

A target of one operation may be the source of another, and then it must be read before it is
overwritten: each operation has a time `time i < d`, and `s i = t j` implies `time i < time j`.
Under these conditions the map `F` that performs all updates, each computed from the initial
labels,

    F x (t i) = f i (x (s i)) (x (t i)),   F x v = x v at all other sites,

is realized by a unitary circuit of depth at most `d` with at most `|T|` gates
(`Costed Γ d |T| F`).

## Main results

* `ManyBody.Reversible.stream`: the statement above.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible ManyBody.Routing
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

variable {V G I : Type} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype I] [DecidableEq I] {Γ : QuantumCircuit.Geometry V}
  {A : V → V → Prop} {d n k : ℕ}

local notation "𝕏" => (fun _ : V ↦ G)

variable {J : Type}

/-- Let the operations `i ∈ T` have pairwise distinct sources `s i`, pairwise distinct targets
`t i` with `A (t i) (s i)`, and times `time i < d` such that `s i = t j` implies
`time i < time j`. If every `f i g` is injective and every pair allowed by `A` is a cell of cost
at most one, then the map that replaces the label at each `t i` by `f i (x (s i)) (x (t i))`,
computed from the initial labels, and keeps all others, is realized in depth `d` with at most
`|T|` gates. -/
theorem stream (hΓ : HasBlocks Γ (Pair A)) (T : Finset J) (s t : J → V)
    (time : J → ℕ) (f : J → G → G → G) (hs : Set.InjOn s T) (ht : Set.InjOn t T)
    (ha : ∀ i ∈ T, A (t i) (s i)) (hd : ∀ i ∈ T, time i < d)
    (ho : ∀ i ∈ T, ∀ j ∈ T, s i = t j → time i < time j)
    (hf : ∀ i ∈ T, ∀ x, Function.Injective (f i x)) :
    ∃ F : Config 𝕏 → Config 𝕏, Costed Γ d T.card F ∧
      (∀ x i, i ∈ T → F x (t i) = f i (x (s i)) (x (t i))) ∧
      ∀ x v, (∀ i ∈ T, v ≠ t i) → F x v = x v := by
  classical
  let S := T.image t
  have h (v) (hv : v ∈ S) : ∃ i, i ∈ T ∧ t i = v := mem_image.1 hv
  let atSite (v) (hv : v ∈ S) := (h v hv).choose
  have hi (i) (hi : i ∈ T) (hv : t i ∈ S) : atSite (t i) hv = i :=
    ht (h _ hv).choose_spec.1 hi (h _ hv).choose_spec.2
  let read (v) := if hv : v ∈ S then s (atSite v hv) else v
  let tick (v) := if hv : v ∈ S then time (atSite v hv) else d
  let act (v) := if hv : v ∈ S then f (atSite v hv) else fun _ y ↦ y
  let F (x : Config 𝕏) (v : V) := act v (x (read v)) (x v)
  have hr (i) (hi' : i ∈ T) : read (t i) = s i := by
    rw [show read (t i) = _ from dite_eq_left (mem_image_of_mem t hi'),
      hi i hi' (mem_image_of_mem t hi')]
  have hb (i) (hi' : i ∈ T) : tick (t i) = time i := by
    rw [show tick (t i) = _ from dite_eq_left (mem_image_of_mem t hi'),
      hi i hi' (mem_image_of_mem t hi')]
  have he (i) (hi' : i ∈ T) : act (t i) = f i := by
    rw [show act (t i) = _ from dite_eq_left (mem_image_of_mem t hi'),
      hi i hi' (mem_image_of_mem t hi')]
  have hs' (i) (hi' : i ∈ T) : time i < tick (s i) := by
    by_cases hc : s i ∈ S
    · obtain ⟨j, hj, eq⟩ := mem_image.1 hc
      rw [← eq, hb j hj]
      exact ho i hi' j hj eq.symm
    · simpa only [tick, dite_eq_right hc] using hd i hi'
  have hD : Timed S (fun v ↦ {v, read v}) tick d (Pair A) := by
    constructor
    · rintro v hv
      obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
      rw [hr i hi']
      exact pair (ha i hi')
    · intro v hv
      obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
      rw [hb i hi']
      exact hd i hi'
    · intro v hv u _ hu
      obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
      simp only [mem_insert, mem_singleton, hr i hi'] at hu
      rcases hu with rfl | rfl
      · exact le_rfl
      rw [hb i hi']
      exact (hs' i hi').le
    intro v hv w hw eq u hu hu'
    obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hw
    rw [hb i hi', hb j hj] at eq
    simp only [mem_insert, mem_singleton, hr i hi', hr j hj] at hu hu'
    rcases hu with rfl | rfl <;> rcases hu' with heq | heq
    · exact heq
    · exact ((ho j hj i hi' heq.symm).ne eq.symm).elim
    · exact ((ho i hi' j hj heq).ne eq).elim
    · rw [hs hi' hj heq]
  have hF : Reads F (fun v ↦ {v, read v}) :=
    ⟨fun _ ↦ mem_insert_self .., fun v _ _ h ↦
      congrArg₂ (act v) (h _ (mem_insert_of_mem (mem_singleton_self _))) (h _ (mem_insert_self ..))⟩
  have ht' : Triangular F (fun v ↦ d - tick v) := by
    intro v x y eq h'
    by_cases hv : v ∈ S
    · obtain ⟨i, hi', rfl⟩ := mem_image.1 hv
      have hl : d - tick (s i) < d - tick (t i) := by
        rw [hb i hi']
        have := hs' i hi'
        have := hd i hi'
        omega
      unfold F at h'
      rw [hr i hi', he i hi', eq _ hl] at h'
      exact hf i hi' _ h'
    simpa only [F, act, dite_eq_right hv] using h'
  refine ⟨write F S, (hD.compile hF ht' hΓ).mono le_rfl card_image_le, ?_, ?_⟩
  · intro x i hi'
    unfold write F
    rw [ite_eq_left (mem_image_of_mem t hi'), hr i hi', he i hi']
  intro x v hv
  exact ite_eq_right fun h ↦ (mem_image.1 h).elim fun i hi ↦ hv i hi.1 hi.2.symm

end ManyBody.Reversible

end
