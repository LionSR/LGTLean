/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Costed

/-!
# Sparse parallel reversible writes

Merge same-time writes into one gate per occupied slot. The order for
invertibility may differ from the schedule. An empty block costs nothing,
including when a boundary interrupts a chain.

This belongs with the unitary circuit model and supported gates in QICLean.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open ManyBody.SpectralFlow.Regional

noncomputable section

namespace ManyBody.Reversible

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] {Γ : QuantumCircuit.Geometry V}
  {F H : Config X → Config X} {R S T : Finset V} {D : V → Finset V}
  [∀ v, Nonempty (X v)] {P : Finset V → Prop} {rank time : V → ℕ} {d n k m : ℕ}

variable {I : Type} [DecidableEq I] {slot : V → I}

/-- Each slot is used at a single time. Updates in different slots of
the same layer have disjoint dependencies. -/
structure Batched (S : Finset V) (D : V → Finset V) (time : V → ℕ) (d : ℕ)
    (slot : V → I) (P : Finset V → Prop) : Prop where
  allowed : ∀ T ⊆ S, ∀ i ∈ T, (∀ v ∈ T, slot v = slot i) → P (T.biUnion D)
  bound : ∀ v ∈ S, time v < d
  order : ∀ v ∈ S, ∀ u ∈ S, u ∈ D v → time v ≤ time u
  sync : ∀ v ∈ S, ∀ u ∈ S, slot v = slot u → time v = time u
  merge : ∀ v ∈ S, ∀ w ∈ S, time v = time w → ∀ u ∈ D v, u ∈ D w → slot v = slot w

private theorem Batched.parallel (h : Batched S D time d slot P) (hF : Reads F D)
    (ht : Triangular F rank) (hΓ : HasBlocks Γ P)
    (hs : T ⊆ S) (hl : ∀ v ∈ T, time v = k) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn (T.biUnion D) ∧ c.depth ≤ 1 ∧
      c.gateCount ≤ (T.image slot).card ∧ Implements c.op (write F T) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · refine ⟨UnitaryCircuit.id Γ X, isIn_id _, by simp, by simp, ?_⟩
      rw [op_id, show write F ∅ = id from funext fun x ↦ funext fun v ↦ by simp [write]]
      exact implements_one
    let A := T.filter fun u ↦ slot u ≠ slot i
    let B := T.filter fun u ↦ slot u = slot i
    have ha : A ⊂ T := ssubset_iff_of_subset (filter_subset ..) |>.2
      ⟨i, hi, fun e ↦ (mem_filter.1 e).2 rfl⟩
    have hb : i ∈ B := mem_filter.2 ⟨hi, rfl⟩
    have he : T = B ∪ A := by
      ext u
      simp only [A, B, mem_union, mem_filter]
      tauto
    have hd : Disjoint (B.biUnion D) (A.biUnion D) := by
      refine disjoint_left.2 fun z hz hz' ↦ ?_
      obtain ⟨u, hu, hzu⟩ := mem_biUnion.1 hz
      obtain ⟨v, hv, hzv⟩ := mem_biUnion.1 hz'
      obtain ⟨hu, heq⟩ := mem_filter.1 hu
      obtain ⟨hv, hne⟩ := mem_filter.1 hv
      exact hne ((h.merge v (hs hv) u (hs hu) ((hl v hv).trans (hl u hu).symm)
        z hzv hzu).trans heq)
    have hdep (u) (hu : u ∈ B) : Disjoint (D u) A :=
      disjoint_left.2 fun v hv hv' ↦ disjoint_left.1 hd
        (mem_biUnion.2 ⟨u, hu, hv⟩) (mem_biUnion.2 ⟨v, hv', hF.self v⟩)
    obtain ⟨a, ha', da, ga, ea⟩ := ih A ha (ha.1.trans hs) fun v hv ↦ hl v (ha.1 hv)
    obtain ⟨b, hb', db, gb, eb⟩ :=
      hF.gate ht hΓ (h.allowed B ((filter_subset ..).trans hs) i hb fun _ hu ↦ (mem_filter.1 hu).2)
    have hg : (A.image slot).card < (T.image slot).card := by
      apply card_lt_card
      refine (ssubset_iff_of_subset (image_mono slot ha.1)).2 ⟨_, mem_image_of_mem slot hi, ?_⟩
      exact fun hm ↦ (mem_image.1 hm).elim fun _ hp ↦ (mem_filter.1 hp.1).2 hp.2
    refine ⟨b.par a hb' ha' hd, ?_, (depth_par_le hd hb' ha').trans (max_le db da), ?_, ?_⟩
    · rw [he, union_biUnion]
      exact isIn_par hd hb' ha'
    · rw [gateCount_par hd hb' ha' hΓ.nonempty, add_comm]
      exact (Nat.add_le_add ga gb).trans hg
    rw [op_par hd hb' ha' hΓ.nonempty, he, union_comm, hF.write_union hdep]
    exact eb.mul ea

private theorem Batched.first (h : Batched S D time d slot P) (hF : Reads F D)
    (ht : Triangular F rank) (hΓ : HasBlocks Γ P) (k : ℕ) :
    let A := S.filter fun v ↦ time v < k
    Costed Γ k (A.image slot).card (write F A) := by
  dsimp only
  induction k with
  | zero =>
    rw [show (S.filter fun v ↦ time v < 0) = ∅ by simp, image_empty, card_empty,
      show write F ∅ = id from funext fun x ↦ funext fun v ↦ by simp [write]]
    exact Costed.id
  | succ k ih =>
    let A := S.filter fun v ↦ time v < k
    let B := S.filter fun v ↦ time v = k
    have he : (S.filter fun v ↦ time v < k + 1) = A ∪ B := by
      ext v
      simp only [A, B, mem_filter, mem_union]
      grind
    have hd : Disjoint (A.image slot) (B.image slot) := by
      refine disjoint_left.2 fun z ha hb ↦ ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.1 ha
      obtain ⟨v, hv, hvu⟩ := mem_image.1 hb
      have ht := h.sync v (mem_filter.1 hv).1 u (mem_filter.1 hu).1 hvu
      exact (mem_filter.1 hu).2.ne (ht.symm.trans (mem_filter.1 hv).2)
    have hl (v) (hv : v ∈ B) : Disjoint (D v) A := by
      obtain ⟨hv, hv'⟩ := mem_filter.1 hv
      refine disjoint_left.2 fun u hu hu' ↦ ?_
      obtain ⟨hu', hk⟩ := mem_filter.1 hu'
      exact hk.not_ge (hv' ▸ h.order v hv u hu' hu)
    obtain ⟨c, _, hc⟩ := h.parallel hF ht hΓ (T := B) (k := k) (filter_subset ..)
      fun _ hv ↦ (mem_filter.1 hv).2
    rw [he, image_union, card_union_of_disjoint hd, hF.write_union hl]
    exact ih.then_do ⟨c, hc⟩

/-- One gate per occupied slot in the whole computation. -/
theorem Batched.compile (h : Batched S D time d slot P) (hF : Reads F D)
    (ht : Triangular F rank) (hΓ : HasBlocks Γ P) :
    Costed Γ d (S.image slot).card (write F S) := by
  have hh := h.first hF ht hΓ d
  simpa only [filter_true_of_mem h.bound] using hh

/-- The clock assigns a time only to the targets in `S`. -/
structure Timed (S : Finset V) (D : V → Finset V) (time : V → ℕ) (d : ℕ)
    (P : Finset V → Prop) : Prop where
  allowed : ∀ v ∈ S, P (D v)
  bound : ∀ v ∈ S, time v < d
  order : ∀ v ∈ S, ∀ u ∈ S, u ∈ D v → time v ≤ time u
  separate : ∀ v ∈ S, ∀ w ∈ S, time v = time w → ∀ u ∈ D v, u ∈ D w → v = w

/-- One gate per active site, on the same implementation as the depth bound. -/
theorem Timed.compile (h : Timed S D time d P) (hF : Reads F D)
    (ht : Triangular F rank) (hΓ : HasBlocks Γ P) :
    Costed Γ d S.card (write F S) := by
  have hb : Batched S D time d id P := by
    refine ⟨?_, h.bound, h.order, fun _ _ _ _ he ↦ congrArg time he, h.separate⟩
    intro T hT i hi he
    have : T = {i} := Subset.antisymm (fun v hv ↦ mem_singleton.2 (he v hv))
      (singleton_subset_iff.2 hi)
    rw [this, singleton_biUnion]
    exact h.allowed i (hT hi)
  simpa only [image_id] using hb.compile hF ht hΓ

end ManyBody.Reversible

end
