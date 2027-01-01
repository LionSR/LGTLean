/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockCircuit

/-!
# Turning a coloured cover into a circuit schedule

A ball of radius three times the test radius must be covered by a single colour.
Overlaps of multiple colours need no special treatment. Remove from the old region
every test ball that still needs the last colour. A test seeing any removed point is
within two radii of such a ball's centre and so is covered by the last colour.
All pieces can only shrink, with no change in layer count or gate diameter.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V ι κ : Type} [Fintype V] [DecidableEq V]
  {D : ℝ} {m r t : ℕ} {g : Geometry V D m}
  {I : Finset κ} {J : κ → Finset ι} {T : κ → ι → Finset V} {K : Finset V}

omit [DecidableEq V] in
theorem Small.mono {S R : Finset V} (h : Small g t S) (hs : R ⊆ S) : Small g t R :=
  fun x hx y hy ↦ h x (hs hx) y (hs hy)

private theorem restrict_blocks {J : Finset ι} {U : ι → Finset V}
    (hsep : Separated (fun x ↦ g.ball x r) J U)
    (hsmall : ∀ i ∈ J, Small g t (U i)) (K : Finset V) :
    let W := fun i ↦ U i ∩ K
    J.biUnion W ⊆ K ∧ Separated (fun x ↦ g.ball x r) J W ∧
      (∀ i ∈ J, Small g t (W i)) ∧ ∀ y ∈ K, y ∈ J.biUnion U → y ∈ J.biUnion W := by
  refine ⟨?_, ?_, fun i hi ↦ (hsmall i hi).mono inter_subset_left, ?_⟩
  · intro y hy
    obtain ⟨i, _, hi⟩ := mem_biUnion.1 hy
    exact (mem_inter.1 hi).2
  · intro i hi j hj hij x
    exact (hsep i hi j hj hij x).imp
      (fun h ↦ h.mono_left inter_subset_left) (fun h ↦ h.mono_left inter_subset_left)
  · intro y hy hy'
    obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 hy'
    exact mem_biUnion.2 ⟨i, hi, mem_inter.2 ⟨hyi, hy⟩⟩

/-- For the first two colours, a comparison ball itself suffices. Later colours
can use the more general extension step below. -/
theorem BlockCover.two {J : Finset ι} {U W : ι → Finset V}
    (hU : Separated (fun x ↦ g.ball x r) J U) (hu : ∀ i ∈ J, Small g t (U i))
    (hW : Separated (fun x ↦ g.ball x r) J W) (hw : ∀ i ∈ J, Small g t (W i))
    (hc : ∀ x, (K ∩ g.ball x r).Nonempty →
      g.ball x r ⊆ J.biUnion U ∨ g.ball x r ⊆ J.biUnion W) :
    BlockCover (fun x ↦ g.ball x r) (Small g t) K 2 (J.card + J.card) := by
  obtain ⟨hS, hs, hs', h1⟩ := restrict_blocks hU hu K
  obtain ⟨hT, ht, ht', h2⟩ := restrict_blocks hW hw K
  let S := J.biUnion fun i ↦ U i ∩ K
  have hprev : BlockCover (fun x ↦ g.ball x r) (Small g t) S 1 J.card := by
    simpa using (BlockCover.extend (empty_subset S) (Subset.rfl (s := S))
      (fun _ ↦ Or.inr inter_subset_left) .empty hs hs')
  refine .extend hS hT (fun x ↦ ?_) hprev ht ht'
  rcases (K ∩ g.ball x r).eq_empty_or_nonempty with h | h
  · exact Or.inl (h ▸ empty_subset _)
  exact (hc x h).imp
    (fun h y hy ↦ h1 y (mem_inter.1 hy).1 (h (mem_inter.1 hy).2))
    (fun h y hy ↦ h2 y (mem_inter.1 hy).1 (h (mem_inter.1 hy).2))

/-- Add a colour without assuming any alignment between the intersecting pieces.
The preceding schedule is needed only on regions where `good` holds. -/
theorem BlockCover.add_colour {J : Finset ι} {U : ι → Finset V} {d n : ℕ} {good : V → Prop}
    (hsep : Separated (fun x ↦ g.ball x r) J U)
    (hsmall : ∀ i ∈ J, Small g t (U i))
    (hprev : ∀ S : Finset V, (∀ x, (S ∩ g.ball x r).Nonempty → good x) →
      BlockCover (fun x ↦ g.ball x r) (Small g t) S d n)
    (hc : ∀ x, (K ∩ g.ball x r).Nonempty →
      good x ∨ g.ball x (3 * r) ⊆ J.biUnion U) :
    BlockCover (fun x ↦ g.ball x r) (Small g t) K (d + 1) (n + J.card) := by
  classical
  let S := K.filter fun y ↦ ∀ x, y ∈ g.ball x r → good x
  obtain ⟨hT, ht, ht', hmem⟩ := restrict_blocks hsep hsmall K
  refine .extend (filter_subset _ K) hT ?_ (hprev S ?_) ht ht'
  · intro x
    by_cases hs : K ∩ g.ball x r ⊆ S
    · exact Or.inl hs
    obtain ⟨y, hy, hy'⟩ := not_subset.1 hs
    obtain ⟨hyk, hyx⟩ := mem_inter.1 hy
    have hbad : ¬∀ z, y ∈ g.ball z r → good z :=
      fun hg ↦ hy' (mem_filter.2 ⟨hyk, hg⟩)
    push Not at hbad
    obtain ⟨z, hyz, hn⟩ := hbad
    have h3 := (hc z ⟨y, mem_inter.2 ⟨hyk, hyz⟩⟩).resolve_left hn
    right
    intro u hu
    obtain ⟨huk, hux⟩ := mem_inter.1 hu
    refine hmem u huk (h3 ?_)
    rw [g.mem_ball] at hyx hyz hux ⊢
    have := g.triangle z y x
    have := g.triangle z x u
    have := g.symm y x
    omega
  · rintro x ⟨y, hy⟩
    obtain ⟨hy', hy''⟩ := mem_inter.1 hy
    exact (mem_filter.1 hy').2 x hy''

/-- **One layer per colour.** It is enough for each comparison ball to be covered
with a buffer by a single colour, which may depend on the centre. The error
analysis needs no sum over block boundaries. -/
theorem BlockCover.of_colours
    (hsep : ∀ i ∈ I, Separated (fun x ↦ g.ball x r) (J i) (T i))
    (hsmall : ∀ i ∈ I, ∀ j ∈ J i, Small g t (T i j))
    (hc : ∀ x, (K ∩ g.ball x r).Nonempty →
      ∃ i ∈ I, g.ball x (3 * r) ⊆ (J i).biUnion (T i)) :
    BlockCover (fun x ↦ g.ball x r) (Small g t) K I.card (∑ i ∈ I, (J i).card) := by
  classical
  induction I using Finset.induction_on generalizing K with
  | empty =>
    have he : K = ∅ := by
      by_contra hn
      obtain ⟨x, hx⟩ := ne_empty_iff_nonempty.1 hn
      obtain ⟨i, hi, -⟩ := hc x ⟨x, mem_inter.2 ⟨hx, by simp [g.refl]⟩⟩
      exact notMem_empty i hi
    rw [he, card_empty, sum_empty]
    exact .empty
  | @insert i I hi ih =>
    let good := fun x ↦ ∃ k ∈ I, g.ball x (3 * r) ⊆ (J k).biUnion (T k)
    rw [card_insert_of_notMem hi, sum_insert hi, add_comm (J i).card]
    refine BlockCover.add_colour (good := good) (hsep i (mem_insert_self ..))
      (hsmall i (mem_insert_self ..)) (fun S ↦ ih (K := S)
        (fun j hj ↦ hsep j (mem_insert_of_mem hj))
        (fun j hj ↦ hsmall j (mem_insert_of_mem hj))) ?_
    intro x hx
    obtain ⟨k, hk, h3⟩ := hc x hx
    rcases mem_insert.1 hk with rfl | hk
    · exact Or.inr h3
    · exact Or.inl ⟨k, hk, h3⟩

/-- A rectangular array with the same number of blocks of each colour. -/
theorem BlockCover.uniform {J : Finset ι}
    (hsep : ∀ i ∈ I, Separated (fun x ↦ g.ball x r) J (T i))
    (hsmall : ∀ i ∈ I, ∀ j ∈ J, Small g t (T i j))
    (hc : ∀ x, ∃ i ∈ I, g.ball x (3 * r) ⊆ J.biUnion (T i)) :
    BlockCover (fun x ↦ g.ball x r) (Small g t) univ I.card (I.card * J.card) := by
  simpa using BlockCover.of_colours (K := univ) (J := fun _ ↦ J) hsep hsmall (fun x _ ↦ hc x)

end ManyBody.SpectralFlow.Regional

end
