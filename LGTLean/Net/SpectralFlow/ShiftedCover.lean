/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockCircuit

/-!
# Circuit schedules from coloured covers

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. We construct
ordered covers of a region `K` by batches of blocks for the balls of a radius `r` (`BlockCover`). In
such a cover the blocks of a batch are separated, that is, no ball of radius `r` meets two of them.
When a batch with the union `T` is added to a region `S`, then `S` and `T` lie in the new region
`R`, and the intersection of `R` with every ball of radius `r` lies in `S` or in `T`. Each batch
becomes one layer of a circuit.

Let `I` be a finite set of colours, and let each colour `i` have separated blocks `T i j`,
`j ∈ J i`, of diameter at most `t`. Blocks of different colours may overlap. Suppose that for every
ball of radius `r` that meets `K`, the concentric ball of radius `3 r` is covered by the blocks of a
single colour. Then `K` has an ordered cover with `|I|` batches and `∑ i ∈ I, |J i|` blocks of
diameter at most `t`.

For the proof add the colours one at a time. Before the last colour, remove from `K` all balls of
radius `r` that are not covered with the margin by the earlier colours. A ball that meets both the
removed part and `K` is within distance `3 r` of the centre of a removed ball, and is hence covered
by the last colour. With only two colours the margin is not needed.

## Main results

* `ManyBody.SpectralFlow.Regional.BlockCover.two`: two colours, without a margin.
* `ManyBody.SpectralFlow.Regional.BlockCover.add_colour`: adding one colour.
* `ManyBody.SpectralFlow.Regional.BlockCover.of_colours`: the statement above.
-/

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V ι κ : Type} [Fintype V] [DecidableEq V]
  {D : ℝ} {m r t : ℕ} {g : Geometry V D m}
  {I : Finset κ} {J : κ → Finset ι} {T : κ → ι → Finset V} {K : Finset V}

omit [DecidableEq V] in
/-- A subset of a set of diameter at most `t` has diameter at most `t`. -/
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

/-- Let `U j` and `W j`, `j ∈ J`, be two families of separated blocks of diameter at most `t`. If
every ball of radius `r` that meets `K` is contained in `⋃ U j` or in `⋃ W j`, then `K` has an
ordered cover by two batches with `2 |J|` blocks. -/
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

/-- Let `good` be a set of centres such that every region which meets only balls of radius `r` with
centres in `good` has an ordered cover by `d` batches with `n` blocks. Let `U j`, `j ∈ J`, be
separated blocks of diameter at most `t`. If for every ball of radius `r` that meets `K` either its
centre is in `good` or the concentric ball of radius `3 r` is contained in `⋃ U j`, then `K` has an
ordered cover by `d + 1` batches with `n + |J|` blocks. -/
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

/-- **One batch for each colour.** For every colour `i ∈ I` let `T i j`, `j ∈ J i`, be separated
blocks of diameter at most `t`. Suppose that for every `x` whose ball of radius `r` meets `K` there
is a colour whose blocks cover the ball of radius `3 r` about `x`. Then `K` has an ordered cover by
`|I|` batches with `∑ i ∈ I, |J i|` blocks. -/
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

/-- The case of `BlockCover.of_colours` in which all colours have the same index set `J` of blocks
and `K` is the set of all sites: the cover has `|I|` batches and `|I| |J|` blocks. -/
theorem BlockCover.uniform {J : Finset ι}
    (hsep : ∀ i ∈ I, Separated (fun x ↦ g.ball x r) J (T i))
    (hsmall : ∀ i ∈ I, ∀ j ∈ J, Small g t (T i j))
    (hc : ∀ x, ∃ i ∈ I, g.ball x (3 * r) ⊆ J.biUnion (T i)) :
    BlockCover (fun x ↦ g.ball x r) (Small g t) univ I.card (I.card * J.card) := by
  simpa using BlockCover.of_colours (K := univ) (J := fun _ ↦ J) hsep hsmall (fun x _ ↦ hc x)

end ManyBody.SpectralFlow.Regional

end
