/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicPlaquettePairs
import LGTLean.Gauge.PathNodup
import LGTLean.Models.YangMills.LoopOperator

/-!
# Indices and reversal for an oriented plaquette band

The site is the lower corner, independently of the orientation. The
index types, step lists and direction on a link are available without
any spectral or strong-coupling hypotheses. This also lets the signed
link waves be used independently of the two-loop contraction proofs.
-/

noncomputable section

namespace LGT.YangMills

/-- The pairs of directions of a plaquette in `D` dimensions. -/
abbrev Directions (D : ℕ) : Type := {μν : Fin D × Fin D // μν.1 < μν.2}

/-- The indices of the plaquettes of the torus. -/
abbrev PlaquetteIndex (L D : ℕ) : Type :=
  (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}

/-- A link in the positive coordinate convention. -/
abbrev TorusEdge (L D : ℕ) := (Fin D → ZMod L) × Fin D

/-- The support of either orientation. -/
abbrev faceLinks {L D : ℕ} (p : PlaquetteIndex L D) := (hypercubicSquares L D p).2.links

/-- The site, direction pair and orientation in a covariant plaquette band. -/
abbrev OrientedIndex (L D : ℕ) := (Fin D → ZMod L) × Directions D × Bool

/-- The steps of a plaquette of the torus, in one of the two orientations. -/
def orientedSteps {L D : ℕ} (p : PlaquetteIndex L D) (r : Bool) :
    List (((Fin D → ZMod L) × Fin D) × Bool) :=
  if r then reverseSteps (hypercubicSquares L D p).2.steps else (hypercubicSquares L D p).2.steps

theorem map_fst_reverseSteps {𝔼 : Type*} (l : List (𝔼 × Bool)) :
    (reverseSteps l).map Prod.fst = (l.map Prod.fst).reverse := by
  rw [reverseSteps, List.map_reverse, List.map_map]
  rfl

theorem mem_map_fst_orientedSteps {L D : ℕ} (p : PlaquetteIndex L D) (r : Bool)
    (e : (Fin D → ZMod L) × Fin D) :
    e ∈ (orientedSteps p r).map Prod.fst ↔ e ∈ (hypercubicSquares L D p).2.links := by
  rw [Lattice.Path.mem_links_iff]
  have h1 : ∀ {x y : Fin D → ZMod L} (q : (hypercubicTorus L D).Path x y),
      e ∈ q.steps.map Prod.fst ↔ e ∈ q.linkList := fun q ↦ Iff.rfl
  rw [orientedSteps, ← h1]
  split_ifs
  · rw [map_fst_reverseSteps, List.mem_reverse]
  · rfl

theorem nodup_orientedSteps {L D : ℕ} [Fact (1 < L)] (p : PlaquetteIndex L D) (r : Bool) :
    ((orientedSteps p r).map Prod.fst).Nodup := by
  have h1 : ((hypercubicSquares L D p).2.steps.map Prod.fst).Nodup := by
    refine Lattice.Path.nodup_linkList_of_card (p := (hypercubicSquares L D p).2) ?_
    rw [card_links_hypercubicSquares]
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.length]
  rw [orientedSteps]
  split_ifs
  · rw [map_fst_reverseSteps]
    exact List.nodup_reverse.2 h1
  · exact h1

variable {L D : ℕ}

/-- The direction in which a square traverses an edge of its boundary.
Its value off that boundary is immaterial. -/
def squareDirection (i : PlaquetteIndex L D × Bool) (e : (Fin D → ZMod L) × Fin D) : Bool :=
  decide ((e, true) ∈ orientedSteps i.1 i.2)

theorem mem_squareDirection {i : PlaquetteIndex L D × Bool}
    {e : (Fin D → ZMod L) × Fin D} (he : e ∈ (hypercubicSquares L D i.1).2.links) :
    (e, squareDirection i e) ∈ orientedSteps i.1 i.2 := by
  by_cases h : (e, true) ∈ orientedSteps i.1 i.2
  · simp [squareDirection, h]
  obtain ⟨⟨f, s⟩, hs, hfe⟩ := List.mem_map.1 ((mem_map_fst_orientedSteps i.1 i.2 e).2 he)
  change f = e at hfe
  subst f
  cases s
  · simpa [squareDirection, h] using hs
  · exact absurd hs h

private theorem eq_of_step_mem {E : Type*} {l : List (E × Bool)} (hl : (l.map Prod.fst).Nodup)
    {e : E} {s t : Bool} (hs : (e, s) ∈ l) (ht : (e, t) ∈ l) : s = t := by
  induction l with
  | nil => simp at hs
  | cons u l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rcases List.mem_cons.1 hs with h | h <;> rcases List.mem_cons.1 ht with h' | h'
    · exact congrArg Prod.snd (h.trans h'.symm)
    · subst u
      exact False.elim (hl.1 (List.mem_map.2 ⟨_, h', rfl⟩))
    · subst u
      exact False.elim (hl.1 (List.mem_map.2 ⟨_, h, rfl⟩))
    · exact ih hl.2 h h'

/-- Read off the unique traversal direction of a link on the boundary. -/
theorem squareDirection_of_mem [Fact (1 < L)] {p : PlaquetteIndex L D} {s v : Bool}
    {e : (Fin D → ZMod L) × Fin D} (h : (e, v) ∈ orientedSteps p s) :
    squareDirection (p, s) e = v := by
  refine eq_of_step_mem (nodup_orientedSteps p s) (mem_squareDirection ?_) h
  exact (mem_map_fst_orientedSteps p s e).1 (List.mem_map.2 ⟨(e, v), h, rfl⟩)

/-- The number of common links of two plaquettes. -/
theorem card_inter_links_eq {D L : ℕ} (hL : 3 ≤ L) (p r : PlaquetteIndex L D) :
    ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D r).2.links).card =
      if r = p then 4 else if Disjoint (hypercubicSquares L D r).2.links
        (hypercubicSquares L D p).2.links then 0 else 1 := by
  have : Fact (1 < L) := ⟨by omega⟩
  by_cases hr : r = p
  · rw [hr, Finset.inter_self, card_links_hypercubicSquares, ite_eq_left rfl]
  · rw [ite_eq_right hr]
    split_ifs with h
    · rw [Finset.disjoint_iff_inter_eq_empty.1 h.symm, Finset.card_empty]
    · exact le_antisymm (card_inter_links_hypercubicSquares_le hL (Ne.symm hr))
        (Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 fun h' ↦ h h'.symm))

/-- Simultaneous reversal of both loop orientations. -/
def reverseOrientation (L D : ℕ) : Equiv.Perm (OrientedIndex L D) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) Equiv.boolNot)

theorem reverseOrientation_apply (i : OrientedIndex L D) :
    reverseOrientation L D i = (i.1, i.2.1, !i.2.2) := rfl

theorem reverseOrientation_involutive : Function.Involutive (reverseOrientation L D) := by
  intro i
  simp [reverseOrientation_apply]

end LGT.YangMills

end
