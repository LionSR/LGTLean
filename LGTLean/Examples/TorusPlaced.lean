/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MatterLatticePlanar
import LGTLean.Gauge.Lattices.SquareTorusSymmetry
import LGTLean.Gauge.Lattices.TorusFoldingPlane

/-!
# The torus as a lattice that is placed in the plane

The `L × L` torus, folded in both directions, lies in a square of the plane, with at most twelve
links and vertices at a position (`LGT.YangMills.MatterLattice.isPlacedLattice_squareTorus`). **For
every rectangle of the torus there is such a folding for which the rectangle is the set of the
vertices with positions in a rectangle at the corner of the square**
(`LGT.YangMills.MatterLattice.exists_isPlacedLattice_rectangle`). So the area laws for placed
lattices give area laws for the rectangles of the torus. The Hamiltonian need not be invariant under
a reflection.
-/

open ManyBody LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks LGT.TorusFolding

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

variable {L : ℕ}

theorem one_ne_zero_zmod (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨hL⟩
  exact one_ne_zero

/-- For `L ≥ 2` a plaquette of the torus has four different links. -/
theorem isSquareLattice_squareTorus (hL : 2 ≤ L) :
    IsSquareLattice (squareTorus L) (squareTorusPlaquettes L) where
  src_ne_dst := by
    rintro ⟨v, _ | _⟩ h
    · exact one_ne_zero_zmod hL (left_eq_add.1 (congrArg Prod.fst h))
    · exact one_ne_zero_zmod hL (left_eq_add.1 (congrArg Prod.snd h))
  length_eq _ := rfl
  nodup v := by
    have h1 := one_ne_zero_zmod hL
    simp [squarePlaquette, Prod.ext_iff, h1]

/-- **The translations are symmetries of the torus.** -/
theorem isLatticeSymmetry_squareTorus (w : ZMod L × ZMod L) :
    IsLatticeSymmetry (squareTorus L) (squareTorusPlaquettes L) (squareTorusTranslation L w).vertex
      (squareTorusTranslation L w).link (Equiv.addRight w) where
  src _ := rfl
  dst := by
    rintro ⟨⟨x, y⟩, _ | _⟩ <;> refine Prod.ext ?_ ?_ <;> simp [squareTorusTranslation] <;> abel
  steps v := by
    simp [squarePlaquette, squareTorusTranslation, Prod.ext_iff, add_right_comm]

/-- The position of a link or a vertex of the folded torus: a link is at the position of the vertex
where it begins. -/
def torusPos [NeZero L] (r : ℕ × ℕ) (c : ZMod L × ZMod L)
    (s : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) : ↥(rectangularDomain L L) :=
  foldPos r c (Sum.elim Prod.fst id s)

/-- **The folded torus is a placed lattice**, with at most twelve links and vertices at a
position. -/
theorem isPlacedLattice_squareTorus [NeZero L] (hL : 2 ≤ L) {r : ℕ × ℕ} (hr : r.1 ≤ 1 ∧ r.2 ≤ 1)
    (c : ZMod L × ZMod L) :
    IsPlacedLattice (squareTorus L) (squareTorusPlaquettes L) (torusPos r c) 12 4 where
  toIsSquareLattice := isSquareLattice_squareTorus hL
  card_pos_le p := by
    classical
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ.filter fun v ↦ foldPos r c v = p) ×ˢ
      (Finset.univ : Finset (Option Bool)))
      (fun s ↦ (Sum.elim Prod.fst id s, Sum.elim (fun e ↦ some e.2) (fun _ ↦ none) s))
      (fun s hs ↦ ?_) fun s _ s' _ h ↦ ?_).trans ?_
    · exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hs).2⟩, Finset.mem_univ _⟩
    · rcases s with ⟨v, d⟩ | v <;> rcases s' with ⟨v', d'⟩ | v' <;>
        simp_all only [Sum.elim_inl, Sum.elim_inr, id_eq, Prod.mk.injEq, Option.some.injEq,
          reduceCtorEq, and_false]
    · rw [Finset.card_product]
      exact Nat.mul_le_mul (card_foldPos_le hr c p) le_rfl
  card_loop_le e := by
    classical
    refine (Finset.card_le_card (t := {e.1, (e.1.1 - 1, e.1.2), (e.1.1, e.1.2 - 1)})
      fun p hp ↦ ?_).trans (Finset.card_le_three.trans (by norm_num))
    have h1 := (Finset.mem_filter.1 hp).2
    simp only [squarePlaquette, Lattice.Path.links, Finset.mem_insert, Finset.notMem_empty,
      or_false] at h1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases h1 with rfl | rfl | rfl | rfl <;> simp
  card_link_le v := by
    classical
    refine (Finset.card_le_card (t := {(v, false), (v, true), ((v.1 - 1, v.2), false),
      ((v.1, v.2 - 1), true)}) fun e he ↦ ?_).trans Finset.card_le_four
    have h1 := (Finset.mem_filter.1 he).2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases e with ⟨w, _ | _⟩ <;> rcases h1 with rfl | rfl <;> simp
  exists_edist_le v := by
    refine ⟨foldPos r c v, fun e he ↦ ?_⟩
    simp only [squarePlaquette, Lattice.Path.links, Finset.mem_insert, Finset.notMem_empty,
      or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
    · exact edist_foldPos_fst_le hr.1 c v
    · exact edist_foldPos_snd_le hr.2 c v
    · exact (SimpleGraph.edist_self).trans_le zero_le_one
  pos_link _ := rfl
  edist_dst_le := by
    rintro ⟨v, _ | _⟩ <;> rw [SimpleGraph.edist_comm]
    exacts [edist_foldPos_fst_le hr.1 c v, edist_foldPos_snd_le hr.2 c v]

/-- The matter at the vertices of a set `R`, and the links that begin there. -/
def sitesFrom [NeZero L] (R : Finset (ZMod L × ZMod L)) :
    Finset ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) :=
  Finset.univ.filter fun s ↦ Sum.elim Prod.fst id s ∈ R

/-- **A folding for a rectangle.** For every `a' × b'` rectangle of the torus the torus is placed in
the plane such that the links and vertices with positions in a set `A` are the vertices of the
rectangle and the links that begin there, and `|∂A| ≤ a' + b'`. -/
theorem exists_isPlacedLattice_rectangle [NeZero L] (hL : 2 ≤ L) (s : ZMod L × ZMod L)
    {a' b' : ℕ} (ha : 1 ≤ a') (haL : a' ≤ L) (hb : 1 ≤ b') (hbL : b' ≤ L) :
    ∃ (pos : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → ↥(rectangularDomain L L))
      (A : Finset ↥(rectangularDomain L L)),
      IsPlacedLattice (squareTorus L) (squareTorusPlaquettes L) pos 12 4 ∧
        sitesOver pos A = sitesFrom (torusRectangle s a' b') ∧
        (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) = torusRectangle s a' b' ∧
        (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card ≤ a' + b' := by
  classical
  obtain ⟨r, hr, c', k, k', hk, hmem⟩ := exists_foldPos_mem_corner_iff ha haL hb hbL s
  refine ⟨torusPos r c', corner L k k', isPlacedLattice_squareTorus hL hr c', ?_, ?_,
    (card_edgeBoundary_corner_le k k').trans hk⟩
  · ext x
    rw [mem_sitesOver, sitesFrom, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact hmem _
  · ext v
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and]
    exact hmem _

end MatterLattice

end YangMills

end LGT

end
