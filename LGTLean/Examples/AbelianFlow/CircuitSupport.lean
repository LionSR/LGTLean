/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BranchState
import LGTLean.Examples.AbelianFlow.CircuitCover

/-!
# The number of balls cut by a gate

The distance of two links is the sum of the two cyclic distances of their base points
(`linkGeometry L`), so that a ball of radius `r` has at most `8 (1 + r) ^ 2` links. Let a gate act
on a set `S` of links, and consider the balls of radius `r` about all links. The gate cuts a ball if
`S` is neither contained in it nor disjoint from it (`QuantumCircuit.Cut.crossed`). We bound the
number of cut balls in two ways:

* by `8 |S| (1 + r) ^ 2`, whatever the distances between the links of `S`;
* by `8 (1 + r + t) ^ 2` if `S` has diameter at most `t`, whatever the number of its links.

A gate on at most one link cuts no ball. The smaller of the two bounds is `cutCharge r S`. These
counts are used for lower bounds on the number of gates: a ball that is cut by no gate of a circuit
keeps the product structure of the input.

## Main definitions

* `LGT.AbelianFields.testBlock`: the ball about a link.
* `LGT.AbelianFields.blockDiameter`: the diameter of a set of links.
* `LGT.AbelianFields.cutCharge`: the bound on the number of cut balls.

## Main results

* `LGT.AbelianFields.crossed_sites`, `LGT.AbelianFields.crossed_diameter`,
  `LGT.AbelianFields.crossed_le_charge`.
-/

open Finset ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality QuantumCircuit.Cut

variable {L r t : ℕ} [NeZero L] {S : Finset (TorusLink L L)}

/-- The ball of radius `r` about the link `o`. -/
def testBlock (L r : ℕ) [NeZero L] (o : TorusLink L L) := (linkGeometry L).ball o r

/-- The largest distance of two links of `S`. -/
def blockDiameter (S : Finset (TorusLink L L)) : ℕ :=
  S.sup fun x ↦ S.sup fun y ↦ (linkGeometry L).dist x y

theorem blockDiameter_le (h : Small (linkGeometry L) t S) : blockDiameter S ≤ t :=
  Finset.sup_le fun x hx ↦ Finset.sup_le fun y hy ↦ h x hx y hy

/-- Any two links of `S` have distance at most the diameter of `S`. -/
theorem small_blockDiameter (S : Finset (TorusLink L L)) :
    Small (linkGeometry L) (blockDiameter S) S := by
  intro x hx y hy
  exact (le_sup (f := fun y ↦ (linkGeometry L).dist x y) hy).trans
    (le_sup (f := fun x ↦ S.sup fun y ↦ (linkGeometry L).dist x y) hx)

/-- A ball of radius `r` has at most `8 (1 + r) ^ 2` links. -/
theorem testBlock_card (L r : ℕ) [NeZero L] (o : TorusLink L L) :
    (testBlock L r o).card ≤ 8 * (1 + r) ^ 2 := by
  have h := (linkGeometry L).card_ball o r
  unfold volumeBound at h
  exact_mod_cast h

variable {o : TorusLink L L}

private theorem hit (h : o ∈ crossed (testBlock L r) S) :
    ∃ x ∈ S, (linkGeometry L).dist x o ≤ r := by
  obtain ⟨x, hx, he⟩ := not_disjoint_iff.1 ((not_or.1 (mem_crossed.1 h)).2)
  exact ⟨x, hx, by rw [(linkGeometry L).symm]; exact (linkGeometry L).mem_ball.1 he⟩

/-- A gate on the set `S` cuts at most `8 |S| (1 + r) ^ 2` of the balls of radius `r`. -/
theorem crossed_sites (r : ℕ) (S : Finset (TorusLink L L)) :
    (crossed (testBlock L r) S).card ≤ S.card * (8 * (1 + r) ^ 2) := by
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul S (testBlock L r) _
    (fun x _ ↦ testBlock_card _ _ x))
  intro o ho
  obtain ⟨x, hx, he⟩ := hit ho
  exact mem_biUnion.2 ⟨x, hx, (linkGeometry L).mem_ball.2 he⟩

/-- A gate of diameter at most `t` cuts at most `8 (1 + r + t) ^ 2` of the balls of radius `r`. -/
theorem crossed_diameter (r : ℕ) (h : Small (linkGeometry L) t S) :
    (crossed (testBlock L r) S).card ≤ 8 * (1 + (r + t)) ^ 2 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact (crossed_sites (L := L) r ∅).trans (by simp)
  refine (card_le_card ?_).trans (testBlock_card _ _ x)
  intro o ho
  obtain ⟨y, hy, he⟩ := hit ho
  exact (linkGeometry L).mem_ball.2 (((linkGeometry L).triangle x y o).trans
    ((Nat.add_le_add (h x hx y hy) he).trans_eq (add_comm ..)))

private theorem crossed_zero (r : ℕ) (h : S.card ≤ 1) :
    crossed (testBlock L r) S = ∅ := by
  refine eq_empty_of_forall_notMem fun o ho ↦ ?_
  obtain ⟨x, hx, he⟩ := hit ho
  apply mem_crossed.1 ho
  left
  intro y hy
  rw [card_le_one.1 h y hy x hx]
  exact (linkGeometry L).mem_ball.2 (by rwa [(linkGeometry L).symm])

/-- Zero if `S` has at most one link, and otherwise the smaller of `8 |S| (1 + r) ^ 2` and
`8 (1 + r + t) ^ 2`, where `t` is the diameter of `S`. -/
def cutCharge (r : ℕ) (S : Finset (TorusLink L L)) : ℕ :=
  if S.card ≤ 1 then 0 else min (S.card * (8 * (1 + r) ^ 2))
    (8 * (1 + (r + blockDiameter S)) ^ 2)

/-- A gate on the set `S` cuts at most `cutCharge r S` of the balls of radius `r`. -/
theorem crossed_le_charge (r : ℕ) (S : Finset (TorusLink L L)) :
    (crossed (testBlock L r) S).card ≤ cutCharge r S := by
  rw [cutCharge]
  split
  · next h => rw [crossed_zero r h, card_empty]
  · exact le_min (crossed_sites ..) (crossed_diameter r (small_blockDiameter _))

/-- The number `cutCharge r S` is at most `8 |S| (1 + r) ^ 2`. -/
theorem cutCharge_le_sites (r : ℕ) (S : Finset (TorusLink L L)) :
    cutCharge r S ≤ S.card * (8 * (1 + r) ^ 2) := by
  rw [cutCharge]
  split
  exacts [Nat.zero_le _, min_le_left _ _]

/-- If `S` has diameter at most `t`, then `cutCharge r S ≤ 8 (1 + r + t) ^ 2`. -/
theorem cutCharge_le_diameter (r : ℕ) (h : Small (linkGeometry L) t S) :
    cutCharge r S ≤ 8 * (1 + (r + t)) ^ 2 := by
  rw [cutCharge]
  split
  · exact Nat.zero_le _
  · refine (min_le_right ..).trans ?_
    have := blockDiameter_le h
    gcongr

/-- If all gates of a circuit geometry have positive cost and diameter at most `t`, each gate cuts
at most its cost times `8 (1 + r + t) ^ 2` of the balls of radius `r`. -/
theorem crossed_cost {Γ : QuantumCircuit.Geometry (TorusLink L L)}
    (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (r : ℕ) (b : Γ.Cell) :
    (crossed (testBlock L r) (Γ.cell b)).card ≤ Γ.cost b * (8 * (1 + (r + t)) ^ 2) :=
  (crossed_diameter r (hd b)).trans (Nat.le_mul_of_pos_left _ (hp b))

end LGT.AbelianFields

end
