/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BranchState
import LGTLean.Examples.AbelianFlow.CircuitCover

/-!
# The number of local purity tests a gate can affect

One estimate uses the number of wires of the gate, irrespective of the
distance between them. A second uses its diameter. We may charge the
lesser of the two separately at each gate, including on adaptive paths.
Empty and single-wire cells never affect these tests.
-/

open Finset ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality QuantumCircuit.Cut

variable {L r t : ℕ} [NeZero L] {S : Finset (TorusLink L L)}

/-- All test blocks, one for each possible centre. -/
def testBlock (L r : ℕ) [NeZero L] (o : TorusLink L L) := (linkGeometry L).ball o r

/-- Diameter measured in the original link geometry. -/
def blockDiameter (S : Finset (TorusLink L L)) : ℕ :=
  S.sup fun x ↦ S.sup fun y ↦ (linkGeometry L).dist x y

theorem blockDiameter_le (h : Small (linkGeometry L) t S) : blockDiameter S ≤ t :=
  Finset.sup_le fun x hx ↦ Finset.sup_le fun y hy ↦ h x hx y hy

theorem small_blockDiameter (S : Finset (TorusLink L L)) :
    Small (linkGeometry L) (blockDiameter S) S := by
  intro x hx y hy
  exact (le_sup (f := fun y ↦ (linkGeometry L).dist x y) hy).trans
    (le_sup (f := fun x ↦ S.sup fun y ↦ (linkGeometry L).dist x y) hx)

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

theorem crossed_sites (r : ℕ) (S : Finset (TorusLink L L)) :
    (crossed (testBlock L r) S).card ≤ S.card * (8 * (1 + r) ^ 2) := by
  refine (card_le_card ?_).trans (card_biUnion_le_card_mul S (testBlock L r) _
    (fun x _ ↦ testBlock_card _ _ x))
  intro o ho
  obtain ⟨x, hx, he⟩ := hit ho
  exact mem_biUnion.2 ⟨x, hx, (linkGeometry L).mem_ball.2 he⟩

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

/-- Gate-by-gate bound on affected centres. -/
def cutCharge (r : ℕ) (S : Finset (TorusLink L L)) : ℕ :=
  if S.card ≤ 1 then 0 else min (S.card * (8 * (1 + r) ^ 2))
    (8 * (1 + (r + blockDiameter S)) ^ 2)

theorem crossed_le_charge (r : ℕ) (S : Finset (TorusLink L L)) :
    (crossed (testBlock L r) S).card ≤ cutCharge r S := by
  rw [cutCharge]
  split
  · next h => rw [crossed_zero r h, card_empty]
  · exact le_min (crossed_sites ..) (crossed_diameter r (small_blockDiameter _))

theorem cutCharge_le_sites (r : ℕ) (S : Finset (TorusLink L L)) :
    cutCharge r S ≤ S.card * (8 * (1 + r) ^ 2) := by
  rw [cutCharge]
  split
  exacts [Nat.zero_le _, min_le_left _ _]

theorem cutCharge_le_diameter (r : ℕ) (h : Small (linkGeometry L) t S) :
    cutCharge r S ≤ 8 * (1 + (r + t)) ^ 2 := by
  rw [cutCharge]
  split
  · exact Nat.zero_le _
  · refine (min_le_right ..).trans ?_
    have := blockDiameter_le h
    gcongr

theorem crossed_cost {Γ : QuantumCircuit.Geometry (TorusLink L L)}
    (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (r : ℕ) (b : Γ.Cell) :
    (crossed (testBlock L r) (Γ.cell b)).card ≤ Γ.cost b * (8 * (1 + (r + t)) ^ 2) :=
  (crossed_diameter r (hd b)).trans (Nat.le_mul_of_pos_left _ (hp b))

end LGT.AbelianFields

end
