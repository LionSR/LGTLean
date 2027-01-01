/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.SeamCoordinates

/-!
# Two simultaneous differences, one for each seam

One pass suffices for the two seams together. There is at most one gate
per orientation in a layer. Inverting the circuit distributes the values
held at the corner along the seams.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

namespace Seam

variable {r t : ℕ}

/-- The last entry of each seam and the sites away from both seams are idle. -/
def time (r : ℕ) (e : ℰ) :=
  if normal e + 1 = 0 ∧ along e + 1 ≠ 0 then (along e).val / r else chunks L r

omit [NeZero L] in
theorem active {e : ℰ} (h : time r e < chunks L r) :
    normal e + 1 = 0 ∧ along e + 1 ≠ 0 ∧ time r e = (along e).val / r := by
  rw [time] at h ⊢
  split_ifs at h ⊢ with he
  · exact ⟨he.1, he.2, rfl⟩
  · exact (lt_irrefl _ h).elim

theorem time_le {e f : ℰ} (h : time r e < chunks L r) (hf : f ∈ inputs e) :
    time r e ≤ time r f := by
  rcases mem_insert.1 hf with rfl | he
  · exact le_rfl
  rw [mem_singleton.1 he]
  rcases lt_or_ge (time r (step e)) (chunks L r) with hs | hs
  · rw [(active h).2.2, (active hs).2.2, (step_spec e).2.1,
      val_add_one_of_ne_zero (active h).2.1]
    exact Nat.div_le_div_right (Nat.le_succ _)
  · exact h.le.trans hs

theorem same_chunk {e f : ℰ} (hr : 0 < r) (h : time r e < chunks L r)
    (ht : time r e = time r f) (hd : e.2.toNat = f.2.toNat) :
    (linkGeometry L).dist e f ≤ r - 1 := by
  obtain ⟨he, _, hu⟩ := active h
  obtain ⟨hf, _, hv⟩ := active (ht ▸ h : time r f < chunks L r)
  have ha := chunk_diam hr (hu.symm.trans (ht.trans hv))
  have hn := add_right_cancel (he.trans hf.symm)
  rcases e with ⟨⟨x, y⟩, b⟩
  rcases f with ⟨⟨z, w⟩, c⟩
  cases b <;> cases c <;> simp [Bool.toNat] at hd
  · change x = z at hn
    subst z
    change cycleDist x x + cycleDist y w ≤ r - 1
    rwa [cycleDist_self, zero_add]
  · change y = w at hn
    subst w
    change cycleDist x z + cycleDist y y ≤ r - 1
    rwa [cycleDist_self, add_zero]

theorem small_inputs (hr : 0 < r) (ht : r + 1 ≤ t) {u : ℕ} (hu : u < chunks L r) (j : ℕ) :
    Small (linkGeometry L) t ((tile (time r) (fun e ↦ e.2.toNat) u j).biUnion inputs) := by
  intro a ha b hb
  obtain ⟨e, he, hae⟩ := mem_biUnion.1 ha
  obtain ⟨f, hf, hbf⟩ := mem_biUnion.1 hb
  obtain ⟨hu', hj⟩ := mem_tile.1 he
  obtain ⟨hv, hk⟩ := mem_tile.1 hf
  have := same_chunk hr (hu'.trans_lt hu) (hu'.trans hv.symm) (hj.trans hk.symm)
  have ha' := inputs_dist hae
  rw [(linkGeometry L).symm] at ha'
  have := inputs_dist hbf
  have := (linkGeometry L).triangle a e f
  have := (linkGeometry L).triangle a f b
  omega

variable {G : Type} [Group G]

theorem schedule (hr : 0 < r) (ht : r + 1 ≤ t) :
    Schedule (diff (L := L) (G := G)) inputs (time r) (fun e ↦ e.2.toNat) (chunks L r)
      (fun _ ↦ 2) (Small (linkGeometry L) t) where
  reads := diff_reads
  idle e he y := ite_eq_right fun h ↦
    not_le.2 ((ite_eq_left h : time r e = _).trans_lt (val_div_lt _ r)) he
  bound e _ := by cases e.2 <;> decide
  later _ h _ hf := time_le h hf
  merge _ _ _ _ _ he hf := congrArg Bool.toNat ((inputs_dir he).symm.trans (inputs_dir hf))
  allowed _ hu j _ := small_inputs hr ht hu j

variable (L G) [Fintype G] [DecidableEq G]

/-- Compress both seams at once. -/
theorem exists_diff (hr : 0 < r) (ht : r + 1 ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ chunks L r ∧ c.gateCount ≤ 2 * chunks L r ∧ Implements c.op diff := by
  simpa only [sum_const, card_range, smul_eq_mul, mul_comm (chunks L r)] using
    (schedule hr ht).compile (X := fun _ ↦ G) diff_triangular (hasBlocks (linkGeometry L) t)

end Seam

end LGT.QuantumDouble.TreeRegisters

end
