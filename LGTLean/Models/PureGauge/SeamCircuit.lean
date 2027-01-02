/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.SeamCoordinates

/-!
# A circuit for the finite differences along the links that close the torus

Setting: the `L × L` square torus with vertices `(x, y) ∈ (ℤ/L)²` and links `(x, y, false)` to
`(x + 1, y)` and `(x, y, true)` to `(x, y + 1)`, with an element of a group `G` on every link. In
this file the *seams* are the `L` horizontal links with `x = L - 1` and the `L` vertical links
with `y = L - 1`, the links that wrap around the torus. None of them belongs to the spanning tree
`squareTorusTreeLinks`. The map `diff` of `LGTLean/Models/PureGauge/SeamCoordinates.lean` replaces
the value `y_e` on a seam link by `y_e y_{e'}⁻¹`, with `e'` the next link of the seam, except on
the last link of each seam.

For a finite group `G`, a width `r ≥ 1` and `t ≥ r + 1` the file constructs a unitary circuit that
maps `|y⟩` to `|diff y⟩`, with gates on sets of links of diameter at most `t`. Its depth is at
most `n = ⌈L/r⌉`, and it has at most `2 n` gates.

*Idea of the proof.* Cut each seam into `n` intervals of at most `r` links. An interval is updated
by one gate, which also reads the first link of the next interval. So the intervals are updated in
increasing order, and the two seams simultaneously. The adjoint circuit recovers the values along
a seam from the differences and the value at the corner.

## Main results

* `LGT.QuantumDouble.TreeRegisters.Seam.exists_diff`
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

/-- The step in which the link `e` is updated: `⌊along e / r⌋` for a seam link other than the last
one. All other links have the value `chunks L r`, which means that they are never changed. -/
def time (r : ℕ) (e : ℰ) :=
  if normal e + 1 = 0 ∧ along e + 1 ≠ 0 then (along e).val / r else chunks L r

omit [NeZero L] in
/-- A link that is changed in some step lies on a seam, is not its last link, and is updated in
the step `⌊along e / r⌋`. -/
theorem active {e : ℰ} (h : time r e < chunks L r) :
    normal e + 1 = 0 ∧ along e + 1 ≠ 0 ∧ time r e = (along e).val / r := by
  rw [time] at h ⊢
  split_ifs at h ⊢ with he
  · exact ⟨he.1, he.2, rfl⟩
  · exact (lt_irrefl _ h).elim

/-- A link read by the update of `e` is updated in the same step as `e` or later. -/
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

/-- Two links of the same direction updated in the same step have distance at most `r - 1`. -/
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

/-- For `t ≥ r + 1`, the links read by one gate have mutual distances at most `t`. -/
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

/-- The steps `time r`, with one block for each direction of the links, satisfy the conditions of
`ManyBody.Reversible.Schedule` for computing `diff` in place: `chunks L r` steps with two blocks
each, which read only sets of links of diameter at most `t`, for `r ≥ 1` and `t ≥ r + 1`. -/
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

/-- **A circuit for the differences along both seams.** For a finite group `G` and `r ≥ 1`,
`t ≥ r + 1` there is a unitary circuit with gates on sets of links of diameter at most `t`, of
depth at most `⌈L/r⌉` and with at most `2 ⌈L/r⌉` gates, that maps every basis state `|y⟩` to
`|diff y⟩`. -/
theorem exists_diff (hr : 0 < r) (ht : r + 1 ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ chunks L r ∧ c.gateCount ≤ 2 * chunks L r ∧ Implements c.op diff := by
  simpa only [sum_const, card_range, smul_eq_mul, mul_comm (chunks L r)] using
    (schedule hr ht).compile (X := fun _ ↦ G) diff_triangular (hasBlocks (linkGeometry L) t)

end Seam

end LGT.QuantumDouble.TreeRegisters

end
