/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreeSchedule
import LGTLean.Gauge.Lattices.TorusDistance
import LGTLean.Net.SpectralFlow.BlockCircuit

/-!
# Local reversible circuits for tree coordinates

On the same torus geometry used in the propagation estimates and for every finite
group, the spanning tree transformation needs at most three passes across the
tiles. No degree of freedom is discarded. This includes links whose endpoints lie
on opposite sides of a cut.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {r t : ℕ}

/-- The diameter of a tile on the cycle, including a possible short final tile. -/
theorem chunk_diam {x y : ZMod L} (hr : 0 < r) (h : x.val / r = y.val / r) :
    cycleDist x y ≤ r - 1 := by
  have hx := Nat.div_add_mod x.val r
  have hy := Nat.div_add_mod y.val r
  have := Nat.mod_lt x.val hr
  have := Nat.mod_lt y.val hr
  rw [h] at hx
  rcases le_total y.val x.val with ha | ha
  · rw [cycleDist, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub ha]
    omega
  · rw [cycleDist_comm, cycleDist, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_sub ha]
    omega

theorem unit_step (e : ℰ) : torusDist ((squareTorus L).dst e) e.1 ≤ 1 := by
  rcases e with ⟨⟨x, y⟩, b⟩
  cases b
  · simpa [torusDist, cycleDist_self] using cycleDist_add_one_le x
  · simpa [torusDist, cycleDist_self] using cycleDist_add_one_le y

theorem parent_dist (v : 𝒱) : torusDist v (parent v).1 ≤ 1 := by
  have h := unit_step (parent v)
  rw [parent_dst] at h
  exact h

theorem reads_dist {e f : ℰ} (hf : f ∈ reads e) : (linkGeometry L).dist e f ≤ 2 := by
  rcases mem_reads.1 hf with rfl | h | h
  · rw [(linkGeometry L).refl]
    exact Nat.zero_le _
  · rw [(mem_control.1 h).2]
    exact (parent_dist _).trans (by decide)
  · rw [(mem_control.1 h).2]
    let v := (squareTorus L).dst e
    have h1 : (linkGeometry L).dist e (v, false) ≤ 1 := by
      rw [(linkGeometry L).symm]
      exact unit_step e
    exact ((linkGeometry L).triangle e (v, false) _).trans (Nat.add_le_add h1 (parent_dist v))

theorem small_reads (hr : 0 < r) (ht : 2 * r + 2 ≤ t) (u j : ℕ) :
    Small (linkGeometry L) t ((tile (clock r) (slot r) u j).biUnion reads) := by
  intro a ha b hb
  obtain ⟨e, he, hae⟩ := mem_biUnion.1 ha
  obtain ⟨f, hf, hbf⟩ := mem_biUnion.1 hb
  obtain ⟨hu, hj⟩ := mem_tile.1 he
  obtain ⟨hv, hk⟩ := mem_tile.1 hf
  obtain ⟨hx, hy⟩ := same_tile (hu.trans hv.symm) (hj.trans hk.symm)
  have h : (linkGeometry L).dist e f ≤ (r - 1) + (r - 1) :=
    Nat.add_le_add (chunk_diam hr hx) (chunk_diam hr hy)
  have ha' := reads_dist hae
  rw [(linkGeometry L).symm] at ha'
  have := reads_dist hbf
  have := (linkGeometry L).triangle a e f
  have := (linkGeometry L).triangle a f b
  omega

variable {G : Type} [Group G]

/-- The schedule works with this geometry for every group. -/
theorem schedule (hr : 0 < r) (ht : 2 * r + 2 ≤ t) :
    Schedule (unpack (L := L) (G := G)) reads (clock r) (slot r) (3 * chunks L r)
      (slots L r) (Small (linkGeometry L) t) where
  reads := unpack_reads
  idle e he := (not_le.2 (clock_lt e r) he).elim
  bound e _ := slot_lt e r
  later _ _ _ hf := clock_mono hf r
  merge _ _ _ h _ he hf := same_slot h he hf
  allowed u _ j _ := small_reads hr ht u j

variable (G L) [Fintype G] [DecidableEq G]

/-- **Exact circuit for unpacking a gauge configuration.** The bounds hold
simultaneously for any tile width, with gates of diameter at most `2r + 2`. -/
theorem exists_unpack (hr : 0 < r) (ht : 2 * r + 2 ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ 3 * chunks L r ∧ c.gateCount ≤ 2 * chunks L r ^ 2 + chunks L r ∧
        Implements c.op unpack := by
  rw [← slots_sum]
  exact (schedule hr ht).compile triangular (hasBlocks _ _)

end LGT.QuantumDouble.TreeRegisters

end
