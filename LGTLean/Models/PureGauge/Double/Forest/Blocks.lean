/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Clock

/-!
# A batched forest on the physical links

Run the source updates grouped by source, then the destination updates
grouped by destination. Cross-tile edges travel with the endpoint that
controls the operation. The total gate bound is independent of the
number of small tiles per rectangle.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

variable {p b : ℕ} {e f z : (ZMod L × ZMod L) × Bool} {c : Bool}

theorem source_batch (hp : 0 < p) (ht : 2 * p ≤ t) (r : ℕ) :
    Batched (forest L r)ᶜ (deps r false) (fun _ ↦ 0) 1 (block p false)
      (Small (linkGeometry L) t) := by
  refine ⟨fun S _ i _ h ↦ small hp ht _ _ S i h, fun _ _ ↦ by decide,
    fun _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ _ ↦ rfl, ?_⟩
  intro e he f hf _ z h h'
  rcases centers h h' with h | h | h
  · exact congrArg (address p) h
  · exact (outside he h).elim
  exact (outside hf h).elim

theorem dest_batch (hp : 0 < p) (hb : 0 < b) (ht : 2 * p ≤ t) :
    Batched univ (deps (p * b) true) (whenRight p b) (2 * b - 1) (block p true)
      (Small (linkGeometry L) t) := by
  refine ⟨fun S _ i _ h ↦ small hp ht _ _ S i h, fun e _ ↦ tick_lt p hb e,
    ?_, fun _ _ _ _ h ↦ congrArg (tick b) h, ?_⟩
  · intro e _ f _ h
    rcases mem_insert.1 h with rfl | h
    · exact le_rfl
    exact (follows hp hb h).elim (fun h ↦ (congrArg (tick b) h).le) LT.lt.le
  intro e _ f _ he z h h'
  rcases centers h h' with h | h | h
  · exact congrArg (address p) h
  · exact ((follows hp hb h).resolve_right he.symm.not_lt).symm
  exact (follows hp hb h).resolve_right he.not_lt

variable [Fintype G] [DecidableEq G]

/-- **Two gates per tile in total.** A rectangular gauge forest with
root spacing `p*b` in depth `2*b` and range `2*p`. The number of physical
registers is unchanged, even at an incomplete last row or column. -/
theorem batched (hp : 0 < p) (hb : 0 < b) (ht : 2 * p ≤ t)
    (hΓ : HasBlocks Γ (Small (linkGeometry L) t)) :
    Costed Γ (2 * b) (2 * chunks L p ^ 2) (encode (G := G) (p * b)) := by
  have hr := Nat.mul_pos hp hb
  have hs := (source_batch hp ht _).compile (push_reads _ false)
    (reversible hr false (G := G)) hΓ
  have hd := (dest_batch hp hb ht).compile (push_reads _ true)
    (reversible hr true (G := G)) hΓ
  have he : write (push (L := L) (G := G) (p * b) true) univ = push (p * b) true := by
    funext x e
    simp [write]
  rw [he] at hd
  rw [encode_eq]
  exact (hs.then_do hd).mono (by omega) (by
    rw [two_mul]
    exact Nat.add_le_add (block_count _ _ _) (block_count _ _ _))

end LGT.QuantumDouble.Forest

end
