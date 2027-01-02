/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Reads

/-!
# One block per endpoint tile

The entire right multiplication can run on tiles indexed by the
destination, including the edges crossing a tile boundary. All
positions are computed before taking the torus distance.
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

/-- The tile of a vertex. -/
def address (p : ℕ) (v : 𝒱) := (bucket p v.1, bucket p v.2)

def block (p : ℕ) (c : Bool) (e : ℰ) := address p (endpoint c e)

theorem block_count (S : Finset ℰ) (p : ℕ) (c : Bool) :
    (S.image (block p c)).card ≤ chunks L p ^ 2 := by
  simpa [sq] using card_le_univ (S.image (block p c))

/-- Distance from the center of an update, measured at the controlling endpoint. -/
theorem near_center (hz : z ∈ deps r c e) :
    (linkGeometry L).dist z (endpoint c e, false) ≤ 1 := by
  rcases mem_insert.1 hz with rfl | h
  · rw [(linkGeometry L).symm]
    cases c
    · exact ((linkGeometry L).refl _).trans_le (by decide)
    exact unit_step _
  rw [(mem_useAt.1 h).2]
  exact ((linkGeometry L).refl (endpoint c e, false)).trans_le (by decide)

theorem small (hp : 0 < p) (ht : 2 * p ≤ t) (r : ℕ) (c : Bool)
    (S : Finset ℰ) (i : ℰ) (h : ∀ e ∈ S, block p c e = block p c i) :
    Small (linkGeometry L) t (S.biUnion (deps r c)) := by
  intro x hx y hy
  obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
  obtain ⟨f, hf, hyf⟩ := mem_biUnion.1 hy
  obtain ⟨ha, hb⟩ := Prod.mk.inj ((h e he).trans (h f hf).symm)
  let u := (endpoint c e, false)
  let v := (endpoint c f, false)
  have huv : (linkGeometry L).dist u v ≤ (p - 1) + (p - 1) :=
    Nat.add_le_add (chunk_diam hp (congrArg Fin.val ha)) (chunk_diam hp (congrArg Fin.val hb))
  have hxu : (linkGeometry L).dist x u ≤ 1 := near_center hxe
  have hvy : (linkGeometry L).dist v y ≤ 1 := by rw [(linkGeometry L).symm]; exact near_center hyf
  exact ((linkGeometry L).triangle x u y).trans ((Nat.add_le_add hxu
    (((linkGeometry L).triangle u v y).trans (Nat.add_le_add huv hvy))).trans (by omega))

end LGT.QuantumDouble.Forest

end
