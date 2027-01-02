/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Unpack
import LGTLean.Models.PureGauge.Double.Pinned.Orbit

/-!
# Which inputs produce the pinned vacuum?

Set the complementary links to the identity. The remaining inputs are
exactly the free gauges on the vertices. Injectivity of the circuit
proves the converse without an explicit inverse computation.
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

/-- Store a gauge on outgoing forest links. -/
def loadGauge (r : ℕ) (k : 𝒱 → G) (e : ℰ) := if e ∈ forest L r then k e.1 else 1

theorem residual_load (r : ℕ) (k : 𝒱 → G) : residual r (loadGauge r k) = 1 := by
  funext e
  by_cases he : e ∈ forest L r <;> simp [residual, loadGauge, he]

theorem key_load {k : 𝒱 → G} (hk : ∀ v ∈ roots L r, k v = 1) :
    key r (loadGauge r k) = k := by
  funext v
  by_cases hv : v ∈ roots L r
  · simp [key, hv, hk _ hv]
  rw [key, ite_eq_right hv, loadGauge, ite_eq_left (reg_mem.2 hv)]
  rfl

theorem encode_load {k : 𝒱 → G} (hk : ∀ v ∈ roots L r, k v = 1) :
    encode r (loadGauge r k) = gaugeAct (Λ := squareTorus L) k 1 := by
  rw [encode, key_load hk, residual_load]

theorem allowed_iff (hi : Function.Injective (encode (G := G) (L := L) r)) (x : ℰ → G) :
    Pinned.Allows (squareTorus L) (roots L r) (encode r x) ↔ residual r x = 1 := by
  constructor
  · rintro ⟨k, hk, h⟩
    rw [← hi ((encode_load hk).trans h), residual_load]
  intro h
  exact ⟨key r x, fun _ hv ↦ ite_eq_left hv, by rw [encode, h]⟩

theorem clear_iff (x : ℰ → G) :
    residual r x = 1 ↔ ∀ e : ℰ, e ∈ forest L r ∨ x e = 1 := by
  constructor
  · intro h e
    by_cases he : e ∈ forest L r
    · exact .inl he
    exact .inr ((ite_eq_right he).symm.trans (congrFun h e))
  intro h
  funext e
  rcases h e with he | he
  · exact ite_eq_left he
  simp [residual, he]

end LGT.QuantumDouble.Forest

end
