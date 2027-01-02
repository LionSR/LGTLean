/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.DoubleEncoder
import LGTLean.Net.RegisterStates

/-!
# Preparation of all finite-group quantum-double ground states

There is a single product state on the spectators. Prepare the two-register
input in one block gate and then use the common encoder. The total depth is
linear in the number of tiles across the torus and the gate count quadratic.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit
open LGT.QuantumDouble.TreeRegisters.Seam
open ManyBody.Registers

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

/-- The two corner links have the same base point. -/
def controls (L : ℕ) : Finset (TorusLink L L) := {corner L false, corner L true}

omit [NeZero L] in
theorem mem_controls {e : ℰ} : e ∈ controls L ↔ e = corner L e.2 := by
  rcases e with ⟨v, b⟩
  cases b <;> simp [controls, corner]

theorem controls_small (L t : ℕ) [NeZero L] : Small (linkGeometry L) t (controls L) := by
  intro x hx y hy
  rw [mem_controls.1 hx, mem_controls.1 hy]
  change torusDist ((-1, -1) : ZMod L × ZMod L) (-1, -1) ≤ t
  simp [torusDist, cycleDist_self]

theorem controls_nonempty (L : ℕ) : (controls L).Nonempty := ⟨corner L false, mem_insert_self ..⟩

variable {G : Type} [Group G]

open scoped Classical in
/-- The common spectator product state, with the identity values on all remaining
nontree links. Uniform tree factors have not yet been normalized. -/
def spectators (e : ℰ) (x : G) : ℂ :=
  if e ∈ squareTorusTreeLinks then 1 else if x = 1 then 1 else 0

omit [Group G] in
theorem mem_controls_range {p : ℰ → G → ℂ} {w : (ℰ → G) → ℂ} (f : G × G → ℂ)
    (h : ∀ y, w y = f (y (corner L false), y (corner L true)) * ∏ e ∈ (controls L)ᶜ, p e (y e)) :
    w ∈ LinearMap.range (attach (X := fun _ ↦ G) (controls L) p) := by
  refine ⟨fun u ↦ f (u ⟨corner L false, mem_insert_self ..⟩,
    u ⟨corner L true, mem_insert_of_mem (mem_singleton_self _)⟩), ?_⟩
  exact funext fun y ↦ (h y).symm

theorem ready_iff (y : ℰ → G) :
    background y = pins L (pair y) ↔
      ∀ e ∈ (controls L)ᶜ, e ∉ squareTorusTreeLinks → y e = 1 := by
  constructor
  · intro h e he hn
    have h' := congrFun h e
    rwa [background, ite_eq_right hn, pins, ite_eq_right (mt mem_controls.2 (mem_compl.1 he))] at h'
  · intro h
    funext e
    by_cases he : e ∈ controls L
    · rw [mem_controls.1 he, background, ite_eq_right (corner_not_tree _)]
      cases e.2 <;> simp [pins, pair, corner]
    · rw [pins, ite_eq_right (mt mem_controls.2 he), background]
      split
      · rfl
      · exact h _ (mem_compl.2 he) ‹_›

variable [DecidableEq G]

theorem spectator_prod (y : ℰ → G) :
    ∏ e ∈ (controls L)ᶜ, spectators e (y e) =
      if background y = pins L (pair y) then (1 : ℂ) else 0 := by
  classical
  split
  · rename_i h
    refine prod_eq_one fun e he ↦ ?_
    by_cases hn : e ∈ squareTorusTreeLinks
    · simp [spectators, hn]
    · simp [spectators, (ready_iff y).1 h e he hn]
  · rename_i h
    rw [ready_iff] at h
    push Not at h
    obtain ⟨e, he, hn, hx⟩ := h
    exact prod_eq_zero he (by simp [spectators, hn, hx])

variable [Fintype G]

omit [Fintype G] in
theorem cornerWave_mem (f : G × G → ℂ) :
    cornerWave L f ∈ LinearMap.range
      (attach (X := fun _ ↦ G) (controls L) spectators) := by
  refine mem_controls_range f fun y ↦ ?_
  rw [spectator_prod, cornerWave]
  split <;> simp [pair]

/-- **Exact state preparation from product inputs.** One extra gate at the corner
suffices for an arbitrary superposition. No measurement or extra register is used. -/
theorem prepare_ground {r t : ℕ} (hr : 0 < r) (ht : 2 * r + 2 ≤ t)
    {ψ : PureState ℂ G 𝒱 ℰ}
    (hψ : ψ ∈ quantumDoubleGroundSpace ℂ G (squareTorus L) (squareTorusPlaquettes L)) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ 4 * chunks L r + 1 ∧ c.gateCount ≤ 2 * chunks L r ^ 2 + 3 * chunks L r + 1 ∧
        ∃ p : ℰ → G → ℂ, amplitudes ψ = c.op *ᵥ fun x ↦ ∏ i, p i (x i) := by
  obtain ⟨c, hd, hg, hc⟩ := exists_decoder L G hr ht
  obtain ⟨f, _, he⟩ := (decode_ground hc c.op_mem_unitaryGroup ψ).1 hψ
  obtain ⟨b, -, bd, bg, p, hp⟩ := prepare (hasBlocks _ _) (controls_small L t)
    (controls_nonempty L) (cornerWave_mem f)
  refine ⟨b.comp c.adjoint, by rw [depth_comp, depth_adjoint]; omega,
    by rw [gateCount_comp, gateCount_adjoint]; omega, p, ?_⟩
  rw [op_comp, op_adjoint, ← mulVec_mulVec, ← hp, ← he, mulVec_mulVec,
    show c.opᴴ * c.op = 1 from c.op_mem_unitaryGroup.1, one_mulVec]

end LGT.QuantumDouble.TreeRegisters

end
