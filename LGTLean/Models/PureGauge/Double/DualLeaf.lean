/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquareDual
import LGTLean.Models.PureGauge.Double.GroundWave
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# A dual forest determines every missing link of a flat field

Flatness at a plaquette determines any one side from the other three.
Thus two distinct flat fields cannot differ on a dual forest. This
part needs neither commutativity nor finiteness of the group.
-/

open Finset LGT.GroupElement LGT.SquareDual

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type*} [Group G] {D : Finset ((ZMod L × ZMod L) × Bool)}
  {x y : (ZMod L × ZMod L) × Bool → G}

theorem FlatAway.gauge {o : 𝒱} (hx : FlatAway o x) (k : 𝒱 → G) :
    FlatAway o (gaugeAct (Λ := squareTorus L) k x) := by
  intro v hv
  rw [holonomy_gaugeAct, hx v hv, mul_one, mul_inv_cancel]

private theorem flat_at (v : 𝒱) (h : (squarePlaquette v).holonomy x = 1) :
    x (side v false false) * x (side v true true) =
      x (side v false true) * x (side v true false) :=
  plaquette_relation h

private theorem same_side (v : 𝒱) (hx : (squarePlaquette v).holonomy x = 1)
    (hy : (squarePlaquette v).holonomy y = 1) (s d : Bool)
    (h : ∀ s' d', ¬(s' = s ∧ d' = d) → x (side v s' d') = y (side v s' d')) :
    x (side v s d) = y (side v s d) := by
  have h1 := flat_at v hx
  have h2 := flat_at v hy
  cases s <;> cases d
  · rw [h true true (by decide), h true false (by decide), h false true (by decide)] at h1
    exact mul_right_cancel (h1.trans h2.symm)
  · rw [h true true (by decide), h true false (by decide), h false false (by decide)] at h1
    exact mul_right_cancel (h1.symm.trans h2)
  · rw [h true true (by decide), h false false (by decide), h false true (by decide)] at h1
    exact mul_left_cancel (h1.symm.trans h2)
  · rw [h false false (by decide), h true false (by decide), h false true (by decide)] at h1
    exact mul_left_cancel (h1.trans h2.symm)

theorem FlatAway.unique [NeZero L] {o : 𝒱} (hx : FlatAway o x) (hy : FlatAway o y)
    (hD : (squareDual L).ForestOn D) (h : ∀ e ∉ D, x e = y e) : x = y := by
  classical
  by_contra hn
  let S := D.filter fun e ↦ x e ≠ y e
  have hs (e) : e ∈ S ↔ x e ≠ y e := by
    rw [show S = D.filter _ from rfl, mem_filter]
    exact ⟨And.right, fun he ↦ ⟨Classical.byContradiction fun h' ↦ he (h _ h'), he⟩⟩
  obtain ⟨e, he⟩ := Function.ne_iff.1 hn
  obtain ⟨v, s, d, hv, h1, h2⟩ := exists_single_side o (hD.mono (filter_subset _ _))
    (show S.Nonempty from ⟨e, (hs _).2 he⟩)
  exact (hs _).1 h1 (same_side v (hx v hv) (hy v hv) s d fun s' d' h' ↦
    Classical.byContradiction fun h'' ↦ h' (h2 _ _ ((hs _).2 h'')))

theorem uniqueCompletion_of_forest [NeZero L] (hD : (squareDual L).ForestOn D) :
    UniqueCompletion (squareTorusPlaquettes L) G D := by
  intro x y hx hy h
  exact FlatAway.unique (o := (0, 0)) (fun v _ ↦ hx v) (fun v _ ↦ hy v) hD h

end LGT.QuantumDouble

end
