/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.DualLeaf
import LGTLean.Models.PureGauge.Double.FaceStep

/-!
# An inverse to restriction away from a dual spanning tree

The corner can carry a defect. The complement therefore admits all
possible values, even when the group is nonabelian.
-/

open Finset ManyBody LGT.GroupElement

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝒜" => RegionConfig 𝕏 D
local notation "𝒞" => ComplConfig 𝕏 D
local notation "𝒫" => {x : ℰ → G // FlatAway (-1, -1) x}

variable {w : List (((ZMod L × ZMod L) × Bool) × Bool)}

/-- Recover all links by a forward traversal of the dual schedule. -/
def fromOutside (D : Finset ℰ) (w : List (ℰ × Bool)) (c : ComplConfig 𝕏 D) : ℰ → G :=
  fill w ((cutEquiv 𝕏 D).symm (1, c))

theorem fromOutside_flat (hw : (squareDual L).Peels D (univ.erase (-1, -1)) w)
    (c : 𝒞) : FlatAway (-1, -1) (fromOutside D w c) :=
  fun _ hv ↦ fill_solves hw _ _ (mem_erase.2 ⟨hv, mem_univ _⟩)

theorem fromOutside_snd (hw : (squareDual L).Peels D (univ.erase (-1, -1)) w)
    (c : 𝒞) : (cutEquiv 𝕏 D (fromOutside D w c)).2 = c := by
  funext e
  change fill w _ e.val = _
  rw [fill_outside hw _ e.property, cutEquiv_symm_apply_not_mem _ _ e.property]

/-- One independent group element per surviving link. -/
def outsideEquiv (h : (squareDual L).ForestOn D)
    (hw : (squareDual L).Peels D (univ.erase (-1, -1)) w) : 𝒫 ≃ 𝒞 where
  toFun x := (cutEquiv 𝕏 D x.val).2
  invFun c := ⟨fromOutside D w c, fromOutside_flat hw c⟩
  right_inv := fromOutside_snd hw
  left_inv x := Subtype.ext ((fromOutside_flat hw _).unique x.property h
    (cutEquiv_snd_eq_iff.1 (fromOutside_snd hw _)))

end LGT.QuantumDouble
