/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Puncture

/-!
# Coordinates on the punctured torus from a primal spanning tree

The inverse is the backwards tree sweep followed by linkwise gauge
action. It is defined for all input pairs and arbitrary groups.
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

/-- Start from the pair of seams and solve the tree equations. -/
def sew (D : Finset ℰ) (w : List (ℰ × Bool)) (z : RegionConfig 𝕏 D × G × G) : ℰ → G :=
  let y := windingConfig (L := L) z.2.1 z.2.2
  gaugeAct (Λ := squareTorus L)
    ((squareTorus L).walk y ((cutEquiv 𝕏 D).symm (z.1, 1)) w) y

omit [NeZero L] in
theorem sew_flat (w : List (ℰ × Bool)) (z : 𝒜 × G × G) :
    FlatAway (-1, -1) (sew D w z) :=
  (winding_puncture z.2).gauge _

theorem sew_fst (hw : (squareTorus L).Peels D (univ.erase (0, 0)) w) (z : 𝒜 × G × G) :
    (cutEquiv 𝕏 D (sew D w z)).1 = z.1 := by
  funext e
  change sew D w z e.val = _
  unfold sew gaugeAct
  dsimp only
  rw [hw.walk_solves _ _ _ e.property, cutEquiv_symm_apply_mem _ _ e.property]

theorem winding_sew (hw : (squareTorus L).Peels D (univ.erase (0, 0)) w) (z : 𝒜 × G × G) :
    winding (sew D w z) = z.2 := by
  unfold sew
  dsimp only
  rw [winding_gaugeAct, hw.walk_outside _ _ (notMem_erase _ _), winding_windingConfig]
  simp

/-- Tree labels and two unrestricted windings are independent coordinates. -/
def treeEquiv (h : (squareTorus L).ForestOn D) (hc : D.card + 1 = L ^ 2)
    (hw : (squareTorus L).Peels D (univ.erase (0, 0)) w) : 𝒫 ≃ 𝒜 × G × G where
  toFun x := ((cutEquiv 𝕏 D x.val).1, winding x.val)
  invFun z := ⟨sew D w z, sew_flat w z⟩
  right_inv _ := Prod.ext (sew_fst hw _) (winding_sew hw _)
  left_inv x := Subtype.ext ((sew_flat w _).eq_of_winding x.property h hc
    (cutEquiv_fst_eq_iff.1 (sew_fst hw _)) (winding_sew hw _))

end LGT.QuantumDouble
