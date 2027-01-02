/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.DualLeaf
import LGTLean.Models.PureGauge.Double.FaceStep

/-!
# The values outside a spanning tree of the dual lattice as coordinates

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The dual lattice `LGT.squareDual L` has the plaquettes as vertices and the same
links, where a link joins the two plaquettes on its sides.

Let `D` be a forest of the dual lattice, and `w` a list that removes its links leaf by leaf, with
all plaquettes except `(-1, -1)` as leaves (`Peels`, see `LGT.QuantumDouble.fill`). Then restriction
to the links outside `D` is a bijection

    {configurations flat at all plaquettes except (-1, -1)}  ≃  (links outside D → G)

for every group `G`. The inverse starts from the given values outside `D` and `1` on `D`, and then
computes the values on `D` by solving one flatness equation for each link. As the plaquette
`(-1, -1)` may have nontrivial holonomy, every choice of values outside `D` occurs.

## Main definitions

* `LGT.QuantumDouble.fromOutside`: the configuration with given values outside `D`.
* `LGT.QuantumDouble.outsideEquiv`: the bijection.

## Main results

* `LGT.QuantumDouble.fromOutside_flat`, `LGT.QuantumDouble.fromOutside_snd`: the configuration is
  flat away from `(-1, -1)` and has the given values.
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

/-- The configuration obtained from the values `c` outside `D` by solving the flatness equations
for the links of `D` in the order of the list `w`. -/
def fromOutside (D : Finset ℰ) (w : List (ℰ × Bool)) (c : ComplConfig 𝕏 D) : ℰ → G :=
  fill w ((cutEquiv 𝕏 D).symm (1, c))

/-- The configuration `fromOutside D w c` is flat at all plaquettes except `(-1, -1)`. -/
theorem fromOutside_flat (hw : (squareDual L).Peels D (univ.erase (-1, -1)) w)
    (c : 𝒞) : FlatAway (-1, -1) (fromOutside D w c) :=
  fun _ hv ↦ fill_solves hw _ _ (mem_erase.2 ⟨hv, mem_univ _⟩)

/-- The configuration `fromOutside D w c` has the values `c` outside `D`. -/
theorem fromOutside_snd (hw : (squareDual L).Peels D (univ.erase (-1, -1)) w)
    (c : 𝒞) : (cutEquiv 𝕏 D (fromOutside D w c)).2 = c := by
  funext e
  change fill w _ e.val = _
  rw [fill_outside hw _ e.property, cutEquiv_symm_apply_not_mem _ _ e.property]

/-- Restriction to the links outside `D`, as a bijection from the configurations that are flat
at all plaquettes except `(-1, -1)` to all configurations of the links outside `D`. -/
def outsideEquiv (h : (squareDual L).ForestOn D)
    (hw : (squareDual L).Peels D (univ.erase (-1, -1)) w) : 𝒫 ≃ 𝒞 where
  toFun x := (cutEquiv 𝕏 D x.val).2
  invFun c := ⟨fromOutside D w c, fromOutside_flat hw c⟩
  right_inv := fromOutside_snd hw
  left_inv x := Subtype.ext ((fromOutside_flat hw _).unique x.property h
    (cutEquiv_snd_eq_iff.1 (fromOutside_snd hw _)))

end LGT.QuantumDouble
