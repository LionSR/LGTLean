/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Puncture

/-!
# The values on a spanning tree and the windings as coordinates

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Let `G` be an arbitrary group. For a configuration `x` the windings `winding x` are
the products along the row `y = 0` and along the column `x = 0`, and `windingConfig a b` has the
value `a` on the horizontal links that end in the column `0`, `b` on the vertical links that end in
the row `0`, and `1` elsewhere.

Let `D` be a spanning tree of the torus, and `w` a list that removes its links leaf by leaf, with
all vertices except the origin as leaves (`LGT.Lattice.Peels`). Then

    x ↦ (x restricted to D, winding x)

is a bijection from the configurations that are flat at all plaquettes except `(-1, -1)` to
`(D → G) × G × G`. For the inverse, start from `windingConfig a b` and apply the gauge
transformation, equal to `1` at the origin, that gives the links of `D` the prescribed values. This
transformation is found vertex by vertex along `w` in reverse order (`LGT.Lattice.walk`).

## Main definitions

* `LGT.QuantumDouble.sew`: the inverse map.
* `LGT.QuantumDouble.treeEquiv`: the bijection.

## Main results

* `LGT.QuantumDouble.sew_flat`, `LGT.QuantumDouble.sew_fst`, `LGT.QuantumDouble.winding_sew`: the
  configuration `sew D w (a, i)` is flat away from `(-1, -1)`, has the values `a` on `D` and the
  windings `i`.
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

/-- The gauge transform of `windingConfig z.2.1 z.2.2` with the values `z.1` on the links of
`D`, where `w` is a list that removes the links of `D` leaf by leaf. -/
def sew (D : Finset ℰ) (w : List (ℰ × Bool)) (z : RegionConfig 𝕏 D × G × G) : ℰ → G :=
  let y := windingConfig (L := L) z.2.1 z.2.2
  gaugeAct (Λ := squareTorus L)
    ((squareTorus L).walk y ((cutEquiv 𝕏 D).symm (z.1, 1)) w) y

omit [NeZero L] in
/-- The configuration `sew D w z` is flat at all plaquettes except possibly `(-1, -1)`. -/
theorem sew_flat (w : List (ℰ × Bool)) (z : 𝒜 × G × G) :
    FlatAway (-1, -1) (sew D w z) :=
  (winding_puncture z.2).gauge _

/-- If `w` removes the links of `D` one after another and reaches every vertex other than the base
point (`Peels`), then the configuration `sew D w z` has the values `z.1` on `D`. -/
theorem sew_fst (hw : (squareTorus L).Peels D (univ.erase (0, 0)) w) (z : 𝒜 × G × G) :
    (cutEquiv 𝕏 D (sew D w z)).1 = z.1 := by
  funext e
  change sew D w z e.val = _
  unfold sew gaugeAct
  dsimp only
  rw [hw.walk_solves _ _ _ e.property, cutEquiv_symm_apply_mem _ _ e.property]

/-- If `w` is such an order for `D` (`Peels`), then `sew D w z` has the windings `z.2`. -/
theorem winding_sew (hw : (squareTorus L).Peels D (univ.erase (0, 0)) w) (z : 𝒜 × G × G) :
    winding (sew D w z) = z.2 := by
  unfold sew
  dsimp only
  rw [winding_gaugeAct, hw.walk_outside _ _ (notMem_erase _ _), winding_windingConfig]
  simp

/-- The values on a spanning tree `D` and the windings, as a bijection from the configurations
that are flat at all plaquettes except `(-1, -1)` to `(D → G) × G × G`. -/
def treeEquiv (h : (squareTorus L).ForestOn D) (hc : D.card + 1 = L ^ 2)
    (hw : (squareTorus L).Peels D (univ.erase (0, 0)) w) : 𝒫 ≃ 𝒜 × G × G where
  toFun x := ((cutEquiv 𝕏 D x.val).1, winding x.val)
  invFun z := ⟨sew D w z, sew_flat w z⟩
  right_inv _ := Prod.ext (sew_fst hw _) (winding_sew hw _)
  left_inv x := Subtype.ext ((sew_flat w _).eq_of_winding x.property h hc
    (cutEquiv_fst_eq_iff.1 (sew_fst hw _)) (winding_sew hw _))

end LGT.QuantumDouble
