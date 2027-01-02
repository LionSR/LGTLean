/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.TwoForests
import LGTLean.Models.PureGauge.Double.Filling
import LGTLean.Models.PureGauge.Double.Sewing

/-!
# Reading the values on a tree and the windings from the other links

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The dual lattice has the plaquettes as vertices and the same links. Let `D` be a
set of `L² - 1` links that is a spanning tree of the torus and also of the dual lattice
(`LGT.SquareTorus.TreeCut D`), and `G` an arbitrary group.

Consider the configurations that are flat at all plaquettes except possibly `(-1, -1)`. They are
determined by their values outside `D`, which are arbitrary (`LGT.QuantumDouble.outsideEquiv`), and
also by the values on `D` together with the windings, the products along the row `y = 0` and the
column `x = 0`, which are also arbitrary (`LGT.QuantumDouble.treeEquiv`). Composing the two
bijections gives

    readout : (links outside D → G)  ≃  (D → G) × G × G .

Thus the links outside `D` contain a copy of the values on `D` and the two windings, and `readout`
computes them without access to `D`.

The structure `Reader D` contains, besides the property of `D`, two lists that remove the links of
`D` leaf by leaf, in the torus and in the dual lattice. They are used to compute `readout` and its
inverse, and depend on `D` only.

## Main results

* `LGT.QuantumDouble.reader_exists`: such lists exist for every `D` as above.
* `LGT.QuantumDouble.Reader.readout_flat`: on a flat configuration `readout` gives the values on `D`
  and the windings.
* `LGT.QuantumDouble.Reader.diagonal_iff`: `(a, readout.symm (b, i))` is flat away from `(-1, -1)`
  if and only if `a = b`.
-/

open Finset ManyBody LGT.GroupElement LGT.SquareTorus

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝒜" => RegionConfig 𝕏 D
local notation "𝒞" => ComplConfig 𝕏 D
local notation "𝒫" => {x : ℰ → G // FlatAway (-1, -1) x}

/-- A set `D` of links that is a spanning tree of the torus and of its dual lattice, with an
order of its links for each of the two trees in which they can be removed leaf by leaf. -/
structure Reader (D : Finset ℰ) where
  /-- The set `D` is a spanning tree of the torus and of the dual lattice. -/
  cut : TreeCut D
  /-- The order of the links for the torus, each with the end that is a leaf. -/
  primal : List (ℰ × Bool)
  /-- The order of the links for the dual lattice, each with the plaquette that is a leaf. -/
  dual : List (ℰ × Bool)
  /-- The list `primal` removes the links of `D`, and the leaves are all vertices except the
  origin. -/
  hp : (squareTorus L).Peels D (univ.erase (0, 0)) primal
  /-- The list `dual` removes the links of `D`, and the leaves are all plaquettes except
  `(-1, -1)`. -/
  hd : (squareDual L).Peels D (univ.erase (-1, -1)) dual

/-- For every common spanning tree of the torus and its dual lattice there are two lists as in
`Reader`. -/
theorem reader_exists (h : TreeCut D) : Nonempty (Reader D) := by
  obtain ⟨p, hp⟩ := h.1.1.spanning_schedule h.card_vertices (0, 0)
  obtain ⟨d, hd⟩ := h.1.2.spanning_schedule h.card_vertices (-1, -1)
  exact ⟨⟨h, p, d, hp, hd⟩⟩

namespace Reader

variable (r : Reader D)

/-- Both lists have `L² - 1` entries. -/
theorem lengths : r.primal.length = L ^ 2 - 1 ∧ r.dual.length = L ^ 2 - 1 :=
  ⟨r.hp.length.trans r.cut.size, r.hd.length.trans r.cut.size⟩

/-- The bijection from the configurations outside `D` to the pairs of a configuration on `D` and two
group elements, through the configurations that are flat at all plaquettes except `(-1, -1)`. -/
def readout : 𝒞 ≃ 𝒜 × G × G :=
  (outsideEquiv r.cut.1.2 r.hd).symm.trans (treeEquiv r.cut.1.1 r.cut.2 r.hp)

/-- The bijection `readout` completes `c` to a configuration that is flat away from `(-1, -1)`, and
returns its values on `D` and its windings. -/
theorem readout_apply (c : 𝒞) :
    r.readout c = ((cutEquiv 𝕏 D (fromOutside D r.dual c)).1,
      winding (fromOutside D r.dual c)) := rfl

/-- The inverse of `readout` returns the values outside `D` of the configuration `sew` with
given values on `D` and given windings. -/
theorem readout_symm (z : 𝒜 × G × G) :
    r.readout.symm z = (cutEquiv 𝕏 D (sew D r.primal z)).2 := rfl

/-- For a configuration `x` that is flat away from `(-1, -1)`, `readout` applied to the values
of `x` outside `D` gives the values of `x` on `D` and the windings of `x`. -/
theorem readout_flat {x : ℰ → G} (hx : FlatAway (-1, -1) x) :
    r.readout (cutEquiv 𝕏 D x).2 = ((cutEquiv 𝕏 D x).1, winding x) := by
  change r.readout (outsideEquiv r.cut.1.2 r.hd ⟨x, hx⟩) = _
  rw [readout, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The configuration with the values `a` on `D` and `readout.symm (a, i)` outside `D` is the
one with windings `i` constructed by `sew`. -/
theorem diagonal (a : 𝒜) (i : G × G) :
    (cutEquiv 𝕏 D).symm (a, r.readout.symm (a, i)) = sew D r.primal (a, i) := by
  apply (cutEquiv 𝕏 D).injective
  rw [Equiv.apply_symm_apply]
  exact Prod.ext (sew_fst r.hp (a, i)).symm rfl

/-- The configuration with the values `a` on `D` and `readout.symm (b, i)` outside `D` is flat
away from `(-1, -1)` if and only if `a = b`. -/
theorem diagonal_iff (a b : 𝒜) (i : G × G) :
    FlatAway (-1, -1) ((cutEquiv 𝕏 D).symm (a, r.readout.symm (b, i))) ↔ a = b := by
  constructor
  · intro h
    have he := r.readout_flat h
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at he
    exact (Prod.mk.inj he).1.symm
  rintro rfl
  rw [r.diagonal]
  exact sew_flat r.primal (a, i)

end Reader

end LGT.QuantumDouble
