/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Bell
import LGTLean.Net.UniformMarginal.BellSupport
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# Recovery of the ground states after the loss of a tree of links

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Let `D` be a set of `L² - 1` links that is a spanning tree of the torus and of its dual lattice,
given with the lists of `LGT.QuantumDouble.Reader`. There is a quantum channel `R` from the matrices
on the links outside `D` to the matrices on all links such that

    R (Tr_D |x⟩⟨y|) = |x⟩⟨y|   for all ground states x and y,

and such that `R`, with the identity on a reference system, recovers every Hermitian matrix on the
reference and the links whose columns belong to the ground space for each value of the reference.

The bijection `readout` relabels the basis vectors outside `D` by a configuration on a copy of `D`
and two group elements. In these labels a ground state is a maximally entangled state between `D`
and its copy, times a state of the two group elements (`LGT.QuantumDouble.Reader.form`). The channel
discards the copy and adds a new maximally entangled pair.

## Main definitions

* `LGT.QuantumDouble.Reader.recovery`: the channel.

## Main results

* `LGT.QuantumDouble.Reader.channel`, `LGT.QuantumDouble.Reader.erase_transition`,
  `LGT.QuantumDouble.Reader.erase_reference`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.QuantumDouble.TreeRegisters

noncomputable section

namespace LGT.QuantumDouble.Reader

variable {L : ℕ} [NeZero L] {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝒜" => RegionConfig 𝕏 D
local notation "𝒞" => ComplConfig 𝕏 D

variable [DecidableEq G] (r : Reader D)
  {u v : (((ZMod L × ZMod L) × Bool) → G) → ℂ}

variable [Fintype G]

local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

/-- The recovery map: relabel the basis vectors outside `D` by `readout`, discard the copy of
`D`, add a maximally entangled pair of `D` and its copy, and undo the relabeling. It is
defined on all matrices on the links outside `D`. -/
def recovery : Matrix 𝒞 𝒞 ℂ →ₗ[ℂ] Matrix (ℰ → G) (ℰ → G) ℂ :=
  BellCut.recover (cutEquiv 𝕏 D) r.readout

/-- The recovery map is a quantum channel. -/
theorem channel : IsChannel (r.recovery (G := G)) :=
  BellCut.recover_channel _ _

/-- For ground states `x` and `y` the recovery map applied to the partial trace of `|x⟩⟨y|` over the
links of `D` gives `|x⟩⟨y|`. -/
theorem erase_transition {x y : 𝓚} (hx : x ∈ 𝓦) (hy : y ∈ 𝓦) :
    r.recovery (BellCut.discard (cutEquiv 𝕏 D) (vecMulVec x.ofLp (star y.ofLp))) =
      vecMulVec x.ofLp (star y.ofLp) :=
  (r.form (mem_doubleCode.1 hx)).recover_transition (r.form (mem_doubleCode.1 hy))

/-- **Recovery with a reference system.** Let `X` be a Hermitian matrix on a reference system
times the links, whose columns belong to the ground space for each value of the reference.
The recovery map, with the identity on the reference, applied to the partial trace of `X`
over the links of `D` gives `X`. -/
theorem erase_reference {R : Type*}
    (X : Matrix (R × (ℰ → G)) (R × (ℰ → G)) ℂ) (hh : X.IsHermitian)
    (hs : ∀ a y, WithLp.toLp 2 (fun x ↦ X (a, x) y) ∈ 𝓦) :
    idTensorMap r.recovery (idTensorMap (BellCut.discard (cutEquiv 𝕏 D)) X) = X :=
  BellCut.recover_columns _ _ X hh
    (fun a y ↦ ⟨_, r.form (mem_doubleCode.1 (hs a y))⟩)

end LGT.QuantumDouble.Reader

end
