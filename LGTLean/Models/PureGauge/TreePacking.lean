/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TreeCircuit

/-!
# Tree gauge fixing as a reversible circuit

Setting: the `L × L` square torus with vertices `(x, y) ∈ (ℤ/L)²` and links `(x, y, false)` to
`(x + 1, y)` and `(x, y, true)` to `(x, y + 1)`, with an element of a group `G` on every link. Fix
the spanning tree `squareTorusTree L` with root at the origin. For a configuration `g` let
`k_g(v)` be the product of `g` along the tree path from the root to `v` (`treeGaugeOf`), and
`treeFix g = k_g · g` the gauge-transformed configuration, which is `1` on the tree.

The map `pack` sends `g` to the coordinates with `k_g(dst e)⁻¹` on the tree links `e` and
`(treeFix g)_e` on the others. It is the inverse of `unpack` from
`LGTLean/Models/PureGauge/TreeRegisters.lean`, for every group. For a finite group `G`, a quantum
circuit with one register `ℂ[G]` per link realizes the map `|g⟩ ↦ |pack g⟩` exactly, on all
configurations: no flatness and no gauge invariance is assumed. For tiles of width `r ≥ 1` its
depth is at most `3 n` and its number of gates at most `2 n² + n`, with `n = ⌈L/r⌉`; the gates act
on sets of links of diameter at most `t`, for any `t ≥ 2 r + 2`.

## Main definitions

* `LGT.QuantumDouble.TreeRegisters.pack`

## Main results

* `LGT.QuantumDouble.TreeRegisters.pack_unpack`, `LGT.QuantumDouble.TreeRegisters.unpack_pack`
* `LGT.QuantumDouble.TreeRegisters.exists_pack`
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type} [Group G]

/-- If a configuration equals `1` on the links of a spanning tree, then its tree gauge
transformation is trivial. The plaquettes need not be trivial. -/
theorem treeGaugeOf_eq_one {E V : Type*} {Λ : Lattice V E} (T : Λ.SpanningTree)
    {g : E → G} (hg : ∀ e ∈ T.links, g e = 1) : treeGaugeOf T g = 1 := by
  funext v
  rw [treeGaugeOf, Lattice.Path.holonomy_eq_lift_word]
  have h : Subgroup.closure (FreeGroup.of '' T.links) ≤ (FreeGroup.lift g).ker := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨e, he, rfl⟩
    simp [MonoidHom.mem_ker, hg e he]
  exact h (T.word_path_mem v)

/-- The tree gauge transformation of `unpack y` is the inverse of the gauge transformation stored
in `y`. -/
theorem treeGaugeOf_unpack (y : ℰ → G) :
    treeGaugeOf (squareTorusTree L) (unpack y) = (gauges y)⁻¹ := by
  have h : treeGaugeOf (squareTorusTree L) (background y) = 1 :=
    treeGaugeOf_eq_one _ fun e he ↦ ite_eq_left he
  funext v
  have h0 : gauges y (squareTorusTree L).root = 1 := ite_eq_left rfl
  have hv : ((squareTorusTree L).path v).holonomy (background y) = 1 := congrFun h v
  rw [treeGaugeOf, unpack, holonomy_gaugeAct, hv, h0, one_mul, one_mul]
  rfl

/-- The configuration `unpack y` in tree gauge is the configuration stored in `y` outside the
tree. -/
theorem treeFix_unpack (y : ℰ → G) :
    treeFix (squareTorusTree L) (unpack y) = background y := by
  rw [treeFix, treeGaugeOf_unpack, unpack, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]

open scoped Classical in
/-- The tree coordinates of a configuration `g`: on a tree link `e` the inverse of the product of
`g` along the tree path from the root to the end of `e`, and on the other links the configuration
in tree gauge. -/
def pack (g : ℰ → G) (e : ℰ) : G :=
  if e ∈ squareTorusTreeLinks then
    (treeGaugeOf (squareTorusTree L) g ((squareTorus L).dst e))⁻¹
  else treeFix (squareTorusTree L) g e

/-- `pack` is a left inverse of `unpack`. -/
theorem pack_unpack (y : ℰ → G) : pack (unpack y) = y := by
  funext e
  by_cases he : e ∈ squareTorusTreeLinks
  · rw [pack, ite_eq_left he, treeGaugeOf_unpack, Pi.inv_apply, inv_inv, gauges_dst _ he]
  · rw [pack, ite_eq_right he, treeFix_unpack, background, ite_eq_right he]

/-- The configuration in tree gauge stored in `pack g` is `treeFix g`. -/
theorem background_pack (g : ℰ → G) : background (pack g) = treeFix (squareTorusTree L) g := by
  funext e
  by_cases he : e ∈ squareTorusTreeLinks
  · rw [background, ite_eq_left he, treeFix_of_mem _ _ he]
  · rw [background, ite_eq_right he, pack, ite_eq_right he]

/-- The gauge transformation stored in `pack g` is the inverse of the tree gauge transformation of
`g`. -/
theorem gauges_pack (g : ℰ → G) : gauges (pack g) = (treeGaugeOf (squareTorusTree L) g)⁻¹ := by
  funext v
  by_cases hv : v = 0
  · have h : treeGaugeOf (squareTorusTree L) g 0 = 1 := by
      change (squareTorusTreePath (0, 0)).holonomy g = 1
      rw [holonomy_squareTorusTreePath]
      simp [treeGauge]
    rw [hv, gauges, ite_eq_left rfl, Pi.inv_apply, h, inv_one]
  · rw [gauges, ite_eq_right hv, pack, ite_eq_left (parent_mem hv), parent_dst, Pi.inv_apply]

/-- `pack` is a right inverse of `unpack`: every configuration is determined by its tree
coordinates. -/
theorem unpack_pack (g : ℰ → G) : unpack (pack g) = g := by
  rw [unpack, background_pack, gauges_pack, treeFix, gaugeAct_gaugeAct, inv_mul_cancel,
    gaugeAct_one]

variable (G L) [Fintype G] [DecidableEq G] {r t : ℕ}

/-- **Tree gauge fixing by a circuit.** For a finite group `G` and `r ≥ 1`, `t ≥ 2 r + 2` there is
a unitary circuit `c` with gates on sets of links of diameter at most `t`, of depth at most `3 n`
and with at most `2 n² + n` gates, `n = ⌈L/r⌉`, that maps every basis state `|g⟩` to `|pack g⟩`.
Its adjoint maps `|y⟩` to `|unpack y⟩`. -/
theorem exists_pack (hr : 0 < r) (ht : 2 * r + 2 ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ 3 * chunks L r ∧ c.gateCount ≤ 2 * chunks L r ^ 2 + chunks L r ∧
        Implements c.op pack ∧ Implements c.adjoint.op unpack := by
  obtain ⟨c, hd, hg, hc⟩ := exists_unpack L G hr ht
  refine ⟨c.adjoint, (depth_adjoint _).trans_le hd, (gateCount_adjoint _).trans_le hg, ?_, ?_⟩
  · rw [op_adjoint]
    exact hc.adjoint c.op_mem_unitaryGroup pack_unpack
  · rwa [op_adjoint, op_adjoint, conjTranspose_conjTranspose]

end LGT.QuantumDouble.TreeRegisters

end
