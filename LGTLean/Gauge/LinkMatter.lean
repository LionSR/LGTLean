/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import LGTLean.Gauge.Matter

/-!
# Matter with the states of a link

A row of the link variable transforms under right translations as a creation multiplet,
`U_{ia} ↦ Σ_b U_{ib} D(g)_{ba}`, and a column of its inverse as an annihilation multiplet. Every
gauge link therefore gives a matter site with the same states, on which the gauge group acts by
the right translations of the link. For the link of integer flux of `U(1)` it is a matter site
whose charge takes every integer value.

The transformation law of the multiplets is that of arXiv:1409.3085v2, lines 148–153, and that of
the link variable line 362 there.

## Main definitions

* `LGT.GaugeLink.toMatter` — the matter site of a gauge link and a row of the link variable.
-/

open Matrix

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A]

/-- **The matter site of a gauge link**: the gauge group acts by the right translations, the
creation multiplet is the row `i` of the link variable and the annihilation multiplet the column
`i` of the reverse link variable. -/
def GaugeLink.toMatter (ℓ : GaugeLink D A) (i : n) : Matter D A where
  charge := ℓ.right
  ψ a := ℓ.Urev a i
  ψdag a := ℓ.U i a
  charge_ψdag g := by
    ext a
    exact congrFun (congrFun (ℓ.right_U g) i) a
  charge_ψ g := by
    ext a
    exact congrFun (congrFun (ℓ.right_Urev g) a) i

@[simp]
theorem GaugeLink.toMatter_charge (ℓ : GaugeLink D A) (i : n) :
    (ℓ.toMatter i).charge = ℓ.right :=
  rfl

end LGT
