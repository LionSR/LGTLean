/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Chains

/-!
# The rows and columns of the forest as lines

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

The horizontal links of the forest form one line in each row of each rectangle, which ends in the
last column of the rectangle. The vertical links form one line in the last column of each rectangle,
which ends at the root. The vertices of a line are numbered backwards from its end. Both families
satisfy the conditions `LGT.QuantumDouble.Forest.Lines` under which the circuits for differences
along chains can be used.

## Main results

* `LGT.QuantumDouble.Forest.rows`: the horizontal links.
* `LGT.QuantumDouble.Forest.spines`: the vertical links.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝕀" => Fin (chunks L r)

/-- For `r ≥ 1` the horizontal forest links form lines indexed by an interval `i` of the first
coordinate and a row `y`, with the vertex `u` steps before the end of the interval at the position
`u`. -/
theorem rows (hr : 0 < r) :
    Lines r false (fun (i : 𝕀 × ZMod L) u ↦ (point L r i.1 u, i.2))
      (fun i ↦ steps L r i.1) := by
  constructor
  · exact fun _ ↦ min_le_left ..
  · intro i j u v hu hv he
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    obtain ⟨hi, he'⟩ := point_inj hr hu hv hx
    exact ⟨Prod.ext hi hy, he'⟩
  · rintro ⟨i, y⟩ j hj
    have hx : ¬ tip r (point L r i (j + 1)) := (tip_point hr hj).not.2 (Nat.succ_ne_zero _)
    have he := horizontal (y := y) |>.2 hx
    simp [reg, dirs, hx, he, next_point hj]
  rintro ⟨⟨x, y⟩, b⟩ he
  obtain ⟨he, rfl⟩ := mem_filter.1 he
  obtain ⟨i, j, hj, hx⟩ := cover_interior hr (horizontal.1 he)
  exact ⟨(i, y), j, hj, by simp [hx, reg, horizontal.1 he]⟩

/-- For `r ≥ 1` the vertical forest links form lines indexed by the rectangles, in the last
column of each rectangle, with the vertex `u` steps below the root at the position `u`. -/
theorem spines (hr : 0 < r) :
    Lines r true (fun (i : 𝕀 × 𝕀) u ↦ (point L r i.1 0, point L r i.2 u))
      (fun i ↦ steps L r i.2) := by
  constructor
  · exact fun _ ↦ min_le_left ..
  · intro i j u v hu hv he
    obtain ⟨hx, hy⟩ := Prod.mk.inj he
    obtain ⟨hi, he'⟩ := point_inj hr hu hv hy
    exact ⟨Prod.ext (point_inj hr (Nat.zero_le _) (Nat.zero_le _) hx).1 hi, he'⟩
  · rintro ⟨i, j⟩ u hu
    have hx : tip r (point L r i 0) := (tip_point hr (Nat.zero_le _)).2 rfl
    have hy : ¬ tip r (point L r j (u + 1)) := (tip_point hr hu).not.2 (Nat.succ_ne_zero _)
    have he := vertical.2 ⟨hx, hy⟩
    simp [reg, dirs, hx, he, next_point hu]
  rintro ⟨⟨x, y⟩, b⟩ he
  obtain ⟨he, rfl⟩ := mem_filter.1 he
  obtain ⟨hx, hy⟩ := vertical.1 he
  obtain ⟨j, u, hu, hj⟩ := cover_interior hr hy
  have hi : point L r (bucket r x) 0 = x := hx.symm
  exact ⟨(bucket r x, j), u, hu, by simp [hi, hj, reg, hx]⟩

end LGT.QuantumDouble.Forest

end
