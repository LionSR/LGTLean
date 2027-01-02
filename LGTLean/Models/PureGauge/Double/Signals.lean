/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.CornerConstraint
import LGTLean.Net.Crossing.Elimination

/-!
# Many independent gauge transformations that are detected from one side of a cut

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. At each vertex `v` there are three positions `s : LGT.SquareTorus.Bend` of a
corner, a pair `s.links v` of a horizontal and a vertical link that meet at `v`, of which at most
one ends there. Both are sides of the plaquette at `s.base v`.

Let `D` be a set of links and `I` a finite index set, and choose for every vertex `v` and index `i`
a position `b (v, i)` of a corner at `v`. Let `S` be a set of pairs `(v, i)` such that exactly one
link of the corner `b (v, i)` at `v` lies in `D`. For `L > 1` there is a set `T` of vertices with

    |S| ≤ 4 |I| |T|

with the following property: let `t` and `u` be functions `T → G`, extended by `1` to gauge
transformations of the torus, and take the gauge transforms of a configuration `x` by both on `D`
and the same values `c` outside `D`. If both configurations are flat, then `t = u`.

By `LGT.QuantumDouble.corner_force` each split corner determines the gauge at its vertex from the
gauges at three other vertices. The vertices of `T` are chosen one after the other
(`ManyBody.Crossing.triangular`), and each choice excludes at most `4 |I|` elements of `S`, since a
plaquette has four vertices.

## Main definitions

* `LGT.QuantumDouble.signal`: a function on `T` as a gauge transformation.

## Main results

* `LGT.QuantumDouble.exists_signals`.
-/

open Finset ManyBody LGT.GroupElement LGT.SquareTorus

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} {G : Type*} [Group G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
variable {k l : ZMod L × ZMod L → G} {x : (ZMod L × ZMod L) × Bool → G}

variable {I : Type*} [Fintype I] {S : Finset ((ZMod L × ZMod L) × I)}

/-- The gauge transformation with the values `t` on `T` and `1` at all other vertices. -/
def signal (T : Finset 𝒱) (t : T → G) : 𝒱 → G :=
  fun v ↦ if h : v ∈ T then t ⟨v, h⟩ else 1

variable (G) in
/-- Let `L > 1`, and let `S` be a set of pairs `(v, i)` for which the set `D` contains exactly
one link of the corner `b (v, i)` at `v`. Then there is a set `T` of vertices with
`|S| ≤ 4 |I| |T|` such that a gauge transformation supported on `T` is determined by `x` and
`c` if applying it to `x` on `D` and keeping the values `c` outside `D` gives a flat
configuration. -/
theorem exists_signals [Fact (1 < L)] (b : 𝒱 × I → Bend)
    (hS : ∀ i ∈ S, ¬ (((b i).links i.1).1 ∈ D ↔ ((b i).links i.1).2 ∈ D)) :
    ∃ T : Finset 𝒱, S.card ≤ 4 * Fintype.card I * T.card ∧
      ∀ (x : ℰ → G) (c : ComplConfig 𝕏 D) (t u : T → G),
        IsFlat (squareTorusPlaquettes L) (hybrid D x c (signal T t)) →
        IsFlat (squareTorusPlaquettes L) (hybrid D x c (signal T u)) → t = u := by
  obtain ⟨T, -, ht, hp⟩ := ManyBody.Crossing.triangular S
    (fun i ↦ block ((b i).base i.1)) (fun _ ↦ block_corner _ _) (fun _ ↦ block_card _)
  refine ⟨T, ht, fun x c t u h1 h2 ↦ ?_⟩
  have he : ∀ v, signal T t v = signal T u v :=
    hp (fun v ↦ signal T t v = signal T u v) (fun v hv ↦ by simp [signal, hv])
      (fun i hi ↦ corner_force (b i) i.1 (hS i hi) h1 h2)
  funext v
  simpa only [signal, dite_eq_left v.property] using he v

end LGT.QuantumDouble

end
