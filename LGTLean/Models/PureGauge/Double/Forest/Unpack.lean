/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Registers

/-!
# The coordinates of a configuration in which the forest carries gauges

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For `r ≥ 1` cut both coordinates into intervals of `r` points, the last one
possibly shorter. This gives `chunks L r ^ 2` rectangles, `chunks L r = (L - 1) / r + 1`, and the
last vertex of each in both directions is its root. The links of the forest lead to the right in
each rectangle, and upwards in its last column (`LGTLean.Models.PureGauge.Double.Forest.Registers`).
The bijection `encode r` reads the value on the forest link that leaves a vertex as the gauge at
this vertex, with `1` at the roots, and applies this gauge transformation to the configuration that
is `1` on the forest and keeps the other values.

The gauge transformation is done in two steps, `push r false` at the sources and `push r true` at
the targets of the links. On a forest link the first step is not needed: the register already
contains the gauge at the source. Each step changes the value on a link `e` using only `e` and the
forest link at one end of `e` (`deps`).

## Main definitions

* `LGT.QuantumDouble.Forest.key`, `LGT.QuantumDouble.Forest.residual`,
  `LGT.QuantumDouble.Forest.encode`: the gauges, the remaining values, and the gauge transformation.
* `LGT.QuantumDouble.Forest.push`, `LGT.QuantumDouble.Forest.deps`: one of the two steps and the
  registers it uses.

## Main results

* `LGT.QuantumDouble.Forest.encode_eq`: the two steps give `encode`.
* `LGT.QuantumDouble.Forest.push_reads`: the registers on which a new value depends.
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

/-- The gauge at `v` that is stored in the configuration `x`: the value on the outgoing forest
link of `v`, or `1` if `v` is a root. -/
def key (r : ℕ) (x : ℰ → G) (v : 𝒱) : G := if v ∈ roots L r then 1 else x (reg r v)

/-- The configuration that is `1` on the forest and equal to `x` on the other links. -/
def residual (r : ℕ) (x : ℰ → G) (e : ℰ) : G := if e ∈ forest L r then 1 else x e

/-- The gauge transform of `residual r x` by the gauges `key r x` stored on the forest. -/
def encode (r : ℕ) (x : ℰ → G) : ℰ → G :=
  gaugeAct (Λ := squareTorus L) (key r x) (residual r x)

/-- The gauge transformation at one end of the links: for `b = true` the value on each link is
multiplied on the right by the inverse of the gauge at its target, and for `b = false` the value on
each link outside the forest is multiplied on the left by the gauge at its source. -/
def push (r : ℕ) (b : Bool) (x : ℰ → G) (e : ℰ) : G :=
  if b then x e * (key r x ((squareTorus L).dst e))⁻¹
  else if e ∈ forest L r then x e else key r x e.1 * x e

/-- The register with the gauge at `v`: the outgoing forest link of `v`, or no register if `v` is a
root. -/
def useAt (r : ℕ) (v : 𝒱) : Finset ℰ := if v ∈ roots L r then ∅ else {reg r v}

/-- The registers on which the new value of `push r b` at `e` depends: `e` and the register of
the gauge at the chosen end of `e`. -/
def deps (r : ℕ) (b : Bool) (e : ℰ) : Finset ℰ := insert e (useAt r (endpoint b e))

/-- The register `e` holds the gauge at `v` if and only if `v` is not a root and `e` is its outgoing
link. -/
theorem mem_useAt {v : 𝒱} {e : ℰ} : e ∈ useAt r v ↔ v ∉ roots L r ∧ e = reg r v := by
  by_cases h : v ∈ roots L r <;> simp [useAt, h]

/-- The register of the gauge at `v` belongs to the forest. -/
theorem useAt_sub (r : ℕ) (v : 𝒱) : useAt r v ⊆ forest L r := by
  intro e he
  obtain ⟨hv, rfl⟩ := mem_useAt.1 he
  exact reg_mem.2 hv

/-- Configurations that agree on the register of the gauge at `v` have the same gauge at `v`. -/
theorem key_congr {x y : ℰ → G} {v : 𝒱} (h : ∀ e ∈ useAt r v, x e = y e) :
    key r x v = key r y v := by
  by_cases hv : v ∈ roots L r
  · simp [key, hv]
  simpa [key, hv] using h _ (mem_useAt.2 ⟨hv, rfl⟩)

/-- The value of `push r b x` at `e` depends only on the values of `x` on `deps r b e`. -/
theorem push_reads (r : ℕ) (b : Bool) : Reads (push (G := G) (L := L) r b) (deps r b) := by
  refine ⟨fun _ ↦ mem_insert_self .., fun e x y h ↦ ?_⟩
  have hk : key r x (endpoint b e) = key r y (endpoint b e) :=
    key_congr fun u hu ↦ h u (mem_insert_of_mem hu)
  have he := h e (mem_insert_self ..)
  cases b
  · change key r x e.1 = key r y e.1 at hk
    simp [push, he, hk]
  change key r x ((squareTorus L).dst e) = key r y ((squareTorus L).dst e) at hk
  simp [push, he, hk]

/-- On a forest link `e` the value of `x` is the gauge at the source of `e`. -/
theorem key_on_forest {e : ℰ} (he : e ∈ forest L r) (x : ℰ → G) :
    key r x e.1 = x e := by
  rw [key, ite_eq_right (mem_forest.1 he).1, (mem_forest.1 he).2]

/-- The map `encode r` is the multiplication by the gauges at the sources, on the links outside the
forest, followed by the multiplication by the inverse gauges at the targets, on all links. -/
theorem encode_eq :
    encode (L := L) (G := G) r = push r true ∘ write (push r false) (forest L r)ᶜ := by
  have h (x : ℰ → G) : key r (write (push r false) (forest L r)ᶜ x) = key r x := by
    funext v
    exact key_congr fun e he ↦ ite_eq_right (notMem_compl.2 (useAt_sub r v he))
  funext x e
  rw [encode, gaugeAct, Function.comp_apply, push, ite_eq_left rfl, h]
  change key r x e.1 * residual r x e * _ = _
  by_cases he : e ∈ forest L r
  · simp [write, residual, he, key_on_forest he]
  simp [write, residual, he, push]

end LGT.QuantumDouble.Forest

end
