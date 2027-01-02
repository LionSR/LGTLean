/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Flat

/-!
# The holonomies along the rows and columns of the torus

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Let `x` be a configuration with values in an arbitrary group `G`, not necessarily
flat. For `b = true` the product of the values along the vertical links of the column `a`, starting
at the vertex `(a, a)`, and for `b = false` the product along the horizontal links of the row `a`,
starting at the same vertex, is `loop b a x`. It depends only on the `L` links of this cycle
(`cycle b a`), and a gauge transformation `u` conjugates it by `u (a, a)`.

The holonomy is defined as a winding of a translate of `x`, where `LGT.QuantumDouble.winding` is the
pair of products along the row `y = 0` and the column `x = 0`.

## Main definitions

* `LGT.QuantumDouble.Cross.cycle`, `LGT.QuantumDouble.Cross.loop`.

## Main results

* `LGT.QuantumDouble.Cross.loop_gauge`: the change under a gauge transformation.
* `LGT.QuantumDouble.Cross.loop_local`: dependence on the links of the cycle only.
* `LGT.QuantumDouble.Cross.loop_seed`: the value on the configurations with given windings.
* `LGT.QuantumDouble.Cross.shift_flat_iff`: a configuration is flat if and only if its translate is.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

/-- The vertical links of the column `x = a` for `b = true`, and the horizontal links of the row
`y = a` for `b = false`. -/
def cycle (b : Bool) (a : ZMod L) : Finset ℰ :=
  univ.image fun j : ZMod L ↦ (if b then (a, j) else (j, a), b)

/-- The cycle that contains the link `e`: its direction, and the number of its column if `e` is
vertical or of its row if `e` is horizontal. -/
def slice (e : ℰ) : Bool × ZMod L := (e.2, if e.2 then e.1.1 else e.1.2)

/-- A link belongs to `cycle b a` if and only if `slice e = (b, a)`. -/
theorem mem_cycle {e : ℰ} {b : Bool} {a : ZMod L} :
    e ∈ cycle b a ↔ slice e = (b, a) := by
  rcases e with ⟨⟨x, y⟩, d⟩
  cases d <;> cases b <;> simp [cycle, slice, eq_comm]

/-- Each of these cycles has `L` links. -/
theorem card_cycle (b : Bool) (a : ZMod L) : (cycle b a).card = L := by
  unfold cycle
  rw [card_image_of_injective _ (by
    intro i j h
    cases b <;> simpa using h), card_univ, ZMod.card]

/-- The vertex `r = (a - 1, a - 1)`, for which the translation in `shift r` moves `(a, a)` to the
origin. -/
def origin (a : ZMod L) : 𝒱 := (a - 1, a - 1)

omit [NeZero L] [Group G] in
theorem shift_apply (x : 𝕐) (a : ZMod L) (v : 𝒱) (b : Bool) :
    shift (origin a) x (v, b) = x ((a, a) + v, b) := by
  simp [shift, origin]

omit [NeZero L] in
/-- The translate of the gauge transform of `x` by `u` is the gauge transform of the translate
of `x` by the translate of `u`. -/
theorem shift_gauge (x : 𝕐) (r : 𝒱) (u : 𝒱 → G) :
    shift r (gaugeAct (Λ := squareTorus L) u x) =
      gaugeAct (Λ := squareTorus L) (fun v ↦ u (r + (1, 1) + v)) (shift r x) := by
  funext e
  rw [shift, gaugeAct, gaugeAct, shift]
  rcases e with ⟨⟨j, y⟩, b⟩
  rcases r with ⟨p, q⟩
  cases b <;> simp [add_assoc]

omit [NeZero L] in
/-- The translate of a configuration is flat if and only if the configuration is flat. -/
theorem shift_flat_iff {x : 𝕐} :
    IsFlat (squareTorusPlaquettes L) (shift r x) ↔ IsFlat (squareTorusPlaquettes L) x := by
  refine ⟨fun h ↦ ?_, shift_flat⟩
  let s : 𝒱 := -(r + (1, 1)) - (1, 1)
  have he : shift s (shift r x) = x := by
    funext e
    change x (r + (1, 1) + (s + (1, 1) + e.1), e.2) = _
    rw [show r + (1, 1) + (s + (1, 1) + e.1) = e.1 by unfold s; abel]
  exact he ▸ shift_flat (r := s) h

/-- The product of `x` along the cycle `cycle b a`, starting at the vertex `(a, a)`. -/
def loop (b : Bool) (a : ZMod L) (x : 𝕐) :=
  if b then (winding (shift (origin a) x)).2 else (winding (shift (origin a) x)).1

omit [NeZero L] in
/-- A gauge transformation `u` conjugates the product along `cycle b a` by `u (a, a)`. -/
theorem loop_gauge (b : Bool) (a : ZMod L) (x : 𝕐) (u : 𝒱 → G) :
    loop b a (gaugeAct (Λ := squareTorus L) u x) =
      u (a, a) * loop b a x * (u (a, a))⁻¹ := by
  cases b <;> simp [loop, shift_gauge, winding_gaugeAct, origin]

/-- The product along `cycle b a` depends only on the values on the links of this cycle. -/
theorem loop_local (b : Bool) (a : ZMod L) (x y : 𝕐)
    (h : ∀ e ∈ cycle b a, x e = y e) : loop b a x = loop b a y := by
  cases b
  · suffices he : ∀ n, rowHol (shift (origin a) x) 0 n =
        rowHol (shift (origin a) y) 0 n from he L
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [rowHol_succ, rowHol_succ, ih, shift_apply, shift_apply, h _ (by simp [mem_cycle, slice])]
  suffices he : ∀ n, colHol (shift (origin a) x) n =
      colHol (shift (origin a) y) n from he L
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [colHol_succ, colHol_succ, ih, shift_apply, shift_apply, h _ (by simp [mem_cycle, slice])]

/-- The product along `cycle b a` of the configuration with the windings `i` on the marked links
of the cross at `(a - 1, a - 1)` is `i b`. -/
theorem loop_seed (b : Bool) (a : ZMod L) (i : Bool → G) :
    loop b a (seed (origin a) i) = i b := by
  cases b <;> simp [loop, shift_seed, winding_windingConfig]

end LGT.QuantumDouble.Cross

end
