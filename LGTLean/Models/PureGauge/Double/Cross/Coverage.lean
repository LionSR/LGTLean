/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Axes
import LGTLean.Net.Visibility.Flow
import LGTLean.Net.Visibility.Cover

/-!
# The number of crosses that avoid a set of links

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. For a vertex `r` the cross `LGT.QuantumDouble.Cross.region r` consists of the links
that start in the column or in the row of `r`.

A cross avoids a set `S` of links if neither the column nor the row of `r` contains the starting
point of a link in `S`. So the number of these `r` is the product of the numbers of coordinates `x`
and `y` that do not occur in `S`. If `S` has at most `m` links, or if all starting points in `S` are
at distance at most `n` from a fixed one and `m = 2 n + 1`, then at most `m` values of each
coordinate occur, and at least `(L - m) ^ 2` crosses avoid `S`, where `L - m` is replaced by `0` for
`m > L`.

These bounds are used for light cones of circuits, whose size is bounded by the number of sites per
gate, and their radius by the range of the gates.

## Main definitions

* `LGT.QuantumDouble.Cross.unused`: the number of coordinates that do not occur.

## Main results

* `LGT.QuantumDouble.Cross.missed_eq`: the exact number.
* `LGT.QuantumDouble.Cross.missed_card`, `LGT.QuantumDouble.Cross.missed_ball`: the two lower
  bounds.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open ManyBody.Visibility QuantumCircuit

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

variable {S : Finset ((ZMod L × ZMod L) × Bool)} {m : ℕ}

/-- The number of elements of `ZMod L` that are not a value of `f` on `S`. -/
def unused (S : Finset ℰ) (f : ℰ → ZMod L) := L - (S.image f).card

/-- The number of crosses that contain no link of `S` is the product of the number of first
coordinates and the number of second coordinates that do not occur among the starting points
of the links in `S`. -/
theorem missed_eq (S : Finset ℰ) :
    (missed region S).card =
      unused S (fun e ↦ e.1.1) * unused S (fun e ↦ e.1.2) := by
  have h : missed region S = (S.image fun e ↦ e.1.1)ᶜ ×ˢ (S.image fun e ↦ e.1.2)ᶜ := by
    ext r
    simp only [missed, mem_filter, mem_univ, true_and, mem_product, mem_compl, mem_image,
      disjoint_left, mem_region]
    grind
  rw [h, card_product, card_compl, card_compl, ZMod.card]
  rfl

/-- If `S` has at most `m` links, at least `(L - m) ^ 2` crosses contain no link of `S`. -/
theorem missed_card (h : S.card ≤ m) : (L - m) ^ 2 ≤ (missed region S).card := by
  rw [missed_eq, sq]
  exact Nat.mul_le_mul (Nat.sub_le_sub_left (card_image_le.trans h) _)
    (Nat.sub_le_sub_left (card_image_le.trans h) _)

omit [NeZero L] in
/-- If the values of `f` on `S` have distance at most `m` from `z` on the cycle `ZMod L`, then
`f` takes at most `2 m + 1` values on `S`. -/
theorem axis_bound (f : ℰ → ZMod L) (z : ZMod L) (h : ∀ e ∈ S, cycleDist z (f e) ≤ m) :
    (S.image f).card ≤ 2 * m + 1 := by
  have hi : Function.Injective fun y ↦ (z - y).valMinAbs := by intro x y; simp
  refine (card_le_card_of_injOn (t := Icc (-(m : ℤ)) m) _ ?_ hi.injOn).trans ?_
  · intro y hy
    obtain ⟨e, he, rfl⟩ := mem_image.1 hy
    have hh := h e he
    rw [cycleDist] at hh
    exact mem_Icc.2 (by dsimp only; omega)
  rw [Int.card_Icc]
  omega

/-- If all links of `S` have distance at most `m` from the link `x`, then at least
`(L - (2 m + 1)) ^ 2` crosses contain no link of `S`. -/
theorem missed_ball (x : ℰ) (h : ∀ e ∈ S, (linkGeometry L).dist x e ≤ m) :
    (L - (2 * m + 1)) ^ 2 ≤ (missed region S).card := by
  rw [missed_eq, sq]
  have hs (e) (he : e ∈ S) : cycleDist x.1.1 e.1.1 + cycleDist x.1.2 e.1.2 ≤ m := h e he
  exact Nat.mul_le_mul
    (Nat.sub_le_sub_left (axis_bound _ x.1.1 (fun e he ↦ (Nat.le_add_right ..).trans (hs e he))) _)
    (Nat.sub_le_sub_left (axis_bound _ x.1.2 (fun e he ↦ (Nat.le_add_left ..).trans (hs e he))) _)

end LGT.QuantumDouble.Cross

end
