/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.AdaptiveReadout
import LGTLean.Net.Visibility.Dilation.Protocol

/-!
# The number of crosses that a light cone does not meet

The cross at `z = (z₁, z₂)` consists of all links with base point in the column `z₁` or in the row
`z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic distances of the base
point of `e` from that column and that row. The thick cross `thickCross z r` consists of the links
with clearance less than `r` from `z`. Let `S` be a set of links such that at most `m` points of
`ℤ_L` have distance less than `r` from the first coordinate of the base point of some link of `S`,
and the same for the second coordinate. Then at least `(L - m) ^ 2` of the `L ^ 2` thick crosses are
disjoint from `S`.

A circuit geometry `Γ : QuantumCircuit.Geometry V` lists the cells, that is, the sets of sites on
which a single gate may act, and the cost of each. The depth of a circuit is the number of layers
with a gate of positive cost, and its gate count is the sum of the costs of its gates. In a circuit
of depth at most `d` an input site influences only the links in its forward light cone. We bound the
number of thick crosses that this cone meets, for every site and every circuit:

* if every gate acts on at most `a` sites, at least `(L - a ^ d (2 r - 1)) ^ 2` thick crosses are
  disjoint from it;
* if every gate has diameter at most `t`, at least `(L - 2 t d - (2 r - 1)) ^ 2` are.

Differences are cut off at zero. In the terminology of `ManyBody.Visibility`, these numbers give a
`Coverage` of the circuit geometry by the thick crosses.

## Main definitions

* `LGT.AbelianDuality.shadow`: the values of a coordinate excluded by `S`.

## Main results

* `LGT.AbelianDuality.shadow_missed`: the number of crosses disjoint from `S`.
* `LGT.AbelianDuality.fan_cover`, `LGT.AbelianDuality.range_cover`: the bounds for light cones.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianDuality

variable {L r m d t a : ℕ} [NeZero L] {S : Finset (TorusLink L L)}
  {Γ : QuantumCircuit.Geometry (TorusLink L L)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L

/-- The points of `ℤ_L` at distance less than `r` from `f e` for some `e ∈ S`, where `f` is a
coordinate of the links. -/
def shadow (r : ℕ) (S : Finset ℰ) (f : ℰ → ZMod L) :=
  S.biUnion fun e ↦ univ.filter fun z ↦ cycleDist (f e) z < r

/-- A point belongs to the shadow if and only if it has distance less than `r` from `f e` for some
`e ∈ S`. -/
theorem shadow_mem (f : ℰ → ZMod L) (z : ZMod L) :
    z ∈ shadow r S f ↔ ∃ e ∈ S, cycleDist (f e) z < r := by simp [shadow]

/-- The shadow of `S` has at most `|S| (2 r - 1)` points. -/
theorem shadow_card (f : ℰ → ZMod L) :
    (shadow r S f).card ≤ S.card * (2 * r - 1) := by
  refine card_biUnion_le.trans ?_
  simpa only [sum_const, smul_eq_mul] using sum_le_sum (s := S)
    fun e _ ↦ card_cycleDist_lt_le (f e) r

/-- If the coordinates of the links of `S` have distance at most `m` from one point, the shadow has
at most `2 m + (2 r - 1)` points. -/
theorem shadow_ball (f : ℰ → ZMod L) (x : ℰ) (hs : ∀ e ∈ S, cycleDist (f x) (f e) ≤ m) :
    (shadow r S f).card ≤ 2 * m + (2 * r - 1) := by
  refine (card_le_card ?_).trans ((card_cycleDist_lt_le (f x) (m + r)).trans (by omega))
  intro z hz
  obtain ⟨e, he, hd⟩ := (shadow_mem f z).1 hz
  exact mem_filter.2 ⟨mem_univ _, (cycleDist_triangle ..).trans_lt (Nat.add_lt_add_of_le_of_lt
    (hs e he) hd)⟩

/-- If the shadows of `S` in both coordinates have at most `m` points, at least `(L - m) ^ 2` of the
thick crosses of radius `r` are disjoint from `S`. -/
theorem shadow_missed (h : ∀ f : ℰ → ZMod L, (∀ e, f e = e.1.1) ∨ (∀ e, f e = e.1.2) →
    (shadow r S f).card ≤ m) :
    (L - m) ^ 2 ≤ (missed (fun z ↦ thickCross z r) S).card := by
  have he : missed (fun z ↦ thickCross z r) S =
      (shadow r S (fun e ↦ e.1.1))ᶜ ×ˢ (shadow r S (fun e ↦ e.1.2))ᶜ := by
    ext z
    simp only [missed, mem_filter, mem_univ, true_and, disjoint_left, mem_thickCross,
      clearance, min_lt_iff, mem_product, mem_compl, shadow_mem]
    grind
  rw [he, card_product, card_compl, card_compl, ZMod.card, sq]
  exact Nat.mul_le_mul (Nat.sub_le_sub_left (h _ (.inl fun _ ↦ rfl)) _)
    (Nat.sub_le_sub_left (h _ (.inr fun _ ↦ rfl)) _)

/-- If every gate acts on at most `a` sites, then for every circuit of depth at most `d` and every
input site at least `(L - a ^ d (2 r - 1)) ^ 2` of the thick crosses are disjoint from its forward
light cone. -/
theorem fan_cover (h : Fan Γ a) (d r : ℕ) :
    Coverage Γ (fun z ↦ thickCross z r) d ((L - a ^ d * (2 * r - 1)) ^ 2) := by
  refine size_coverage h (SquareTorus.sq_sub_le_card ..) fun S hS ↦ shadow_missed fun f _ ↦ ?_
  exact (shadow_card _).trans (Nat.mul_le_mul_right _ hS)

/-- If every gate has diameter at most `t`, then for every circuit of depth at most `d` and every
input site at least `(L - (2 t d + (2 r - 1))) ^ 2` of the thick crosses are disjoint from its
forward light cone. -/
theorem range_cover (h : RangeBound Γ (linkGeometry L) t) (d r : ℕ) :
    Coverage Γ (fun z ↦ thickCross z r) d ((L - (2 * (t * d) + (2 * r - 1))) ^ 2) := by
  refine range_coverage h (SquareTorus.sq_sub_le_card ..) fun x S hS ↦ shadow_missed fun f hf ↦
    shadow_ball f x fun e he ↦ ?_
  have hh : cycleDist x.1.1 e.1.1 + cycleDist x.1.2 e.1.2 ≤ t * d := hS e he
  rcases hf with hh' | hh' <;> rw [hh', hh'] <;> omega

end LGT.AbelianDuality

end
