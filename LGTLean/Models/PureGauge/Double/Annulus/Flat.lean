/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Regions
import LGTLean.Models.PureGauge.TorusVortices

/-!
# Flat configurations on a square are pure gauge

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Fix a vertex `o` and `s ≥ 1` with `4 s + 1 ≤ L` (`LGT.SquarePatch.Fits L s`), and
let `(i, j)` be the coordinates of a vertex relative to `o`, with representatives `0, …, L - 1`. The
set `LGT.SquarePatch.core o s` consists of the links with both ends in the square
`0 ≤ i, j ≤ 3 s + 1`.

Let `x` be a configuration with values in an arbitrary group `G` such that the product around each
of the `(3 s + 1)²` plaquettes inside this square is `1`. Then there is a function `k` from the
vertices to `G` with

    x e = k (src e) * (k (dst e))⁻¹   for every link e of the square.

Nothing is assumed about `x` outside the square. The function `(k v)⁻¹` is the product of `x` along
the path from `o` up the column `i = 0` and then along the row to `v`
(`LGT.QuantumDouble.treeGauge`). For a horizontal link the formula holds by definition, and for a
vertical link it follows from the plaquettes to its left.

## Main definitions

* `LGT.QuantumDouble.Annular.faces`: the plaquettes inside the square.

## Main results

* `LGT.QuantumDouble.Annular.potential`: the function `k`.
-/

open LGT.SquareTorus (pos)
open Finset Matrix ManyBody LGT.GroupElement LGT.SquarePatch

noncomputable section

namespace LGT.QuantumDouble.Annular

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type} [Group G] {x : ((ZMod L × ZMod L) × Bool) → G}
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

/-- The plaquettes inside the square of side `3 s + 1` with lower left corner `o`. -/
def faces (o : 𝒱) (s : ℕ) :=
  univ.filter fun v : 𝒱 ↦ col o v < 3 * s + 1 ∧ row o v < 3 * s + 1

private theorem local_step (h : Fits L s)
    (hx : ∀ v ∈ faces o s, (squarePlaquette v).holonomy x = 1) {b : Bool}
    (he : (v, b) ∈ core o s) :
    treeGauge (translate o x) (v - o) * x (v, b) =
      treeGauge (translate o x) ((squareTorus L).dst (v, b) - o) := by
  obtain ⟨hs, hL⟩ := h
  obtain ⟨hb, ht⟩ := mem_filter.1 he
  obtain ⟨hi, hj⟩ := mem_box.1 hb
  let a := col o v
  let d := row o v
  have h₁ : a < L := by unfold a; exact lt_of_le_of_lt hi (by omega)
  have h₂ : d < L := by unfold d; exact lt_of_le_of_lt hj (by omega)
  have hv : v = pos o a d := (pos_coord _ _).symm
  change a ≤ 3 * s + 1 at hi
  change d ≤ 3 * s + 1 at hj
  change (if b then d else a) < 3 * s + 1 at ht
  let y := translate o x
  have hz (m n : ℕ) : pos o m n - o = (↑m, ↑n) := by
    change o + ((m : ZMod L), (n : ZMod L)) - o = _
    rw [add_sub_cancel_left]
  have hg (m n : ℕ) (c : Bool) : x (pos o m n, c) = y ((↑m, ↑n), c) := by
    rw [show y = translate o x from rfl, translate, add_comm]
    rfl
  rw [hv, hz, hg]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at ht
    rw [dst_east, hz, treeGauge, treeGauge]
    simp only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂,
      ZMod.val_natCast_of_lt (show a + 1 < L by omega), rowHol_succ, mul_assoc]
    rfl
  simp only [↓reduceIte] at ht
  have hf : ∀ k < a, (squarePlaquette ((k : ZMod L), ↑d)).holonomy y = 1 := by
    intro k hk
    rw [show y = translate o x from rfl, holonomy_translate, add_comm]
    apply hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    change col o (pos o k d) < _ ∧ row o (pos o k d) < _
    rw [col_pos (by omega), row_pos h₂]
    omega
  rw [dst_north, hz, treeGauge, treeGauge]
  simp only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂,
    ZMod.val_natCast_of_lt (show d + 1 < L by omega), colHol_succ]
  rw [mul_assoc, rowHol_mul_vertical _ _ hf, ← mul_assoc, Nat.cast_succ]

/-- If the product of `x` around every plaquette inside the square is `1`, then on the links of the
square `x` has the form `x e = k (src e) * (k (dst e))⁻¹`. -/
theorem potential (h : Fits L s) (hx : ∀ v ∈ faces o s, (squarePlaquette v).holonomy x = 1) :
    ∃ k, (squareTorus L).PotentialOn (core o s) x k := by
  refine ⟨fun v ↦ (treeGauge (translate o x) (v - o))⁻¹, ?_⟩
  rintro ⟨v, b⟩ he
  have hh := local_step h hx he
  rw [inv_inv, ← hh, inv_mul_cancel_left]

end LGT.QuantumDouble.Annular

end
