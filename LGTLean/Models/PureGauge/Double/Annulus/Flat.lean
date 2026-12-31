/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.SquarePatch.Regions
import LGTLean.Models.PureGauge.TorusVortices

/-!
# A potential from only the plaquettes of one square

Use the existing tree gauge up the column and along each row.
The argument is local, including for a nonabelian group. No condition
on either torus winding is needed.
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

/-- Plaquettes internal to the square. -/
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

/-- Flatness inside the square gives a potential on all its links. -/
theorem potential (h : Fits L s) (hx : ∀ v ∈ faces o s, (squarePlaquette v).holonomy x = 1) :
    ∃ k, (squareTorus L).PotentialOn (core o s) x k := by
  refine ⟨fun v ↦ (treeGauge (translate o x) (v - o))⁻¹, ?_⟩
  rintro ⟨v, b⟩ he
  have hh := local_step h hx he
  rw [inv_inv, ← hh, inv_mul_cancel_left]

end LGT.QuantumDouble.Annular

end
