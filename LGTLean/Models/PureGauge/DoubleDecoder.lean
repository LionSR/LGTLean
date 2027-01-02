/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.SeamCircuit

/-!
# Decoding the square-torus quantum double

The packed tree and the seam differences fit together without extra registers.
A connection is flat precisely when all complementary registers except two
are trivial and the two registers at the corner commute. The corner values
are the actual windings, with their order and base point preserved.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional QuantumCircuit.UnitaryCircuit
open LGT.QuantumDouble.TreeRegisters.Seam

noncomputable section

namespace LGT.QuantumDouble.TreeRegisters

variable {L : ℕ} [NeZero L]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type} [Group G]

/-- Corner values in the order horizontal, vertical. -/
def pair (y : ℰ → G) : G × G := (y (corner L false), y (corner L true))

/-- All values trivial except the two at the corner. -/
def pins (L : ℕ) (i : G × G) (e : (ZMod L × ZMod L) × Bool) : G :=
  if e = corner L e.2 then (if e.2 then i.2 else i.1) else 1

omit [NeZero L] in
theorem pair_pins (i : G × G) : pair (pins L i) = i := by
  simp [pair, pins, corner]

omit [NeZero L] in
theorem pair_background (y : ℰ → G) : pair (background y) = pair y := by
  simp [pair, background, corner_not_tree]

omit [NeZero L] in
theorem diff_winding (i : G × G) :
    diff (windingConfig i.1 i.2) = pins L i := by
  funext e
  have he (u : ℰ) : windingConfig i.1 i.2 u =
      if normal u + 1 = 0 then (if u.2 then i.2 else i.1) else 1 := by
    rcases u with ⟨v, b⟩
    cases b <;> rfl
  simp only [diff, he, pins, corner_iff, (step_spec e).1, (step_spec e).2.2]
  by_cases hn : normal e + 1 = 0 <;> by_cases ha : along e + 1 = 0 <;> simp [hn, ha]

theorem diff_injective : Function.Injective (diff (L := L) (G := G)) := by
  intro x y h
  apply diff_triangular.injective_write univ
  funext e
  simp [write, h]

/-- Recover the gauge variables and concentrate both seams at the corner. -/
def decode (g : ℰ → G) := diff (pack g)

theorem treeFix_flat {g : ℰ → G} (h : IsFlat (squareTorusPlaquettes L) g) :
    treeFix (squareTorusTree L) g = windingConfig (winding g).1 (winding g).2 := by
  have he : treeGaugeOf (squareTorusTree L) g = treeGauge g :=
    funext (holonomy_squareTorusTreePath g)
  rw [treeFix, he, gaugeAct_treeGauge h]

theorem decode_flat {g : ℰ → G} (h : IsFlat (squareTorusPlaquettes L) g) :
    background (decode g) = pins L (winding g) := by
  rw [decode, background_diff, background_pack, treeFix_flat h, diff_winding]

theorem pair_decode {g : ℰ → G} (h : IsFlat (squareTorusPlaquettes L) g) :
    pair (decode g) = winding g := by
  rw [← pair_background, decode_flat h, pair_pins]

theorem flat_iff_decode (g : ℰ → G) :
    IsFlat (squareTorusPlaquettes L) g ↔
      background (decode g) = pins L (pair (decode g)) ∧
        Commute (pair (decode g)).1 (pair (decode g)).2 := by
  constructor
  · intro h
    rw [pair_decode h]
    exact ⟨decode_flat h, commute_winding h⟩
  · rintro ⟨h, hc⟩
    have he : treeFix (squareTorusTree L) g =
        windingConfig (pair (decode g)).1 (pair (decode g)).2 := by
      apply diff_injective
      rw [diff_winding, ← h, decode, background_diff, background_pack]
    exact (isFlat_gaugeAct_iff _ (treeGaugeOf (squareTorusTree L) g) g).1
      (he.symm ▸ isFlat_windingConfig hc : IsFlat _ (treeFix (squareTorusTree L) g))

variable (L G) [Fintype G] [DecidableEq G] {r t : ℕ}

/-- **Exact coherent decoder** on the full link Hilbert space, for any finite
group and any size including the one-cell torus. -/
theorem exists_decoder (hr : 0 < r) (ht : 2 * r + 2 ≤ t) :
    ∃ c : QuantumCircuit.UnitaryCircuit (blocks (linkGeometry L) t) (fun _ ↦ G),
      c.depth ≤ 4 * chunks L r ∧ c.gateCount ≤ 2 * chunks L r ^ 2 + 3 * chunks L r ∧
        Implements c.op decode := by
  obtain ⟨c, hd, hg, hc, -⟩ := exists_pack L G hr ht
  obtain ⟨b, hd', hg', hb⟩ := exists_diff L G hr (t := t) (by omega)
  exact ⟨c.comp b, by rw [depth_comp]; omega, by rw [gateCount_comp]; omega,
    by rw [op_comp]; exact hb.mul hc⟩

end LGT.QuantumDouble.TreeRegisters

end
