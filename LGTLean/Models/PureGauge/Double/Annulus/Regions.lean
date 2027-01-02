/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Annulus.Area
import LGTLean.Models.PureGauge.Double.VertexGauge
import LGTLean.Net.Syndrome.Channel

/-!
# Bounds for states that satisfy the constraints on a set of tiles

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The checks of the quantum double of a finite group `G` are commuting projections
(`LGT.QuantumDouble.check`): for each vertex the average over the gauge transformations there, and
for each plaquette the projection onto trivial holonomy. For a set `R` of checks,
`ManyBody.Syndrome.clean` is the subspace of the vectors fixed by all checks in `R`.

Divide the torus into tiles of side `w ≥ 4 s + 1`. To the tile with lower left corner `o` belong the
checks `tests o s` at the vertices `1 ≤ i, j ≤ 2 s + 1` and at the plaquettes `0 ≤ i, j ≤ 3 s`, in
coordinates relative to `o`. These sets are disjoint for different tiles. Let `T` be a set of tiles.
For nontrivial `G`, a protocol of trace-preserving maps without feedforward, of depth `d` and range
`t` with `2 t d < s`, applied to a mixture of product states, has weight at most

    (2 / 3) ^ |T|

in the space of the vectors that satisfy the checks of all tiles in `T`.

## Main definitions

* `LGT.QuantumDouble.Annular.tests`: the checks that belong to one tile.

## Main results

* `LGT.QuantumDouble.Annular.tests_disjoint`: the sets for different tiles are disjoint.
* `LGT.QuantumDouble.Annular.clean_bound`: the bound `(2 / 3) ^ |T|`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquarePatch LGT.AbelianDuality LGT.Annulus
open ManyBody.Visibility ManyBody.Visibility.Dilation ManyBody.ThreeRegions
open ManyBody.Syndrome QuantumCircuit

noncomputable section

namespace LGT.QuantumDouble.Annular

variable {L s r i j m n w : ℕ} [NeZero L] {u v : ZMod L × ZMod L}
  {e f : (ZMod L × ZMod L) × Bool} {o : ZMod L × ZMod L}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool

variable {G : Type} [Group G] {x : ((ZMod L × ZMod L) × Bool) → G}
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
variable [Fintype G] [DecidableEq G] [Nontrivial G] {d t : ℕ} {F : ℝ}
  {W Y : Submodule ℂ (EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G))}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝓟" => check G (squareTorusPlaquettes L)

/-- The checks of the tile at `o`: the vertices in `disk o s` and the plaquettes in `faces o s`. -/
def tests (o : 𝒱) (s : ℕ) := (disk o s).disjSum (faces o s)

/-- For `s > 0` and tiles of side `w ≥ 4 s + 1`, different tiles have disjoint sets of checks. -/
theorem tests_disjoint (hw : pitch s ≤ w) (hs : 0 < s) (a b : Tile L w) (hne : a ≠ b) :
    Disjoint (tests (origin a) s) (tests (origin b) s) := by
  have hh (v : 𝒱) (ha : (v, false) ∈ box (origin a) s)
      (hb : (v, false) ∈ box (origin b) s) : False := by
    have he := tile_gap hw hne ha hb
    rw [(linkGeometry L).refl] at he
    exact hs.not_ge he
  apply disjoint_left.2
  rintro (v | v) ha hb
  · rw [tests, inl_mem_disjSum, mem_disk] at ha hb
    apply hh v <;> simp only [mem_box] <;> omega
  rw [tests, inr_mem_disjSum, faces, mem_filter] at ha hb
  apply hh v <;> simp only [mem_box] <;> omega

omit [Nontrivial G] in
/-- A vector that satisfies all checks in `R` satisfies the constraints `Good o s` if `R`
contains the checks `tests o s`. -/
theorem good_of_clean {R : Finset ((ZMod L × ZMod L) ⊕ (ZMod L × ZMod L))}
    {z : 𝓚} (h : tests o s ⊆ R) (hz : z ∈ clean 𝓟 R) : Good o s z.ofLp := by
  have he := mem_clean.1 hz
  constructor
  · intro x hx v hv
    exact flat_fixed (p := squarePlaquette v) (he _ (h (inr_mem_disjSum.2 hv))) x hx
  intro k hk x
  exact gauge_fixed (Λ := squareTorus L) (D := disk o s)
    (fun v hv ↦ he _ (h (inl_mem_disjSum.2 hv))) k hk x

/-- A protocol of depth `d` and range `t` with `2 t d < s` has weight at most `(2 / 3) ^ |T|` in the
subspace of the vectors that satisfy the checks of all tiles in `T`, where the tiles have side
`w ≥ 4 s + 1`. -/
theorem clean_bound (hw : pitch s ≤ w) (hs : 2 * (t * d) < s)
    (hΓ : RangeBound Γ (linkGeometry L) t) (T : Finset (Tile L w))
    (h : Achieves Γ 𝕏 (clean 𝓟 (T.biUnion fun i ↦ tests (origin i) s)) F d) :
    F ≤ (2 / 3 : ℝ) ^ T.card := by
  rw [← Fintype.card_coe T]
  refine tiles (fun i : T ↦ i.val) Subtype.val_injective hw hs hΓ ?_ le_rfl h
  intro i z hz
  exact good_of_clean
    (fun _ hu ↦ mem_biUnion.2 ⟨i.val, i.property, hu⟩) hz

end LGT.QuantumDouble.Annular

end
