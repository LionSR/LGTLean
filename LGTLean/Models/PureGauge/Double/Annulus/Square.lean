/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Coordinates
import LGTLean.Models.PureGauge.Double.Annulus.Flat
import LGTLean.Gauge.Lattices.SquarePatch.Detour
import LGTLean.Gauge.Lattices.SquarePatch.Pitch
import LGTLean.Realization.Annulus.Criterion
import LGTLean.Net.ThreeRegions.Exact

/-!
# Operators on a square that detect the ground space of a quantum double

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

Fix a vertex `o` and `s ≥ 1` with `4 s + 1 ≤ L`, and let `(i, j)` be coordinates relative to `o`.
The box `LGT.SquarePatch.box o s` consists of the links that start at a vertex with
`0 ≤ i, j ≤ 3 s + 1`. It contains two paths from the centre of the square `1 ≤ i, j ≤ 2 s + 1` to a
vertex outside this square, one leaving to the right (`LGT.SquarePatch.east o s`) and one leaving at
the top (`LGT.SquarePatch.north o s`), and the boundary links of the square
(`LGT.SquarePatch.rim o s`).

Let `G` be a nontrivial finite group and `W` a subspace of functions that are invariant under the
gauge transformations supported in `1 ≤ i, j ≤ 2 s + 1` and vanish on configurations with nontrivial
holonomy around a plaquette inside the larger square (`Good o s`). Then the box is a patch for `W`
of every radius `r` with `2 r < s` (`ManyBody.ThreeRegions.Patch`). This means that there are
unitaries `U₁`, `U₂` on the two paths and a projection `Q` on the boundary links with

    Q z = z,   U₂ z = U₁ z,   Q U₁ z = 0   for all z in W,

and that no link is within distance `r` of all three regions. The ground space satisfies the
hypotheses on every such square. Patches are the input of the bounds for shallow circuits in
`LGTLean.Models.PureGauge.Double.Annulus.Area`.

## Main results

* `LGT.QuantumDouble.Annular.patch`: a space with these constraints has the patch `box o s`.
* `LGT.QuantumDouble.Annular.code_patch`: the case of the ground space.
* `LGT.QuantumDouble.Annular.disjoint`: the neighborhoods of boxes of different tiles are disjoint.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquarePatch LGT.AbelianDuality LGT.Annulus
open ManyBody.Visibility ManyBody.Visibility.Dilation ManyBody.ThreeRegions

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

/-- If `2 r < s`, no link is within distance `r` of the two paths `east o s` and `north o s` and
also of the boundary links `rim o s`. -/
theorem clearance (h : Fits L s) (hr : 2 * r < s) (o : 𝒱) :
    Clear (linkGeometry L) r (east o s) (north o s) (rim o s) := by
  apply disjoint_left.2
  intro x hx hy
  obtain ⟨e, he, hd⟩ := mem_reach.1 hy
  have far (f : ℰ) (hf : (linkGeometry L).dist f x ≤ r) :
      (linkGeometry L).dist e f < s := by
    have hh := (linkGeometry L).triangle e x f
    rw [(linkGeometry L).symm x f] at hh
    omega
  obtain ⟨hf, hg⟩ := mem_inter.1 hx
  obtain ⟨f, hf, h₁⟩ := mem_reach.1 hf
  obtain ⟨g, hg, h₂⟩ := mem_reach.1 hg
  rcases rim_gap h he with h | h
  · exact (h f hf).not_gt (far f h₁)
  exact (h g hg).not_gt (far g h₂)

/-- Divide the torus into tiles of side `w ≥ 4 s + 1`. For `2 r < s` the boxes at the lower left
corners of two different tiles have disjoint neighborhoods of radius `r`. -/
theorem disjoint {a b : Tile L w} (hw : pitch s ≤ w) (hr : 2 * r < s) (hne : a ≠ b) :
    Disjoint (reach (linkGeometry L) r (box (origin a) s))
      (reach (linkGeometry L) r (box (origin b) s)) := by
  refine disjoint_left.2 fun x hx hy ↦ ?_
  obtain ⟨e, he, hd⟩ := mem_reach.1 hx
  obtain ⟨f, hf, hd'⟩ := mem_reach.1 hy
  have hh := (tile_gap hw hne he hf).trans ((linkGeometry L).triangle e x f)
  rw [(linkGeometry L).symm x f] at hh
  omega

/-- The constraints inside the square at `o`: the function `u` vanishes on configurations with
nontrivial holonomy around a plaquette in `faces o s`, and it is invariant under the gauge
transformations supported on the vertices `1 ≤ i, j ≤ 2 s + 1`. -/
structure Good (o : 𝒱) (s : ℕ) (u : 𝕐 → ℂ) : Prop where
  /-- The function vanishes unless the holonomies around the plaquettes inside the square are
  `1`. -/
  flat : ∀ x, u x ≠ 0 → ∀ v ∈ faces o s, (squarePlaquette v).holonomy x = 1
  /-- The function is invariant under gauge transformations equal to `1` outside `disk o s`. -/
  gauge : ∀ k : 𝒱 → G, (∀ v ∉ disk o s, k v = 1) → ∀ x,
    u (gaugeAct (Λ := squareTorus L) k x) = u x

/-- Let `4 s + 1 ≤ L`, `2 r < s`, and let all vectors of `W` satisfy the constraints `Good o s`.
Then `box o s` is a patch of radius `r` for `W`. -/
theorem patch (h : Fits L s) (hr : 2 * r < s) (hw : ∀ z ∈ W, Good o s z.ofLp) :
    Patch 𝕏 (linkGeometry L) W r (box o s) := by
  refine ⟨east o s, (filter_subset _ _).trans core_subset,
    north o s, (filter_subset _ _).trans core_subset,
    rim o s, rim_subset, clearance h hr o, realizes (detour h o) ?_⟩
  intro z hz
  exact ⟨fun x hx ↦ potential h ((hw z hz).flat x hx), (hw z hz).gauge⟩

omit [Nontrivial G] in
/-- A vector of the ground space satisfies the constraints `Good o s` on every square. -/
theorem good {z : 𝓚} (hz : z ∈ 𝓦) (o : 𝒱) (s : ℕ) : Good o s z.ofLp :=
  ⟨fun x hx v _ ↦ (mem_doubleCode.1 hz).flat x hx v, fun k _ ↦ (mem_doubleCode.1 hz).gauge k⟩

/-- For a nontrivial finite group `G`, `4 s + 1 ≤ L` and `2 r < s`, the links `box o s` form a
patch of radius `r` for the ground space of the quantum double. -/
theorem code_patch (G : Type) [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    (h : Fits L s) (hr : 2 * r < s) (o : 𝒱) :
    Patch (fun _ : ℰ ↦ G) (linkGeometry L) (doubleCode G (squareTorusPlaquettes L)) r (box o s) :=
  patch h hr fun _ hz ↦ good hz _ _

end LGT.QuantumDouble.Annular

end
