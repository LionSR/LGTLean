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
# Local witnesses on the square torus

Only the plaquette and Gauss constraints in the tile are used.
They give both the full ground-space bound and the estimates for
partially constrained states.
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

theorem disjoint {a b : Tile L w} (hw : pitch s ≤ w) (hr : 2 * r < s) (hne : a ≠ b) :
    Disjoint (reach (linkGeometry L) r (box (origin a) s))
      (reach (linkGeometry L) r (box (origin b) s)) := by
  refine disjoint_left.2 fun x hx hy ↦ ?_
  obtain ⟨e, he, hd⟩ := mem_reach.1 hx
  obtain ⟨f, hf, hd'⟩ := mem_reach.1 hy
  have hh := (tile_gap hw hne he hf).trans ((linkGeometry L).triangle e x f)
  rw [(linkGeometry L).symm x f] at hh
  omega

/-- Local Gauss laws and internal flatness. -/
structure Good (o : 𝒱) (s : ℕ) (u : 𝕐 → ℂ) : Prop where
  flat : ∀ x, u x ≠ 0 → ∀ v ∈ faces o s, (squarePlaquette v).holonomy x = 1
  gauge : ∀ k : 𝒱 → G, (∀ v ∉ disk o s, k v = 1) → ∀ x,
    u (gaugeAct (Λ := squareTorus L) k x) = u x

theorem patch (h : Fits L s) (hr : 2 * r < s) (hw : ∀ z ∈ W, Good o s z.ofLp) :
    Patch 𝕏 (linkGeometry L) W r (box o s) := by
  refine ⟨east o s, (filter_subset _ _).trans core_subset,
    north o s, (filter_subset _ _).trans core_subset,
    rim o s, rim_subset, clearance h hr o, realizes (detour h o) ?_⟩
  intro z hz
  exact ⟨fun x hx ↦ potential h ((hw z hz).flat x hx), (hw z hz).gauge⟩

omit [Nontrivial G] in
theorem good {z : 𝓚} (hz : z ∈ 𝓦) (o : 𝒱) (s : ℕ) : Good o s z.ofLp :=
  ⟨fun x hx v _ ↦ (mem_doubleCode.1 hz).flat x hx v, fun k _ ↦ (mem_doubleCode.1 hz).gauge k⟩

theorem code_patch (G : Type) [Group G] [Fintype G] [DecidableEq G] [Nontrivial G]
    (h : Fits L s) (hr : 2 * r < s) (o : 𝒱) :
    Patch (fun _ : ℰ ↦ G) (linkGeometry L) (doubleCode G (squareTorusPlaquettes L)) r (box o s) :=
  patch h hr fun _ hz ↦ good hz _ _

end LGT.QuantumDouble.Annular

end
