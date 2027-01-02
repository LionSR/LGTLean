/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Annulus.Area
import LGTLean.Models.PureGauge.Double.VertexGauge
import LGTLean.Net.Syndrome.Channel

/-!
# Disjoint sets of vertex and face checks

A patch is good if all its designated checks accept. Distinct tiles
are charged for disjoint checks, including across the seam.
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

/-- The checks used by one detour. -/
def tests (o : 𝒱) (s : ℕ) := (disk o s).disjSum (faces o s)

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
theorem good_of_clean {R : Finset ((ZMod L × ZMod L) ⊕ (ZMod L × ZMod L))}
    {z : 𝓚} (h : tests o s ⊆ R) (hz : z ∈ clean 𝓟 R) : Good o s z.ofLp := by
  have he := mem_clean.1 hz
  constructor
  · intro x hx v hv
    exact flat_fixed (p := squarePlaquette v) (he _ (h (inr_mem_disjSum.2 hv))) x hx
  intro k hk x
  exact gauge_fixed (Λ := squareTorus L) (D := disk o s)
    (fun v hv ↦ he _ (h (inl_mem_disjSum.2 hv))) k hk x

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
