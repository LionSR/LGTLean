/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Program
import LGTLean.Models.PureGauge.Double.Cross.Flat
import LGTLean.Net.Readout.Exact

/-!
# Common spectator for the entire quantum double

The spectator is an indicator on the outside coordinates. Its
support is independent of the input amplitudes and of the two
labels, even when the group is nonabelian.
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

/-- The two-register answer lives at the crossing point. -/
def tips (r : 𝒱) : Finset ℰ := {(r, false), (r, true)}

omit [NeZero L] in
theorem mem_tips {e : ℰ} : e ∈ tips r ↔ e.1 = r := by
  rcases e with ⟨v, b⟩
  cases b <;> simp [tips]

theorem tips_subset (r : 𝒱) : tips r ⊆ region r := by
  intro e he
  exact mem_region.2 (.inl (congrArg Prod.fst (mem_tips.1 he)))

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝒜" => RegionConfig 𝕏 (tips r)
local notation "𝒝" => ComplConfig 𝕏 (tips r)
local notation "𝒆" => cutEquiv 𝕏 (tips r)

/-- Convert the two physical slots to a directed pair. -/
def labels (a : 𝒜) (b : Bool) : G := a ⟨(r, b), mem_tips.2 rfl⟩

def Ready (y : 𝒝) : Prop :=
  ∃ u : 𝒱 → G, u r = 1 ∧ ∀ e : {e // e ∉ tips r}, y e = residue r u e

theorem ready_visible (u : 𝒱 → G) (h : u r = 1) (i : Bool → G) :
    Ready (𝒆 (visible r u i)).2 := by
  refine ⟨u, h, fun e ↦ ?_⟩
  exact ite_eq_right (mt mem_tips.2 e.property)

theorem ready_form (y : 𝕐) (h : Ready (𝒆 y).2) :
    ∃ u : 𝒱 → G, u r = 1 ∧ y = visible r u (labels (𝒆 y).1) := by
  obtain ⟨u, hu, he⟩ := h
  refine ⟨u, hu, ?_⟩
  funext e
  rw [visible]
  split
  · rename_i hr
    exact congrArg y (Prod.ext hr rfl)
  · exact he ⟨e, mt mem_tips.1 ‹_›⟩

variable [Fintype G] [DecidableEq G]
  {U : Matrix (((ZMod L × ZMod L) × Bool) → G) (((ZMod L × ZMod L) × Bool) → G) ℂ}

open scoped Classical in
/-- Unnormalized residual amplitude. -/
def rest (r : 𝒱) : EuclideanSpace ℂ (ComplConfig 𝕏 (tips r)) :=
  WithLp.toLp 2 fun y ↦ if Ready y then 1 else 0

omit [Fintype G] [DecidableEq G] in
theorem rest_ne (r : 𝒱) : rest (G := G) r ≠ 0 := by
  let v : 𝕐 := visible r 1 1
  have h : Ready ((cutEquiv 𝕏 (tips r)) v).2 := ready_visible _ rfl _
  intro he
  have he' := congrArg (fun w : EuclideanSpace ℂ (ComplConfig 𝕏 (tips r)) ↦
    w ((cutEquiv 𝕏 (tips r)) v).2) he
  have h1 : rest r ((cutEquiv 𝕏 (tips r)) v).2 = (1 : ℂ) := ite_eq_left h
  exact one_ne_zero (h1.symm.trans he')

/-- The decoded amplitude is the original value on a translated winding
configuration times the common indicator. -/
theorem Extracts.factor (h : Extracts r U) {v : 𝓚} (hv : v ∈ 𝓦) (y : 𝕐) :
    (U *ᵥ v.ofLp) y =
      v (seed r (labels (𝒆 y).1)) * rest r (𝒆 y).2 := by
  obtain ⟨F, hf, he⟩ := h.action
  have hw := mem_doubleCode.1 hv
  by_cases hy : Ready (𝒆 y).2
  · have hh : rest r (𝒆 y).2 = (1 : ℂ) := ite_eq_left hy
    obtain ⟨u, hu, eq⟩ := ready_form y hy
    rw [hh, mul_one]
    nth_rw 1 [eq, ← he u hu, hf.apply h.unitary]
    exact hw.gauge _ _
  have hh : rest r (𝒆 y).2 = (0 : ℂ) := ite_eq_right hy
  rw [hh, mul_zero]
  obtain ⟨x, rfl⟩ := (hf.bijective h.unitary).surjective y
  rw [hf.apply h.unitary]
  by_contra hn
  obtain ⟨u, hu, i, rfl⟩ := flat_field r (hw.flat x hn)
  rw [he u hu] at hy
  exact hy (ready_visible u hu i)

end LGT.QuantumDouble.Cross

end
