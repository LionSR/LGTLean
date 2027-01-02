/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Field
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# A rooted normal form at any cross

Translate the existing flat tree calculation and change the common
gauge at the corner. The two windings are conjugated by the same
group element. No abelian hypothesis enters.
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

/-- Translate a field so that the chosen seams are the standard ones. -/
def shift (r : 𝒱) (x : 𝕐) (e : ℰ) : G := x ((r + (1, 1)) + e.1, e.2)

omit [NeZero L] [Group G] in
theorem shift_inj (r : 𝒱) : Function.Injective (shift (G := G) r) := by
  intro x y he
  funext e
  have h := congrFun he (e.1 - (r + (1, 1)), e.2)
  rwa [shift, shift, add_sub_cancel] at h

omit [NeZero L] in
theorem shift_flat {x : 𝕐} (hx : IsFlat (squareTorusPlaquettes L) x) :
    IsFlat (squareTorusPlaquettes L) (shift r x) := by
  rintro ⟨x, y⟩
  rcases r with ⟨a, b⟩
  have hh := hx ((a + 1) + x, (b + 1) + y)
  simp only [holonomy_squarePlaquette] at hh ⊢
  simpa [shift, add_assoc] using hh

omit [NeZero L] in
theorem shift_seed (i : Bool → G) :
    shift r (seed r i) = windingConfig (i false) (i true) := by
  have he (x y : ZMod L) : x + 1 + y = x ↔ y + 1 = 0 := by
    rw [add_assoc, add_comm 1]
    simp
  funext e
  rcases e with ⟨v, b⟩
  cases b <;> simp [shift, seed, marked, windingConfig, he]

omit [NeZero L] in
theorem shift_field (u : 𝒱 → G) (i : Bool → G) :
    shift r (field r u i) = gaugeAct (Λ := squareTorus L) (fun v ↦ u (r + (1, 1) + v))
      (windingConfig (i false) (i true)) := by
  rw [← shift_seed (r := r) i]
  funext e
  rw [shift, field, gaugeAct, gaugeAct, shift]
  rcases e with ⟨v, b⟩
  rcases r with ⟨a, c⟩
  rcases v with ⟨x, y⟩
  cases b <;> simp [add_assoc]

omit [NeZero L] in
theorem reroot (u : 𝒱 → G) (i : Bool → G) :
    field r u i = field r (fun v ↦ u v * (u r)⁻¹) (fun b ↦ u r * i b * (u r)⁻¹) := by
  funext e
  simp only [field, gaugeAct, seed]
  split <;> group

/-- Every flat configuration has the rooted form understood by the reader. -/
theorem flat_field (r : 𝒱) {x : 𝕐} (h : IsFlat (squareTorusPlaquettes L) x) :
    ∃ u : 𝒱 → G, u r = 1 ∧ ∃ i, x = field r u i := by
  let g := shift r x
  let u (v : 𝒱) := (treeGauge g (v - (r + (1, 1))))⁻¹
  let i (b : Bool) := if b then (winding g).2 else (winding g).1
  have he : x = field r u i := by
    apply shift_inj r
    rw [shift_field]
    have hu : (fun v ↦ u (r + (1, 1) + v)) = (treeGauge g)⁻¹ := by
      funext v
      simp [u]
    rw [hu]
    change g = gaugeAct (Λ := squareTorus L) (treeGauge g)⁻¹
      (windingConfig (winding g).1 (winding g).2)
    have hg : IsFlat (squareTorusPlaquettes L) g := shift_flat h
    rw [← gaugeAct_treeGauge hg, gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  exact ⟨_, mul_inv_cancel _, _, he.trans (reroot u i)⟩

end LGT.QuantumDouble.Cross

end
