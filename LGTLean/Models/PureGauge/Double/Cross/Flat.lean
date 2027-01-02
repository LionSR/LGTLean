/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Field
import LGTLean.Models.PureGauge.QuantumDoubleTorus

/-!
# Flat configurations in the gauge adapted to a cross

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Fix a vertex `r`. The cross `region r` consists of the `4 L - 2` links that start
in the column or in the row of `r`. At the vertex `axis r b j`, which is `j` steps below `r` for
`b = true` and `j` steps to the left of `r` for `b = false`, start the longitudinal link
`line r b j` in the direction of the axis and the transverse link `bar r b j`. The transverse links
are called marked; both links at `r` are among them (`LGTLean.Models.PureGauge.Double.Cross.Axes`).
Let `u` be a gauge transformation with `u r = 1` and `i : Bool → G`. The configuration `field r u i`
is the gauge transform by `u` of the one with the value `i b` on the marked links of the direction
`b` and `1` on all others. The elements `i false` and `i true` are called the windings.

Every flat configuration `x` on the torus with values in an arbitrary group is of the form
`field r u i` with `u r = 1`. For the translate of the vertex `r` to `(-1, -1)` this is the known
normal form `LGT.QuantumDouble.windingConfig` of a flat configuration in the gauge of the standard
spanning tree. The condition `u r = 1` is obtained by multiplying `u` on the right with `(u r)⁻¹`,
which conjugates both windings by `u r`.

## Main definitions

* `LGT.QuantumDouble.Cross.shift`: the translate of a configuration.

## Main results

* `LGT.QuantumDouble.Cross.shift_field`: the translate of `field r u i` is a gauge transform of
  `windingConfig`.
* `LGT.QuantumDouble.Cross.flat_field`: the normal form of a flat configuration.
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

/-- The translate of the configuration `x` by `r + (1, 1)`. It moves the marked links of the
cross at `r` to those of the cross at `(-1, -1)`. -/
def shift (r : 𝒱) (x : 𝕐) (e : ℰ) : G := x ((r + (1, 1)) + e.1, e.2)

omit [NeZero L] [Group G] in
theorem shift_inj (r : 𝒱) : Function.Injective (shift (G := G) r) := by
  intro x y he
  funext e
  have h := congrFun he (e.1 - (r + (1, 1)), e.2)
  rwa [shift, shift, add_sub_cancel] at h

omit [NeZero L] in
/-- The translate of a flat configuration is flat. -/
theorem shift_flat {x : 𝕐} (hx : IsFlat (squareTorusPlaquettes L) x) :
    IsFlat (squareTorusPlaquettes L) (shift r x) := by
  rintro ⟨x, y⟩
  rcases r with ⟨a, b⟩
  have hh := hx ((a + 1) + x, (b + 1) + y)
  simp only [holonomy_squarePlaquette] at hh ⊢
  simpa [shift, add_assoc] using hh

omit [NeZero L] in
/-- The translate of `seed r i` is the configuration with the value `i false` on the horizontal
links that end in the column `0`, `i true` on the vertical links that end in the row `0`, and `1`
elsewhere. -/
theorem shift_seed (i : Bool → G) :
    shift r (seed r i) = windingConfig (i false) (i true) := by
  have he (x y : ZMod L) : x + 1 + y = x ↔ y + 1 = 0 := by
    rw [add_assoc, add_comm 1]
    simp
  funext e
  rcases e with ⟨v, b⟩
  cases b <;> simp [shift, seed, marked, windingConfig, he]

omit [NeZero L] in
/-- The translate of `field r u i` is the gauge transform of `windingConfig (i false) (i true)`
by the translate of `u`. -/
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
/-- The configuration `field r u i` does not change if `u` is multiplied on the right by
`(u r)⁻¹` and both windings are conjugated by `u r`. -/
theorem reroot (u : 𝒱 → G) (i : Bool → G) :
    field r u i = field r (fun v ↦ u v * (u r)⁻¹) (fun b ↦ u r * i b * (u r)⁻¹) := by
  funext e
  simp only [field, gaugeAct, seed]
  split <;> group

/-- Every flat configuration is `field r u i` for some gauge transformation `u` with `u r = 1`
and some windings `i`. -/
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
