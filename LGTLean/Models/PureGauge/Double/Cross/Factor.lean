/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Program
import LGTLean.Models.PureGauge.Double.Cross.Flat
import LGTLean.Net.Readout.Exact

/-!
# A common factor of all ground states after reading the windings

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Fix a vertex `r`. The cross `region r` consists of the `4 L - 2` links that start
in the column or in the row of `r`. At the vertex `axis r b j`, which is `j` steps below `r` for
`b = true` and `j` steps to the left of `r` for `b = false`, start the longitudinal link
`line r b j` in the direction of the axis and the transverse link `bar r b j`. The transverse links
are called marked; both links at `r` are among them (`LGTLean.Models.PureGauge.Double.Cross.Axes`).
Let `u` be a gauge transformation with `u r = 1` and `i : Bool → G`. The configuration `field r u i`
is the gauge transform by `u` of the one with the value `i b` on the marked links of the direction
`b` and `1` on all others. The elements `i false` and `i true` are called the windings. The ground
space of the quantum double of a finite group `G` (`LGT.GroupElement.doubleCode`) consists of the
functions of the configurations `links → G` that are gauge invariant and vanish unless the product
around every plaquette is `1`.

Let `U` be a unitary operator on the links of the cross that maps the basis vector of `field r u i`
to that of `visible r u i` for all `i` and all `u` with `u r = 1`
(`LGT.QuantumDouble.Cross.Extracts r U`). The configuration `visible r u i` has the windings `i` on
the two links `tips r` at `r` and depends only on `u` elsewhere. Then for every ground state `v`

    (U v) (i, y) = v (seed r i) * χ y,

where `i` is the configuration on the two links at `r`, `y` the one on all other links, `seed r i`
the configuration with the windings `i` and trivial gauge transformation, and `χ` the indicator
function of the set of the `y` that occur for some `u` (`rest r`). So `χ` is a factor of `U v` that
is the same for all ground states.

## Main results

* `LGT.QuantumDouble.Cross.Extracts.factor`: the product formula.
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

/-- The two links that start at `r`. -/
def tips (r : 𝒱) : Finset ℰ := {(r, false), (r, true)}

omit [NeZero L] in
theorem mem_tips {e : ℰ} : e ∈ tips r ↔ e.1 = r := by
  rcases e with ⟨v, b⟩
  cases b <;> simp [tips]

/-- The two links that start at `r` belong to the cross at `r`. -/
theorem tips_subset (r : 𝒱) : tips r ⊆ region r := by
  intro e he
  exact mem_region.2 (.inl (congrArg Prod.fst (mem_tips.1 he)))

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝒜" => RegionConfig 𝕏 (tips r)
local notation "𝒝" => ComplConfig 𝕏 (tips r)
local notation "𝒆" => cutEquiv 𝕏 (tips r)

/-- The values of a configuration on the two links at `r`, indexed by the direction of the link. -/
def labels (a : 𝒜) (b : Bool) : G := a ⟨(r, b), mem_tips.2 rfl⟩

/-- The configuration `y` of the links that do not start at `r` is the residue of some gauge
transformation `u` with `u r = 1`. -/
def Ready (y : 𝒝) : Prop :=
  ∃ u : 𝒱 → G, u r = 1 ∧ ∀ e : {e // e ∉ tips r}, y e = residue r u e

/-- The values of `visible r u i` off `r` are the residue of `u`. -/
theorem ready_visible (u : 𝒱 → G) (h : u r = 1) (i : Bool → G) :
    Ready (𝒆 (visible r u i)).2 := by
  refine ⟨u, h, fun e ↦ ?_⟩
  exact ite_eq_right (mt mem_tips.2 e.property)

/-- A configuration whose values off `r` are a residue is `visible r u i` for some `u` with
`u r = 1`, with its own values at `r` as the windings `i`. -/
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
/-- The indicator function of the residues, as a vector, not normalized, on the links that do
not start at `r`. -/
def rest (r : 𝒱) : EuclideanSpace ℂ (ComplConfig 𝕏 (tips r)) :=
  WithLp.toLp 2 fun y ↦ if Ready y then 1 else 0

omit [Fintype G] [DecidableEq G] in
/-- The vector `rest r` is not zero. -/
theorem rest_ne (r : 𝒱) : rest (G := G) r ≠ 0 := by
  let v : 𝕐 := visible r 1 1
  have h : Ready ((cutEquiv 𝕏 (tips r)) v).2 := ready_visible _ rfl _
  intro he
  have he' := congrArg (fun w : EuclideanSpace ℂ (ComplConfig 𝕏 (tips r)) ↦
    w ((cutEquiv 𝕏 (tips r)) v).2) he
  have h1 : rest r ((cutEquiv 𝕏 (tips r)) v).2 = (1 : ℂ) := ite_eq_left h
  exact one_ne_zero (h1.symm.trans he')

/-- If `U` has the property `Extracts r` and `v` is a ground state, then the value of `U v` at
`y` is `v (seed r i) * rest r y'`, where `i` are the values of `y` on the two links at `r`
and `y'` its values on all other links. -/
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
