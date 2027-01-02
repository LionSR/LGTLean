/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Bell
import LGTLean.Gauge.Lattices.TorusTrees
import LGTLean.Models.PureGauge.Double.Coordinates

/-!
# The inner product of ground states in terms of the two windings

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`.

The configuration `windingConfig a b` has the value `a` on the horizontal links that end in the
column `0`, `b` on the vertical links that end in the row `0`, and `1` elsewhere. A ground state `x`
is determined by its values on these configurations, `seamValues x (a, b) = x (windingConfig a b)`,
and for two ground states

    ⟨x, y⟩ = |G| ^ (L² - 1) * ⟨seamValues x, seamValues y⟩.

The factor is the number of configurations on a spanning tree. For a pair `(a, b)` of central
elements of `G` it follows that some normalized ground state has the squared overlap
`|G| ^ (-(L² - 1))` with the basis vector of `windingConfig a b`.

## Main definitions

* `LGT.QuantumDouble.seamValues`.

## Main results

* `LGT.QuantumDouble.inner_seams`, `LGT.QuantumDouble.norm_seams`: the inner product and the norm.
* `LGT.QuantumDouble.central_attains`: the overlap with a basis vector.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus LGT.QuantumDouble.TreeRegisters
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type*} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable {x y : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}

/-- The values of `x` on the configurations `windingConfig a b`, as a vector indexed by the pairs
`(a, b)`. -/
def seamValues (x : 𝓚) : EuclideanSpace ℂ (G × G) :=
  WithLp.toLp 2 fun i ↦ x (windingConfig i.1 i.2)

/-- The inner product of two ground states is `|G| ^ (L² - 1)` times the inner product of their
values on the configurations `windingConfig a b`. -/
theorem inner_seams (hx : x ∈ 𝓦) (hy : y ∈ 𝓦) :
    ⟪x, y⟫_ℂ = (Fintype.card G : ℂ) ^ (L ^ 2 - 1) * ⟪seamValues x, seamValues y⟫_ℂ := by
  obtain ⟨r⟩ := reader_exists (tree_weave (Equiv.refl (ZMod L)) 0 false)
  have hh := (r.form (mem_doubleCode.1 hy)).dot (r.form (mem_doubleCode.1 hx))
  rw [card_regionConfig (X := 𝕏), prod_const, r.cut.size, Nat.cast_pow] at hh
  exact hh

/-- The squared norm of a ground state is `|G| ^ (L² - 1)` times the sum of the squares of its
absolute values on the configurations `windingConfig a b`. -/
theorem norm_seams (hx : x ∈ 𝓦) :
    ‖x‖ ^ 2 = (Fintype.card G : ℝ) ^ (L ^ 2 - 1) * ‖seamValues x‖ ^ 2 := by
  have hh := inner_seams hx hx
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hh
  apply Complex.ofReal_injective
  push_cast
  simpa using hh

/-- For every pair `i` of central elements of `G` there is a normalized ground state whose squared
overlap with the basis vector of `windingConfig i.1 i.2` is `|G| ^ (-(L² - 1))`. -/
theorem central_attains (i : G × G) (hi : ∀ k : G, Commute k i.1 ∧ Commute k i.2) :
    ∃ x ∈ 𝓦, ‖x‖ = 1 ∧ ‖⟪x, EuclideanSpace.single (windingConfig i.1 i.2) 1⟫_ℂ‖ ^ 2 =
      ((Fintype.card G : ℝ) ^ (L ^ 2 - 1))⁻¹ := by
  let f : G × G → ℂ := Pi.single i (1 : ℂ)
  have hf : IsLogical f := by
    refine ⟨fun j hj ↦ ?_, fun k j ↦ ?_⟩
    · have he : j = i := Classical.byContradiction fun h ↦ hj (Pi.single_eq_of_ne h _)
      exact he.symm ▸ (hi i.1).2
    have he : (k * j.1 * k⁻¹, k * j.2 * k⁻¹) = i ↔ j = i := by
      have he : (k * i.1 * k⁻¹, k * i.2 * k⁻¹) = i := by
        rw [(hi k).1.eq, (hi k).2.eq]
        simp
      constructor
      · intro h
        have h1 := h.trans he.symm
        simpa only [Prod.ext_iff, mul_left_inj, mul_right_inj] using h1
      exact fun h ↦ h.symm ▸ he
    simp only [f, Pi.single_apply, he]
  obtain ⟨u, hu, he⟩ := hf.exists_ground L
  let z : 𝓚 := WithLp.toLp 2 u
  have hz : z ∈ 𝓦 := mem_doubleCode.2 hu
  have h1 : seamValues z = EuclideanSpace.single i 1 :=
    WithLp.ofLp_injective 2 (funext he)
  have hn := norm_seams hz
  rw [h1, PiLp.norm_single, norm_one, one_pow, mul_one] at hn
  have hne : z ≠ 0 := by
    intro h
    have ho : z (windingConfig i.1 i.2) = 1 := by simpa [f, z] using he i
    simp [h] at ho
  refine ⟨_, (𝓦).smul_mem (‖z‖ : ℂ)⁻¹ hz, by simp [norm_smul, hne], ?_⟩
  rw [EuclideanSpace.inner_single_right]
  have ho : z (windingConfig i.1 i.2) = 1 := by simpa [f, z] using he i
  simp [ho, inv_pow, hn]

end LGT.QuantumDouble

end
