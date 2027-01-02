/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ChannelDepth

/-!
# The necessary size of light cones in closed form

`HasUniformCodeBounds W g M` says that for every filter index `p ≥ 1` operators far from some cross
(a column and a row of links) are nearly scalar on `W`, states with short-range correlations have
small overlap with `W`, and `W` has a decoder on every region that contains a cross. The errors
decay in the relevant distance `r` like `exp (-(κ / (2 p)) r ^ (p / (p + 1)))`, with `κ` depending
only on `g` and `M`. Every `W` with `HasDressedCode W a b J h g M` has this property.
`Achieves Γ X Y F d` means that some nonadaptive protocol of depth at most `d` with gates in `Γ`,
that is, a circuit of trace preserving local maps in which no gate depends on an earlier outcome,
maps some normalized mixture of product states to a state of weight at least `F` in `Y`. The sites
may carry additional registers of any finite dimension. `Fan Γ a` means that every gate acts on at
most `a` sites, and `RangeBound Γ g t` that every gate has diameter at most `t`.

Let `HasUniformCodeBounds W g M`, `Y ⊆ W` and `Achieves Γ X Y F d`, where `X` is the system of the
links of the `L × L` torus. Put

    required L F = ⌊(1 - √(1 - F)) L⌋,

which is `L` for `F = 1`, and let `w = gridWidth (g / 4) M L` be the width of a thick cross on which
`W` has a decoder with the error `1 / (4 (1 + L) ^ 2)`. Then

* `required L F ≤ a ^ d w` if every gate acts on at most `a` sites; for `a = 2` this gives
  `⌈log₂ (required L F)⌉ ≤ d + ⌈log₂ w⌉`;
* `required L F ≤ 2 t d + w` if every gate has diameter at most `t`.

They follow from `(L - m) ^ 2 ≤ L ^ 2 (1 - (F - 4 ε))`
(`LGT.AbelianFields.HasUniformCodeBounds.channel_arity` and `channel_range`). With the chosen `ε`
the error changes the bound on the integer `m` by less than one.

## Main definitions

* `LGT.AbelianFields.gridError`, `LGT.AbelianFields.gridWidth`: the error `1 / (4 (1 + L) ^ 2)` and
  the width `w`.
* `LGT.AbelianFields.required`: the number `required L F`.

## Main results

* `LGT.AbelianFields.HasUniformCodeBounds.minimum_cone`,
  `LGT.AbelianFields.HasUniformCodeBounds.fan_depth`,
  `LGT.AbelianFields.HasUniformCodeBounds.minimum_reach`.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open ManyBody.Visibility ManyBody.Visibility.Dilation QuantumCircuit

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W Y : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {g M ε s F : ℝ} {r n d t a : ℕ}
  {Γ : QuantumCircuit.Geometry (TorusLink L L)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => TorusLink L L
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

/-- The decoder error `1 / (4 (1 + L) ^ 2)`. -/
def gridError (L : ℕ) : ℝ := 1 / (4 * (1 + L : ℝ) ^ 2)

theorem gridError_pos (L : ℕ) : 0 < gridError L := by unfold gridError; positivity

/-- The width of a thick cross with a decoder whose error is at most `1 / (4 (1 + L) ^ 2)`. -/
def gridWidth (s M : ℝ) (L : ℕ) := bufferWidth s M (gridError L) L

/-- The number `⌊(1 - √(1 - F)) L⌋`. -/
def required (L : ℕ) (F : ℝ) := ⌊(1 - Real.sqrt (1 - F)) * L⌋₊

/-- For `F = 1` the number is `L`. -/
@[simp] theorem required_one (L : ℕ) : required L 1 = L := by simp [required]

omit [NeZero L] in
/-- The number `required L F` increases with `F`. -/
theorem required_mono {E : ℝ} (h : E ≤ F) : required L E ≤ required L F := by
  unfold required
  gcongr

omit [NeZero L] in
/-- If `(L - n) ^ 2 ≤ L ^ 2 (1 - (F - 4 ε))` with `ε = 1 / (4 (1 + L) ^ 2)`, then
`⌊(1 - √(1 - F)) L⌋ ≤ n`. -/
theorem required_le (hc : Constraint L n (F - 4 * gridError L)) : required L F ≤ n := by
  let u := (1 + (L : ℝ))⁻¹
  have hu : 0 < u := by unfold u; positivity
  have he : 4 * gridError L = u ^ 2 := by unfold u gridError; field_simp
  have hr : Real.sqrt (1 - (F - 4 * gridError L)) ≤ Real.sqrt (1 - F) + u := by
    rw [Real.sqrt_le_iff, he]
    have hs := (Real.sqrt_le_iff.1 (le_refl (Real.sqrt (1 - F)))).2
    exact ⟨by positivity, by nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - F)) hu.le]⟩
  have hl : u * L < 1 := by
    rw [show u = (1 + (L : ℝ))⁻¹ from rfl, inv_mul_lt_iff₀ (by positivity), mul_one]
    linarith
  apply Nat.le_of_lt_succ
  change required L F < n + 1
  rw [required, Nat.floor_lt' (by omega), Nat.cast_add, Nat.cast_one]
  linarith only [hl, hc.scale, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) L)]

namespace HasUniformCodeBounds

/-- Let `Y ⊆ W` and `Achieves Γ X Y F d`. If every gate acts on at most `a` sites, then
`required L F ≤ a ^ d · gridWidth (g / 4) M L`. -/
theorem minimum_cone (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : Fan Γ a) :
    required L F ≤ a ^ d * gridWidth (g / 4) M L :=
  required_le (H.channel_arity hY hf h (gridError_pos L))

/-- Let `Y ⊆ W` and `Achieves Γ X Y F d`. If every gate acts on at most two sites, then
`⌈log₂ (required L F)⌉ ≤ d + ⌈log₂ (gridWidth (g / 4) M L)⌉`. -/
theorem fan_depth (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : Fan Γ 2) :
    Nat.clog 2 (required L F) ≤ d + Nat.clog 2 (gridWidth (g / 4) M L) := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
  exact (H.minimum_cone hY hf h).trans
    (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _))

/-- Let `Y ⊆ W` and `Achieves Γ X Y F d`. If every gate has diameter at most `t`, then
`required L F ≤ 2 t d + gridWidth (g / 4) M L`. -/
theorem minimum_reach (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : RangeBound Γ (linkGeometry L) t) :
    required L F ≤ 2 * (t * d) + gridWidth (g / 4) M L :=
  required_le (H.channel_range hY hf h (gridError_pos L))

end HasUniformCodeBounds

end LGT.AbelianFields

end
