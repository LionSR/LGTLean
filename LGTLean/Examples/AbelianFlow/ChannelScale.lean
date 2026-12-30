/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.ChannelDepth

/-!
# Rounding away the decoder error in the necessary length

Choosing a single inverse-square accuracy for every target weight
changes the real-valued cone requirement by strictly less than one
lattice spacing. Thus the floor of the zero-error requirement
survives intact, including its full value for exact preparation.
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

/-- Decoder accuracy at which the lattice rounding absorbs the loss. -/
def gridError (L : ℕ) : ℝ := 1 / (4 * (1 + L : ℝ) ^ 2)

theorem gridError_pos (L : ℕ) : 0 < gridError L := by unfold gridError; positivity

/-- Width at the one common precision. -/
def gridWidth (s M : ℝ) (L : ℕ) := bufferWidth s M (gridError L) L

/-- Required number of distinct coordinates at weight `F`. -/
def required (L : ℕ) (F : ℝ) := ⌊(1 - Real.sqrt (1 - F)) * L⌋₊

@[simp] theorem required_one (L : ℕ) : required L 1 = L := by simp [required]

omit [NeZero L] in
theorem required_mono {E : ℝ} (h : E ≤ F) : required L E ≤ required L F := by
  unfold required
  gcongr

omit [NeZero L] in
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

theorem minimum_cone (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : Fan Γ a) :
    required L F ≤ a ^ d * gridWidth (g / 4) M L :=
  required_le (H.channel_arity hY hf h (gridError_pos L))

/-- Binary depth can lose at most the binary logarithm of the buffer width. -/
theorem fan_depth (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : Fan Γ 2) :
    Nat.clog 2 (required L F) ≤ d + Nat.clog 2 (gridWidth (g / 4) M L) := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2), pow_add]
  exact (H.minimum_cone hY hf h).trans
    (Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem minimum_reach (H : HasUniformCodeBounds W g M)
    (hY : Y ≤ W) (hf : Achieves Γ 𝕏 Y F d) (h : RangeBound Γ (linkGeometry L) t) :
    required L F ≤ 2 * (t * d) + gridWidth (g / 4) M L :=
  required_le (H.channel_range hY hf h (gridError_pos L))

end HasUniformCodeBounds

end LGT.AbelianFields

end
