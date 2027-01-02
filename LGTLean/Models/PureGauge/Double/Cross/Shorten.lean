/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.RecoverGauge

/-!
# Removing the windings from the marked links away from the centre of a cross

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

In the configuration `reduced r u i` each marked link `e` of the direction `b` carries
`i b * (u (dst e))⁻¹`. The map `(g, h) ↦ g⁻¹ * h`, applied to neighboring marked links of the same
direction, cancels the common factor `i b`. It is applied along the two chains of transverse links,
so that every marked link that does not start at `r` is replaced by its difference with the link one
position closer to `r`, and the two links at `r` are not changed. This gives `shortened r u i`.

With gates on pairs of links of the cross at distance at most `t ≥ 2 ^ k` this takes depth at most
`Chain.depth (L - 1) k = (L - 1) / 2 ^ k + 2 k` and at most `2 (2 (L - 1) - (L - 1) / 2 ^ k)` gates,
with quotients of natural numbers.

## Main definitions

* `LGT.QuantumDouble.Cross.leftDiff`: the difference `g⁻¹ * h`.

## Main results

* `LGT.QuantumDouble.Cross.shorten`: the circuit from `reduced` to `shortened`.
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

/-- The difference `x⁻¹ * y` of two group elements, with `(x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z`. -/
def leftDiff (G : Type) [Group G] : Chain.Difference G where
  sub x y := x⁻¹ * y
  cut x y := x⁻¹ * y
  sub_inj _ := fun _ _ h ↦ mul_left_cancel h
  cut_inj _ := fun _ _ h ↦ mul_left_cancel h
  cancel x y z := by simp [mul_assoc]

/-- The configurations `reduced r u i` and `shortened r u i` agree except on the marked links
that do not start at `r`. -/
theorem reduced_idle (u : 𝒱 → G) (i : Bool → G) {e : ℰ}
    (h : ¬(marked r e ∧ e.1 ≠ r)) : reduced r u i e = shortened r u i e := by
  by_cases he : e.1 = r
  · have hm : marked r e := by simp [marked, he]
    rw [reduced, ite_eq_left hm, shortened, ite_eq_left he]
  have hm : ¬marked r e := fun h' ↦ h ⟨h', he⟩
  rw [reduced, ite_eq_right hm, shortened, ite_eq_right he, residue, ite_eq_right hm,
    lifted_unmarked hm]

variable [Fintype G] [DecidableEq G]

variable (G) in
/-- For `2 ^ k ≤ t`, a circuit on the cross of depth at most `Chain.depth (L - 1) k` with at most
`2 * Chain.work (L - 1) k` gates maps `reduced r u i` to `shortened r u i` for all `u` and `i`. -/
theorem shorten (hΓ : HasBlocks Γ (Pair (allowed r t))) (ht : 2 ^ k ≤ t) :
    ∃ F : 𝕐 → 𝕐, Localized Γ (region r) (Chain.depth (L - 1) k)
      (2 * Chain.work (L - 1) k) F ∧
      ∀ (u : 𝒱 → G) i, F (reduced r u i) = shortened r u i := by
  obtain ⟨F, hc, he⟩ := (bar_allowed r ht).localized hΓ (leftDiff G) (fun _ ↦ id)
    (fun _ _ _ ↦ bar_mem ..)
  rw [Fintype.card_bool] at hc
  refine ⟨F, hc, fun u i ↦ ?_⟩
  funext e
  by_cases hx : marked r e ∧ e.1 ≠ r
  · obtain ⟨b, j, hj, rfl⟩ := bar_other hx.1 hx.2
    rw [he.set _ b j (mem_range.2 hj), shortened, ite_eq_right hx.2,
      residue, ite_eq_left hx.1, bar_step]
    have hb (j : ℕ) : (bar r b j).2 = !b := rfl
    simp [reduced, bar_marked, Chain.Difference.edge, leftDiff, Chain.operand, mul_assoc, hb]
  rw [he.keep, reduced_idle _ _ hx]
  intro b j hj eq
  subst e
  exact hx ⟨bar_marked .., axis_ne r b (mem_range.1 hj)⟩

end LGT.QuantumDouble.Cross

end
