/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.TwoFieldDuality

/-!
# The phases of the toric code in two fields

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e`, `b, J > 0`, on the space of all states of
the links of the `L × L` torus (`LGT.Z2.twoFieldHamiltonian`). For fixed `b` and `J` let
`LGT.Z2.orderRegion b J` be the set of the points `(κ, h)` with topological order
(`LGT.Z2.HasTwoFieldOrder`: four levels with energies within `C e^{-cL}` of each other, and a gap
above them that is uniform in `L`).

`LGT.Z2.exists_twoFieldPhases` — with the critical value `l` of the `ℤ₂` gauge theory

* the region contains the segments `h = 0`, `0 ≤ κ < l b / 2` and `κ = 0`, `0 ≤ h < l J / 2`;
* for `√(κ² + h²) > 96 e (b + J)` there is one ground state with a gap of at least `√(κ² + h²)` on
  every torus (`LGT.Z2.HasUniqueGap`), and the point is not in the region;
* the exchange `(κ, h) ↦ (h, κ)` maps the region for `(b, J)` to that for `(J, b)`;
* every connected set of parameters with a point in the region and a point in strong fields contains
  a point of the boundary of the region.

**What is not proved here.** The region is that of a property of the four lowest levels. It is not
proved that the gap closes at a point of its boundary, nor that a ground-state energy is singular
there. That a point with `κ, h > 0` is in the region is not proved in this file either; see
`LGT.Z2.exists_twoFieldOrder_of_shells`.
-/

open Set

noncomputable section

namespace LGT.Z2

/-- The points `(κ, h)` with topological order. -/
def orderRegion (b J : ℝ) : Set (ℝ × ℝ) := {p | HasTwoFieldOrder p.1 b J p.2}

theorem mem_orderRegion {b J : ℝ} {p : ℝ × ℝ} :
    p ∈ orderRegion b J ↔ HasTwoFieldOrder p.1 b J p.2 := Iff.rfl

/-- The exchange of the two fields. -/
theorem swap_mem_orderRegion {b J : ℝ} {p : ℝ × ℝ} :
    p.swap ∈ orderRegion J b ↔ p ∈ orderRegion b J := hasTwoFieldOrder_dual_iff

/-- **The topological order is lost on every way to the strong fields.** -/
theorem inter_frontier_orderRegion_nonempty {b J : ℝ} (hb : 0 ≤ b) (hJ : 0 ≤ J)
    {S : Set (ℝ × ℝ)} (hS : IsPreconnected S) {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S)
    (h1 : p ∈ orderRegion b J) (h2 : 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) :
    (S ∩ frontier (orderRegion b J)).Nonempty := by
  have hq' : q ∉ orderRegion b J := fun h3 ↦
    not_hasTwoFieldOrder_of_lt (by rwa [abs_of_nonneg hb, abs_of_nonneg hJ]) h3
  by_contra hcon
  have hmem : ∀ x ∈ S, x ∈ interior (orderRegion b J) ∨ x ∈ (closure (orderRegion b J))ᶜ :=
    fun x hx ↦ by
      by_contra h3
      rw [not_or, mem_compl_iff, not_not] at h3
      exact hcon ⟨x, hx, h3.2, h3.1⟩
  obtain ⟨x, -, hx, hx'⟩ := hS _ _ isOpen_interior isClosed_closure.isOpen_compl hmem
    ⟨p, hp, (hmem p hp).resolve_right fun h3 ↦ h3 (subset_closure h1)⟩
    ⟨q, hq, (hmem q hq).resolve_left fun h3 ↦ hq' (interior_subset h3)⟩
  exact hx' (subset_closure (interior_subset hx))

/-- **The phases of the toric code in two fields.** See the module docstring, also for what is not
proved. -/
theorem exists_twoFieldPhases : ∃ l : ℝ, 0 < l ∧
    (∀ {κ b : ℝ}, 0 < κ → 0 < b → (HasTopologicalOrder κ b ↔ κ < l * b / 2)) ∧
    ∀ {b J : ℝ}, 0 < b → 0 < J →
      Ico 0 (l * b / 2) ×ˢ {0} ⊆ orderRegion b J ∧
      {0} ×ˢ Ico 0 (l * J / 2) ⊆ orderRegion b J ∧
      (∀ p : ℝ × ℝ, 96 * Real.exp 1 * (b + J) < √(p.1 ^ 2 + p.2 ^ 2) →
        HasUniqueGap p.1 b J p.2 (√(p.1 ^ 2 + p.2 ^ 2)) ∧ p ∉ orderRegion b J) ∧
      (∀ p : ℝ × ℝ, p.swap ∈ orderRegion J b ↔ p ∈ orderRegion b J) ∧
      ∀ S : Set (ℝ × ℝ), IsPreconnected S → (S ∩ orderRegion b J).Nonempty →
        (∃ q ∈ S, 96 * Real.exp 1 * (b + J) < √(q.1 ^ 2 + q.2 ^ 2)) →
          (S ∩ frontier (orderRegion b J)).Nonempty := by
  obtain ⟨l, hl, h1, h2, h3⟩ := exists_twoFieldOrder_axes
  refine ⟨l, hl, h1, fun {b J} hb hJ ↦ ⟨?_, ?_, fun p hp ↦ ?_, fun p ↦ swap_mem_orderRegion,
    fun S hS ⟨p, hp, hp'⟩ ⟨q, hq, hq'⟩ ↦
      inter_frontier_orderRegion_nonempty hb.le hJ.le hS hp hq hp' hq'⟩⟩
  · rintro ⟨κ, h⟩ ⟨h4, h5⟩
    obtain rfl : h = 0 := h5
    exact h2 h4.1 hb hJ h4.2
  · rintro ⟨κ, h⟩ ⟨h4, h5⟩
    obtain rfl : κ = 0 := h4
    exact h3 hb hJ h5.1 h5.2
  · have h4 : 96 * Real.exp 1 * (|b| + |J|) < √(p.1 ^ 2 + p.2 ^ 2) := by
      rwa [abs_of_pos hb, abs_of_pos hJ]
    exact ⟨hasUniqueGap_of_lt h4, not_hasTwoFieldOrder_of_lt h4⟩

end LGT.Z2

end
