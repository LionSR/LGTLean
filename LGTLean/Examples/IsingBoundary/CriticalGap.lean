/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.CriticalFace
import LGTLean.Examples.IsingBoundary.OddGap
import LGTLean.Examples.Z2Square.CriticalPoint

/-!
# An inverse-polynomial lower bound at and above the sharp transition

The two estimates are inside the even and the odd spin subspaces of
the untwisted periodic quantum Ising matrix. No lower bound is claimed
for the separation between the two lowest energies of opposite parity.
The side length can have either parity.

The exponent 38 comes from a lower bound of order L⁻¹⁶ at a free
temporal face, the two powers of this bound in the routing comparison,
and the remaining factor L⁶. This argument uses only finite-volume
estimates and the sharp threshold proved in LGTLean.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (HasFiniteCriterion pairCharge)

variable {a β : ℝ}

/-- A lower bound on even axial separations at a free temporal face
gives both internal spacings, on one torus at a time. -/
theorem both_gaps_of_boundary {L : ℕ} [NeZero L] {b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 ≤ c) (hc' : c ≤ 1)
    {i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)}
    (hi : ∀ j, (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues j ≤
      (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues i)
    (h : ∀ r : ℕ, 1 ≤ r → 4 * r + 1 ≤ L →
      c / (L : ℝ) ^ 16 ≤ boundaryAmplitude
        ((isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenfunction i)
        (pairCharge 0 (Pi.single 0 (2 * r)))) :
    let d := a * (a / (a + 4 * b)) * (c * (a / (a + 4 * b)) ^ 2) ^ 2 / 24 / (L : ℝ) ^ 38
    HasEvenGap L a b d ∧ HasGapAboveOdd L a b d := by
  intro d
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  let k := c / (L : ℝ) ^ 16
  have hk : k ≤ 1 := (div_le_self hc (one_le_pow₀ hL)).trans hc'
  have hp := axis_of_constant_face ha hb hk hi fun r hr hr' ↦ by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using h r hr hr'
  have he : d = a * (a / (a + 4 * b)) * (k * (a / (a + 4 * b)) ^ 2) ^ 2 / (24 * (L : ℝ) ^ 6) := by
    unfold d k
    field_simp
  rw [he]
  have hk₀ : 0 ≤ k := by unfold k; positivity
  exact ⟨hasEvenGap_of_axis ha hb (by positivity) hi hp,
    hasGapAboveOdd_of_axis ha hb (by positivity) hi hp⟩

/-- Explicit bound using only failure of the criterion at every larger
electric coupling. This also covers the critical point itself. -/
theorem both_gaps_of_failure_above (ha : 0 < a) (hβ : β < 0)
    (hno : ∀ y, a < y → ¬ HasFiniteCriterion y β) (L : ℕ) [NeZero L] :
    let b := -(2 * β)
    let c := 1 / (65536 * (8 * (1024 + (a + 1))) ^ 2)
    let d := a * (a / (a + 4 * b)) * (c * (a / (a + 4 * b)) ^ 2) ^ 2 / 24 / (L : ℝ) ^ 38
    HasEvenGap L a b d ∧ HasGapAboveOdd L a b d := by
  intro b c d
  have hb : 0 < b := by unfold b; linarith
  have hc : c ≤ 1 := by
    have hu : 1 ≤ (8 * (1024 + (a + 1))) ^ 2 := one_le_pow₀ (by linarith)
    unfold c
    rw [div_le_one (by positivity)]
    exact one_le_mul_of_one_le_of_one_le (by norm_num) hu
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b).eigenvalues
  apply both_gaps_of_boundary ha hb (by unfold c; positivity) hc hi
  intro r hr hr'
  unfold c
  rw [div_div]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using critical_face ha hβ (lt_add_one a) hno hi hr hr'

/-- On the complement of the topologically ordered regime, including
the transition, both parity-restricted spacings are inverse polynomial. -/
theorem gaps_without_topological_order (ha : 0 < a) (hβ : β < 0)
    (h : ¬ Z2.HasTopologicalOrder a (2 * |β|)) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
      HasEvenGap L a (2 * |β|) (c / (L : ℝ) ^ 38) ∧
      HasGapAboveOdd L a (2 * |β|) (c / (L : ℝ) ^ 38) := by
  obtain ⟨l, _, hl⟩ := Z2.exists_topologicalOrder_iff
  have he : l * |β| ≤ a := le_of_not_gt fun h' ↦ h ((hl ha hβ).1.mpr h')
  have hno (y : ℝ) (hy : a < y) : ¬ HasFiniteCriterion y β := fun hc ↦
    (hc.hasBoundedEnergy (ha.trans hy).le hβ).not_hasLinearEnergyLimit
      (((hl (ha.trans hy) hβ).2.2 (he.trans_lt hy)).2)
  rw [abs_of_neg hβ, mul_neg]
  refine ⟨_, ?_, fun L _ ↦ both_gaps_of_failure_above ha hβ hno L⟩
  have hb : 0 < -(2 * β) := by linarith
  positivity

/-- The parameter locating both internal estimates is the parameter
of the sharp topological-order theorem, with the same normalization. -/
theorem exists_sharp_internal_gaps : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (Z2.HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (l * |β| ≤ a → ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L],
      HasEvenGap L a (2 * |β|) (c / (L : ℝ) ^ 38) ∧
      HasGapAboveOdd L a (2 * |β|) (c / (L : ℝ) ^ 38)) := by
  obtain ⟨l, h, hl⟩ := Z2.exists_topologicalOrder_iff
  exact ⟨l, h, fun ha hβ ↦ ⟨(hl ha hβ).1, fun h' ↦ gaps_without_topological_order ha hβ
    fun hu ↦ h'.not_gt ((hl ha hβ).1.mp hu)⟩⟩

end LGT.Ising.Boundary
