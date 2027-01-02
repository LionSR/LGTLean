/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.DensityCorner

/-!
# A corner of the ground-state energy for a compact gauge group

Let `G` be a compact group with a countable base and the normalized Haar measure `μ`, for instance
`SU(N)` with a fixed `N`, and `B ⊆ G` an open set that contains `1` and is invariant under
conjugation and inversion. On `L²` of the links of the torus `(ℤ/L)^d`, `d ≥ 2`, let

`H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

be the energy in two fields of `LGTLean/Models/PureGauge/CompactTwoField.lean`: `P_e` is the average
over `U_e`, `R_v` that over the gauge transformations at `v`, and `Q_p` and `P'_e` are the
projections on the functions that vanish unless the holonomy of `p`, or `U_e`, is in `B`. Let
`e(h)` be the limit of the lowest energy per vertex (`LGT.CompactGroup.IsCompactDensity`).

`LGT.CompactGroup.exists_compact_corner`: **if `μ(B)` is at most a number that depends on `d`, on
the quotients of the couplings and on `ε` only, then `e` has one corner `h_c`**: all slopes of `e`
before `h_c` are at least `d (1 - ε)`, and all slopes after it at most `d ε`. The place of the
corner is known up to `4 √μ(B) (d a + J) / d`.

An infinite compact Hausdorff group has such sets `B` of arbitrarily small measure
(`LGT.CompactGroup.exists_small_ball`). So for every such group, for instance `SU(2)`, there are
Hamiltonians of this kind for which the energy of the infinite system has a corner in `h`
(`LGT.CompactGroup.exists_corner_of_infinite`). The group is fixed.

*Proof.* This is `LGT.CompactGroup.exists_class_corner` for `ν = 1`, since `1 - ν*_e` is then the
projection `1 - P_e` (`LGT.CompactGroup.densityTwoFieldForm_one`).

**What is not proved.** The electric term is a sum of projections, not the Casimir operator, and the
term of the plaquettes is not that of Wilson. The sets `B` must have a small measure, and the bound
is not computed. Nothing is said on gaps, on states, or on a continuum limit.
-/

open MeasureTheory Finset Function Filter
open scoped Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

variable {d : ℕ}

/-- **A corner of the energy for a compact gauge group.** Let `d ≥ 2`, `0 < ε ≤ 1/4`, and let `K`
bound `a` and `J` by the least of `a`, `b`, `J`. There is `θ > 0` such that for every compact group
`G` with a countable base, every open set `B` with `1 ∈ B` and `μ(B) ≤ θ` that is invariant under
conjugation and inversion, and the lowest energy `e h` per vertex in the limit of large tori, there
is one `h_c > 0` with `|h_c - h*| ≤ 4 √μ(B) (d a + J) / d`,
`d h* = d a + J - min (d a) (d(d-1)/2 b)`, such that all slopes of `e` before `h_c` are at least
`d (1 - ε)` and all slopes after it at most `d ε`. See the module docstring. -/
theorem exists_compact_corner (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G), IsBall B →
      μ.real B ≤ θ → ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
      ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsCompactDensity μ B d a b J h (e h)) → ∃ h_c : ℝ, 0 < h_c ∧
        |h_c - (d * a + J - min (d * a) (squaresPerVertex d * b)) / d| ≤
          4 * √(μ.real B) * (d * a + J) / d ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) := by
  obtain ⟨θ, hθ, H⟩ := exists_class_corner hd K hε hε4
  refine ⟨θ, hθ, fun G _ _ _ _ _ _ _ μ _ _ B hB hμ a b J ha hb hJ hK e he ↦ ?_⟩
  obtain ⟨c, hc, h1, h2⟩ := H G μ B hB 1 (by rwa [one_mul]) (fun _ ↦ 1) isClassDensity_one
    (fun _ ↦ by simp) a b J ha hb hJ hK e fun h hh ↦ isClassEnergyDensity_one.2 (he h hh)
  refine ⟨c, hc, h1.trans_eq ?_, h2⟩
  rw [one_mul]
  ring

/-- **Every infinite compact group has Hamiltonians with a corner of the energy.** Let `G` be an
infinite compact group with a countable base, for instance `SU(2)`, `d ≥ 2`, `0 < ε ≤ 1/4`, and `K`
a number. There is an open set `B` around `1`, invariant under conjugation and inversion, such that
for all couplings with `max a J ≤ K min a b J` the lowest energy per vertex `e h` of the infinite
system exists and has one corner `h_c > 0`: its slopes are at least `d (1 - ε)` before `h_c`
and at most `d ε` after it. -/
theorem exists_corner_of_infinite (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T1Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Infinite G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] : ∃ B : Set G, IsBall B ∧
      ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
      ∃ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsCompactDensity μ B d a b J h (e h)) ∧ ∃ h_c : ℝ, 0 < h_c ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) := by
  obtain ⟨θ, hθ, H⟩ := exists_compact_corner hd K hε hε4
  obtain ⟨B, hB, hμ⟩ := exists_small_ball μ hθ
  refine ⟨B, hB, fun a b J ha hb hJ hK ↦ ?_⟩
  have h1 : ∀ h : ℝ, ∃ x, 0 ≤ h → IsCompactDensity μ B d a b J h x := fun h ↦ by
    by_cases hh : 0 ≤ h
    · obtain ⟨x, hx⟩ := exists_compactEnergyDensity (μ := μ) hB.isOpen.measurableSet
        (by omega : d ≠ 0) ha.le hb.le hJ.le hh
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h2 ↦ absurd h2 hh⟩
  choose e he using h1
  obtain ⟨c, hc, -, h2, h3⟩ := H G μ B hB hμ a b J ha hb hJ hK e he
  exact ⟨e, he, c, hc, h2, h3⟩

end LGT.CompactGroup

end
