/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianPlane.ConfinedState
import LGTLean.Examples.LargeAbelianBadChains
import LGTLean.Examples.StaticChargePotential

/-!
# The two phases of the gauge theory of a large finite abelian group

`LGT.AbelianPotts.exists_phase_diagram`: for every finite abelian gauge group `G` of large order, in
two space dimensions, there is one ratio `λ` such that the theory
`a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, on the periodic `L × L` lattices has

* **for `a < λ b` topological order**: `|G|²` nearly equal lowest levels, one for each electric flux
  through the two cycles of the torus, and a gap above them, **and static charges are free**: two
  of them cost at most an energy `C`, for all distances and all large tori;
* **for `a > λ b` one ground state, a gap, a string tension and confinement of static charges**:
  there is one lowest gauge-invariant level, all other gauge-invariant levels are higher by at least
  a number that does not depend on the size, those with electric flux around the torus by at least
  `σ L`, and two static charges at the distance `r` cost at least the energy `σ' r - C`.

**On both sides the infinite plane has one gapped state as the limit**, if an energy `J > 0` of the
charges is added: for `a < λ b` it is the limit of all `|G|²` lowest levels of the tori, for
`a > λ b` that of the ground states. The limit is that of the means of all quasi-local operators.

None of the properties on the torus holds on the other side: there is no topological order and no
bound for the energy of two charges on the second side, and on the first one neither a string
tension, nor a linear potential, nor a uniform gap above the lowest level. (The lowest
gauge-invariant level itself is simple on every torus, for all `a > 0`:
`LGT.GroupElement.IsGroundState.eq_smul`.) **The energy per plaquette has a corner as a function of
`b` exactly where the phases meet**, at `b = a / λ`: the transition is of first order in this
sense.

*Proof.* On the second side the input is that chains of bad cells decay in the dual random clusters
(`LGT.AbelianPotts.exists_badDecays`). It gives the string tension
(`LGT.AbelianPotts.hasStringTension_of_badDecays`), and with `LGT.SpaceTime.BadDecays.rejoinedAgree`
the ground state and the gap (`LGT.AbelianPotts.hasUniqueGroundState_of_badDecays`), and the linear
potential (`LGT.AbelianPotts.hasLinearPotential_of_badDecays`). The bounded potential on the first
side is `LGT.AbelianPotts.HasTopologicalOrder.hasBoundedPotential`. The states of the plane are in
`LGTLean/Examples/AbelianPlane/PlaneState.lean` and
`LGTLean/Examples/AbelianPlane/ConfinedState.lean`. The corner is
`LGT.AbelianPotts.exists_corner_eq_end`; its ratio is the same one, since there is topological order
on one side of it only.

The energy of two static charges at the distance `r` is at most `2 a r` above the lowest one on
every torus and for all `a, b > 0` (`LGT.AbelianPotts.exists_charged_energy_le`), so for `a > λ b`
the potential is linear from both sides.

**Not covered.** The point `a = λ b`; how `σ`, `σ'` and the gap depend on the couplings; the limits
of the energy of two static charges, divided by the distance for `a > λ b`, and itself for
`a < λ b`; other ground states of the infinite plane than the limits of the levels on the tori;
groups that are not abelian, and three space dimensions. The electric term is the projection on
zero flux, not a Casimir operator. The order from which on the theorem holds is not computed, and
the conditions of the proof (`LGT.HistoryCells.IsLargeOrder`) are met only by very large ones,
beyond `10^12900` by a rough estimate.
-/

open Filter Topology

noncomputable section

namespace LGT.AbelianPotts

open GroupElement

/-- **The phase diagram for finite abelian gauge groups of large order**, in two space dimensions.
There is one `λ > 0` with `|2 λ - 1| ≤ 4 / √|G|` such that for all `a, b > 0`:

* if `a < λ b`, there is topological order, the energy of two static charges is bounded, all levels
  have one limit on the infinite plane, a state with a gap, for every energy `J > 0` of the
  charges; and there is no string tension and no uniform gap above the lowest gauge-invariant
  level, since the distances of the `|G|²` lowest levels tend to zero;
* if `a > λ b`, there are one ground state with a gap, a string tension and a linear potential of
  two static charges, the ground states have one limit on the infinite plane, a state with a gap,
  for every energy `J > 0` of the charges; and there is no topological order;
* for every `a` the lowest energy per plaquette of the gauge-invariant states has a limit `e(b)` for
  `L → ∞`, and `e` is not differentiable at `b = a / λ`. The lowest energy exists on every torus
  and is unique (`LGT.GroupElement.exists_isGroundState`,
  `LGT.GroupElement.IsGroundState.energy_unique`).

The other statements are for the periodic `L × L` lattices. The gap, the string tension and the
sizes from which on the statements hold depend on `G`, `a` and `b`, but not on the size of the
torus. See `LGT.AbelianPotts.HasTopologicalOrder`, `LGT.AbelianPotts.HasUniqueGroundState`,
`LGT.AbelianPotts.HasStringTension`, `LGT.AbelianPotts.HasBoundedPotential`,
`LGT.AbelianPotts.HasLinearPotential`, `LGT.AbelianPotts.HasPlaneState` and
`LGT.AbelianPotts.HasConfinedPlaneState`. -/
theorem exists_phase_diagram : ∃ q₀ : ℕ, ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G],
    q₀ ≤ Fintype.card G → ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      (∀ a b : ℝ, 0 < a → 0 < b →
        (a < lam * b → HasTopologicalOrder G a b ∧ HasBoundedPotential G a b ∧
          (∀ J, 0 < J → HasPlaneState G a b J) ∧ ¬HasUniqueGroundState G a b ∧
            ¬HasStringTension G a b ∧ ¬HasLinearPotential G a b) ∧
        (lam * b < a → HasUniqueGroundState G a b ∧ HasStringTension G a b ∧
          HasLinearPotential G a b ∧ (∀ J, 0 < J → HasConfinedPlaneState G a b J) ∧
            ¬HasTopologicalOrder G a b ∧ ¬HasBoundedPotential G a b)) ∧
      ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ,
        (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
          ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
            Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
        ¬ DifferentiableAt ℝ e (a / lam) := by
  obtain ⟨q₀, H⟩ := exists_badDecays
  obtain ⟨C, q₁, -, -, H'⟩ := exists_corner_eq_end
  refine ⟨max (max q₀ q₁) 2, fun G _ _ _ hG ↦ ?_⟩
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 ((le_max_right _ _).trans hG)
  have hG := (le_max_left _ _).trans hG
  obtain ⟨lam, h1, h2, h3⟩ := H G ((le_max_left _ _).trans hG)
  obtain ⟨lam', h1', -, h3', h4'⟩ := H' G ((le_max_right _ _).trans hG) _ rfl
  -- both ratios are where the topological order ends
  have hlam : lam' = lam := by
    rcases lt_trichotomy lam' lam with h | h | h
    · have h5 := (h3 ((lam' + lam) / 2) 1 (by linarith) one_pos).1 (by linarith)
      exact absurd h5 ((h3' ((lam' + lam) / 2) 1 (by linarith) one_pos).2 (by linarith)).2
    · exact h
    · have h5 := (h3' ((lam' + lam) / 2) 1 (by linarith) one_pos).1 (by linarith)
      exact absurd h5 ((h3 ((lam' + lam) / 2) 1 (by linarith) one_pos).2 (by linarith)).1
  subst hlam
  refine ⟨lam', h1, h2, fun a b ha hb ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun a ha ↦ ?_⟩
  · have h4 := (h3 a b ha hb).1 h
    obtain ⟨a', h5, h6⟩ := exists_between h
    have h8 := (h3 a' b (ha.trans h5) hb).1 h6
    have h7 := h8.hasBoundedPotential ha h5 hb
    exact ⟨h4, h7, fun J hJ ↦ h8.hasPlaneState ha h5 hb hJ, h4.not_hasUniqueGroundState,
      h4.not_hasStringTension, h7.not_hasLinearPotential⟩
  · obtain ⟨h4, s, hs, h5⟩ := (h3 a b ha hb).2 h
    have h6 := hasLinearPotential_of_badDecays ha hb hs h5
    exact ⟨hasUniqueGroundState_of_badDecays' ha hb hs h5,
      hasStringTension_of_badDecays ha hb hs h5, h6, fun J hJ ↦
        hasConfinedPlaneState_of_badDecays ha hb hs h5 hJ, h4,
        fun h7 ↦ h7.not_hasLinearPotential h6⟩
  · obtain ⟨e, h5, -, -, h6⟩ := h4' a ha
    exact ⟨e, h5, h6⟩

end LGT.AbelianPotts

end
