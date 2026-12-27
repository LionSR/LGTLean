/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianOrderEnds
import LGTLean.Examples.LargeAbelianPhases

/-!
# The corner is the end of the topological order, for large abelian groups

`LGT.AbelianPotts.exists_corner_eq_end`: for every finite abelian gauge group of large order `q`
there is one ratio `λ` with `|2 λ - 1| ≤ 4 / √q` such that there is topological order for
`a < λ b` and none for `a > λ b`, and the energy per plaquette has a corner as a function of `b`
exactly at `b = a / λ`.

It joins `LGT.AbelianPotts.exists_corner_eq_critical`, on the corner and the dual random clusters,
with `LGT.AbelianPotts.exists_criticalCoupling_iff`, on the clusters and the topological order. The
Hamiltonians of the two parts agree by `LGT.AbelianPotts.torusProjectionHamiltonian_eq`.

**What is not proved.** For `a > λ b` it is shown that the levels are not those of topological
order; that there are one ground state, a gap, a string tension and a linear potential of two static
charges is `LGT.AbelianPotts.exists_phase_diagram`. Nothing is said for `a = λ b`, and no value of
`q₀` is given.
-/

open Finset Function Filter Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement SpaceTime

/-- **The corner of the energy is the end of the topological order**, for every finite abelian
gauge group of large order `q`, in two space dimensions.

Let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` on the `L × L` torus, `a, b > 0`. There are `C` and
`q₀`, which do not depend on the group, such that with `ε = C q ^ (-1/1792) ≤ 1/4` the following
holds for all finite abelian `G` with `q ≥ q₀` elements. There is a number `λ > 0`,
`|2 λ - 1| ≤ 4 / √q`, such that

* for `a < λ b` there is topological order (`LGT.AbelianPotts.HasTopologicalOrder`);
* for `a > λ b` there is none, and already the energies are not those of topological order
  (`¬LGT.AbelianPotts.HasLevels`);
* for every `a > 0` the lowest energy per plaquette of the gauge-invariant states has a limit `e(b)`
  for all `b ≥ 0`; all slopes of `e` before `a / λ` are at least `1 - ε`, and all slopes after it at
  most `ε`. So `e` has a corner at the end of the topological order; the transition is of first
  order in this sense only. -/
theorem exists_corner_eq_end : ∃ (C : ℝ) (q₀ : ℕ), 0 < C ∧
    (∀ q : ℕ, q₀ ≤ q → C * (q : ℝ) ^ (-(1 / 1792) : ℝ) ≤ 1 / 4) ∧
    ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G], q₀ ≤ Fintype.card G →
    ∀ ε : ℝ, ε = C * (Fintype.card G : ℝ) ^ (-(1 / 1792) : ℝ) →
    ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasLevels G a b ∧ ¬HasTopologicalOrder G a b)) ∧
      ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ,
        (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
          ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
            Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
        (∀ x y, 0 ≤ x → x < y → y < a / lam → (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, a / lam < x → x < y → e y - e x ≤ ε * (y - x)) ∧
        ¬ DifferentiableAt ℝ e (a / lam) := by
  obtain ⟨C, q₀, hC, hq₀, H⟩ := exists_corner_eq_critical
  refine ⟨C, max q₀ 2, hC, fun q hq ↦ hq₀ q ((le_max_left _ _).trans hq),
    fun G _ _ _ hG ε hε ↦ ?_⟩
  have hε4 : ε ≤ 1 / 4 := hε ▸ hq₀ _ ((le_max_left _ _).trans hG)
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1
    (lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hG))
  obtain ⟨lam, hlam, hord⟩ := exists_criticalRatio G
  -- the corner is at `a / λ`
  have key : ∀ a : ℝ, 0 < a → ∃ e : ℝ → ℝ, |a / lam - 2 * a| ≤ 4 * a / √(Fintype.card G) ∧
      a < a / lam ∧ (∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
        ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
          Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) ∧
      (∀ x y, 0 ≤ x → x < y → y < a / lam → (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, a / lam < x → x < y → e y - e x ≤ ε * (y - x) := fun a ha ↦ by
    obtain ⟨e, he, b_c, hac, hbc, h1, h2, h3, h4⟩ := H G ((le_max_left _ _).trans hG) ε hε a ha
    have hbc0 : 0 < b_c := ha.trans hac
    have h5 : a / lam ≤ b_c := by
      refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
      by_contra! h6
      rw [lt_div_iff₀ hlam, mul_comm] at h6
      exact (hord a b ha (hbc0.trans hb)).2 h6 (h3 b hb).1
    have h6 : b_c ≤ a / lam := by
      refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
      rcases le_or_gt b 0 with h0 | h0
      · exact h0.trans (by positivity)
      by_contra! h7
      rw [div_lt_iff₀ hlam, mul_comm] at h7
      obtain ⟨a', h8, h9⟩ := exists_between h7
      refine (h4 b h0 hb).1 (decays_of_hasTopologicalOrder (ha.trans h8) h0
        ((hord a' b (ha.trans h8) h0).1 h9) ?_)
      have := Real.log_lt_log (div_pos ha h0) (div_lt_div_of_pos_right h8 h0)
      linarith
    obtain rfl := le_antisymm h5 h6
    exact ⟨e, hbc, hac, he, h1, h2⟩
  refine ⟨lam, hlam, ?_, fun a b ha hb ↦ ⟨(hord a b ha hb).1, fun h ↦ ?_⟩, fun a ha ↦ ?_⟩
  · obtain ⟨-, h1, h2, -⟩ := key 1 one_pos
    have h3 : lam ≤ 1 := by
      rw [lt_div_iff₀ hlam, one_mul] at h2
      exact h2.le
    have h4 : 2 * lam - 1 = -(lam * (1 / lam - 2 * 1)) := by
      field_simp
      ring
    rw [h4, abs_neg, abs_mul, abs_of_pos hlam]
    simp only [mul_one] at h1 ⊢
    exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h1
  · obtain ⟨ac, hac, h1, h2⟩ := exists_criticalCoupling_iff (G := G) hb
    refine ⟨(h2 a ?_).1, (hord a b ha hb).2 h⟩
    by_contra! h3
    obtain ⟨a', h4, h5⟩ := exists_between h
    have h6 : 0 < a' := (mul_pos hlam hb).trans h4
    exact (hord a' b h6 hb).2 h4 (h1 a' h6 (h5.trans_le h3)).1
  · obtain ⟨e, -, h2, he, h3, h4⟩ := key a ha
    exact ⟨e, he, h3, h4, corner_not_differentiableAt (ha.trans h2) hε4 h3 h4⟩

end LGT.AbelianPotts

end
