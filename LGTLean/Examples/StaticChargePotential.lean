/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianOrderEnds
import LGTLean.Examples.AbelianStaticCharges

/-!
# Two static charges in the topologically ordered phase

The gauge theory `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, of a finite abelian group `G` on
the `L × L` torus, with the static charges `ρ` and `ρ⁻¹` at two vertices `x` and `y`
(`LGTLean/Examples/AbelianStaticCharges.lean`).

* `LGT.AbelianPotts.exists_boundedPotential`: **for every nontrivial finite abelian group the energy
  of two static charges is bounded, for all distances and all large tori, at every coupling before
  the end of the topological order.**

For groups of large order the potential is linear on the other side, see
`LGT.AbelianPotts.exists_phase_diagram`.

**Not covered.** The coupling at which the topological order ends; the limit of the energy at large
distances; for groups of small order the side beyond the end. The statements are on finite tori,
with constants that do not depend on the size.
-/

noncomputable section

namespace LGT.AbelianPotts

open SpaceTime

/-- A bounded potential where the dual clusters decay. -/
theorem hasBoundedPotential_of_decays {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (H : Decays (Dual G) 2 (Fintype.card (Dual G)) b b (Real.log (a / b) / 2)) :
    HasBoundedPotential G a b := by
  set t := Real.log (a / b) / 2 with ht
  have ht2 : Real.exp t * Real.exp t = a / b := by
    rw [← Real.exp_add, ht, add_halves, Real.exp_log (div_pos ha hb)]
  obtain ⟨c, hc, h⟩ := Decays.exists_hasDecay hb hb H
  refine HasBoundedPotential.of_mul (r := Real.exp (-t)) (Real.exp_pos _) ?_
  have h4 : Real.exp (-t) * a = b * Real.exp t := by
    have h5 : a = b * (Real.exp t * Real.exp t) := by rw [ht2]; field_simp
    rw [h5, Real.exp_neg]
    field_simp
  rw [h4, mul_comm _ b]
  exact hasBoundedPotential_of_hasDecay h (mul_pos hb (Real.exp_pos _))
    (mul_pos hb (Real.exp_pos _)) hc

/-- **Topological order at one coupling gives a bounded potential of two static charges at all
smaller electric couplings.** -/
theorem HasTopologicalOrder.hasBoundedPotential {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] [Nontrivial G] {a a' b : ℝ} (H : HasTopologicalOrder G a' b) (ha : 0 < a)
    (haa' : a < a') (hb : 0 < b) : HasBoundedPotential G a b :=
  hasBoundedPotential_of_decays ha hb <| decays_of_hasTopologicalOrder (ha.trans haa') hb H <| by
    have := Real.log_lt_log (div_pos ha hb) (div_lt_div_of_pos_right haa' hb)
    linarith

/-- **Static charges are not confined before the end of the topological order**, for every
nontrivial finite abelian gauge group, in two space dimensions. There is one ratio `λ > 0` such that

* for `0 < a < λ b` there are topological order and a bounded potential of two static charges;
* for `a > λ b` there is no topological order. -/
theorem exists_boundedPotential (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    [Nontrivial G] : ∃ lam : ℝ, 0 < lam ∧ ∀ a b : ℝ, 0 < a → 0 < b →
      (a < lam * b → HasTopologicalOrder G a b ∧ HasBoundedPotential G a b ∧
        ¬HasLinearPotential G a b) ∧
      (lam * b < a → ¬HasTopologicalOrder G a b) := by
  obtain ⟨lam, hlam, h⟩ := exists_criticalRatio G
  refine ⟨lam, hlam, fun a b ha hb ↦ ⟨fun hab ↦ ?_, (h a b ha hb).2⟩⟩
  -- a coupling between `a` and the end
  obtain ⟨a', h1, h2⟩ := exists_between hab
  have h4 := ((h a' b (ha.trans h1) hb).1 h2).hasBoundedPotential ha h1 hb
  exact ⟨(h a b ha hb).1 hab, h4, h4.not_hasLinearPotential⟩

end LGT.AbelianPotts

end
