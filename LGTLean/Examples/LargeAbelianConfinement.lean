/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianStringTension
import LGTLean.Examples.LargeAbelianBadChains

/-!
# String tension up to the end of the topological order, for large abelian groups

`LGT.AbelianPotts.exists_stringTension`: for every finite abelian gauge group of large order, in two
space dimensions, there is one ratio `λ` such that **for `a < λ b` there is topological order and no
string tension, and for `a > λ b` there is a string tension and no topological order**. Electric
flux around the torus costs almost nothing on one side, and at least `σ L` on the other.

*Proof.* `LGT.AbelianPotts.exists_badDecays` gives the decay of the bad chains in the dual random
clusters for `a > λ b`, and `LGT.AbelianPotts.hasStringTension_of_badDecays` the string tension.

**Not covered.** The point `a = λ b`; the number of the levels without flux and a gap above them for
`a > λ b`; the potential of two static charges at a distance; groups that are not abelian, and three
space dimensions. The electric term is the projection on zero flux, not a Casimir operator. The
order from which on the theorem holds is not computed, and the conditions of the proof
(`LGT.HistoryCells.IsLargeOrder`) are met only by very large ones, beyond `10^12900` by a rough
estimate. Nothing is said on how `σ` depends on the couplings.
-/

noncomputable section

namespace LGT.AbelianPotts

/-- **Topological order on one side, a string tension on the other**, for every finite abelian gauge
group `G` of large order, in two space dimensions. There is one `λ > 0` with `|2 λ - 1| ≤ 4 / √|G|`
such that the theory `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, `a, b > 0`, has

* topological order and no string tension for `a < λ b`;
* a string tension and no topological order for `a > λ b`: there are `σ > 0` and `L₀` such that on
  the `L × L` torus, `L ≥ L₀`, every eigenvalue in a sector of the gauge-invariant states with
  electric flux around the torus is at least the lowest one plus `σ L`.

See `LGT.AbelianPotts.HasTopologicalOrder` and `LGT.AbelianPotts.HasStringTension`. -/
theorem exists_stringTension : ∃ q₀ : ℕ, ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G],
    q₀ ≤ Fintype.card G → ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      ∀ a b : ℝ, 0 < a → 0 < b →
        (a < lam * b → HasTopologicalOrder G a b ∧ ¬HasStringTension G a b) ∧
        (lam * b < a → HasStringTension G a b ∧ ¬HasTopologicalOrder G a b) := by
  obtain ⟨q₀, H⟩ := exists_badDecays
  refine ⟨max q₀ 2, fun G _ _ _ hG ↦ ?_⟩
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.1 ((le_max_right _ _).trans hG)
  obtain ⟨lam, h1, h2, h3⟩ := H G ((le_max_left _ _).trans hG)
  refine ⟨lam, h1, h2, fun a b ha hb ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have h4 := (h3 a b ha hb).1 h
    exact ⟨h4, h4.not_hasStringTension⟩
  · obtain ⟨h4, s, hs, h5⟩ := (h3 a b ha hb).2 h
    exact ⟨hasStringTension_of_badDecays ha hb hs h5, h4⟩

end LGT.AbelianPotts

end
