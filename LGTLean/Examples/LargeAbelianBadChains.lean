/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryBadChains
import LGTLean.Examples.LargeAbelianOrder

/-!
# Bad chains decay up to the end of the topological order, for large abelian groups

`LGT.AbelianPotts.exists_badDecays`: for every finite abelian gauge group of large order there is
one ratio `λ` such that for `a < λ b` there is topological order, and **for every `a > λ b` the
chains of cells that are not open in the dual random clusters decay exponentially, with the worst
boundary and uniformly in the number of the time steps** (`LGT.SpaceTime.BadDecays`). So on the
side without topological order there is a sea of open cells at every coupling up to the end.

This is a statement on the clusters. The string tension at every `a > λ b` follows from it, see
`LGTLean/Examples/LargeAbelianConfinement.lean`. A gap and one lowest level are not proved here; see
`LGTLean/Examples/AbelianGroundState.lean` for what they follow from.

The unit of time in the clusters is chosen in the proof: the couplings `a`, `b` are multiplied by
one positive number, which multiplies the Hamiltonian by it.
-/

open Finset Function Filter Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.AbelianPotts

open AbelianDuality GroupElement TorusDensity HistoryCells

/-- Bad chains decay below the corner. -/
theorem badDecays_of_lt {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {a b b_c : ℝ}
    {e : ℝ → ℝ} (hG : IsLargeOrder (Fintype.card G)) (ha : 0 < a)
    (he : ∀ b, 0 ≤ b → ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], 2 ≤ L →
      ∃ φ, IsGroundState (G := G) (L := L) a b (E₀ L) φ) →
        Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ 2) atTop (𝓝 (e b))) (hac : a < b_c)
    (hslope : ∀ x y, 0 ≤ x → x < y → y < b_c → 3 / 4 * (y - x) ≤ e y - e x)
    (hb0 : 0 < b) (hb : b < b_c) : ∃ s : ℝ, 0 < s ∧
      SpaceTime.BadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * b) (s * b)
        (Real.log (a / b) / 2) := by
  obtain ⟨l, h1, h2⟩ := exists_tops ha he
  have hlg := hG.log_pos
  set c := 4 * Real.log (Fintype.card G) / a with hc
  have hc0 : 0 < c := by positivity
  have hca : c * a = 4 * Real.log (Fintype.card G) := div_mul_cancel₀ _ ha.ne'
  set m := max a b with hm
  have hma : a ≤ m := le_max_left _ _
  have hmb : b ≤ m := le_max_right _ _
  have hmc : m < b_c := max_lt hac hb
  set δ := (b_c - m) / 8 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hbδ : b_c = m + 8 * δ := by rw [hδ]; ring
  have hm0 : 0 < m + 3 * δ := by linarith
  set t₀ := Real.log (a / (m + 3 * δ)) / 2 with ht₀
  have h3 : Real.exp (-t₀) * Real.exp (-t₀) = (m + 3 * δ) / a := by
    rw [← Real.exp_add, ← neg_add, ht₀, add_halves, Real.exp_neg, Real.exp_log (div_pos ha hm0),
      inv_div]
  have h4 := Real.exp_pos (-t₀)
  set σ := c * a * Real.exp (-t₀) with hσ
  have hσ0 : 0 < σ := by positivity
  refine ⟨σ / b, div_pos hσ0 hb0, ?_⟩
  rw [div_mul_cancel₀ _ hb0.ne', card_dual]
  have h5 : σ * Real.exp (-t₀) = c * (m + 3 * δ) := by
    rw [hσ, mul_assoc, h3]
    field_simp
  refine badDecays_of_slope hG hσ0 hσ0 (t₀ := t₀) (b := c * (m + 4 * δ)) (b' := c * (m + 7 * δ))
    (h1 _) (h1 _) (h2 (m + 4 * δ) (m + 7 * δ) (by linarith) (by linarith))
      (mul_lt_mul_of_pos_left (by linarith) hc0) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← mul_sub, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    linarith [hslope (m + 4 * δ) (m + 7 * δ) (by linarith) (by linarith) (by linarith)]
  · rw [← hca]
    nlinarith
  · rw [hσ, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, hca]
  · rw [h5]
    nlinarith
  · rw [h5]
    exact mul_lt_mul_of_pos_left (by linarith) hc0
  · exact log_lt ha hb0 (by linarith)

/-- **Bad chains decay up to the end of the topological order**, for every finite abelian gauge
group of large order, in two space dimensions. There is one `λ > 0` with `|2 λ - 1| ≤ 4 / √q` such
that

* for `a < λ b` the theory `a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)` has topological order;
* for `a > λ b` it has none, and there is `s > 0` such that in the dual random clusters with the
  couplings `s b e^t` in space and `s b e^{-t}` in time, `t = log(a/b)/2`, which are
  `s √(b/a)` times `a` and `b`, the chains of cells that are not open decay exponentially with a
  free boundary (`LGT.SpaceTime.BadDecays`).

The string tension for `a > λ b` is `LGT.AbelianPotts.exists_stringTension`. -/
theorem exists_badDecays : ∃ q₀ : ℕ, ∀ (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G],
    q₀ ≤ Fintype.card G → ∃ lam : ℝ, 0 < lam ∧ |2 * lam - 1| ≤ 4 / √(Fintype.card G) ∧
      ∀ a b : ℝ, 0 < a → 0 < b → (a < lam * b → HasTopologicalOrder G a b) ∧
        (lam * b < a → ¬HasTopologicalOrder G a b ∧ ∃ s : ℝ, 0 < s ∧
          SpaceTime.BadDecays (Dual G) 2 (Fintype.card (Dual G)) (s * b) (s * b)
            (Real.log (a / b) / 2)) := by
  obtain ⟨C, q₀, hC, hq₀, H⟩ := exists_corner_eq_end
  obtain ⟨q₁, hq₁⟩ := eventually_atTop.1 eventually_isLargeOrder
  refine ⟨max (max q₀ q₁) 17, fun G _ _ _ hG ↦ ?_⟩
  have hG0 : q₀ ≤ Fintype.card G := ((le_max_left _ _).trans (le_max_left _ _)).trans hG
  have hG1 : q₁ ≤ Fintype.card G := ((le_max_right _ _).trans (le_max_left _ _)).trans hG
  have hG2 : 17 ≤ Fintype.card G := (le_max_right _ _).trans hG
  obtain ⟨lam, hlam, h1, h2, h3⟩ := H G hG0 _ rfl
  refine ⟨lam, hlam, h1, fun a b ha hb ↦ ⟨(h2 a b ha hb).1, fun h ↦ ⟨((h2 a b ha hb).2 h).2, ?_⟩⟩⟩
  obtain ⟨e, he, h4, -, -⟩ := h3 a ha
  -- the corner is above `a`
  have hlam1 : lam < 1 := by
    have h5 : (4 : ℝ) < √(Fintype.card G) := by
      refine Real.lt_sqrt_of_sq_lt ?_
      have : (17 : ℝ) ≤ Fintype.card G := by exact_mod_cast hG2
      linarith
    have h6 : 4 / √(Fintype.card G) < 1 := (div_lt_one (by linarith)).2 h5
    linarith [(abs_le.1 h1).2]
  have hac : a < a / lam := by
    rw [lt_div_iff₀ hlam]
    exact mul_lt_of_lt_one_right ha hlam1
  have hbc : b < a / lam := by
    rw [lt_div_iff₀ hlam, mul_comm]
    exact h
  have hε := hq₀ _ hG0
  exact badDecays_of_lt (hq₁ _ hG1) ha he hac (fun x y hx hxy hy ↦
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans (h4 x y hx hxy hy)) hb hbc

end LGT.AbelianPotts

end
