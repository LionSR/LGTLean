/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.CriterionGap
import LGTLean.Examples.SignedIsingGap
import LGTLean.Examples.IsingCriterionPhase

/-!
# The interval near zero coupling

For a fixed field b > 0, the full signed-gap theorem in LGTLean at one
small positive coupling and ferromagnetic comparison cover all smaller
couplings, including zero. Here the finitely many tori below the cutoff
are included as well.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement

variable {L : ℕ} [NeZero L] {a b d α β : ℝ}

local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b
local notation "ℍ" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) α b

theorem hasEvenGap_of_full_at_larger (ha : 0 ≤ a) (hα : a ≤ α) (hb : 0 < b) (hd : 0 ≤ d)
    {i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)}
    (hi : ∀ j, j ≠ i → (ℍ).eigenvalues j ≤ (ℍ).eigenvalues i - d) :
    HasEvenGap L a b d := by
  apply hasEvenGap_of_full
  simp only [twistedMatrix_eq_graphMatrix] at hi ⊢
  intro k hk
  exact graphMatrix_gap_of_gap (fun _ ↦ ha) hb (fun _ ↦ hα) hi hd _ hk

private theorem fixed_small (hb : 0 < b) (α : ℝ) (L : ℕ) [NeZero L] :
    ∃ c : ℝ, 0 < c ∧ ∀ a, 0 ≤ a → a ≤ α → HasEvenGap L a b c := by
  classical
  let M := isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) α b
  obtain ⟨i, hi⟩ := Finite.exists_max M.eigenvalues
  let δ j := if j = i then 1 else M.eigenvalues i - M.eigenvalues j
  obtain ⟨k, hk⟩ := Finite.exists_min δ
  have hp : 0 < δ k := by
    unfold δ
    split_ifs with h
    · exact one_pos
    exact sub_pos.mpr ((twistedMatrix_top _ α hb hi).1 k h)
  refine ⟨δ k, hp, fun a ha hα ↦ hasEvenGap_of_full_at_larger ha hα hb hp.le (i := i)
    fun j hj ↦ ?_⟩
  have he := hk j
  rw [show δ j = M.eigenvalues i - M.eigenvalues j from ite_eq_right hj] at he
  exact le_sub_comm.mp he

theorem even_weaken (h : HasEvenGap L a b d) {g : ℝ} (hg : g ≤ d) : HasEvenGap L a b g := by
  intro i hi f hf ho
  exact (h i hi f hf ho).trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hg _)
    (sum_nonneg fun _ _ ↦ sq_nonneg _))

private theorem interval_small (hb : 0 < b) (α : ℝ) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (L : ℕ) [NeZero L], L ≤ N →
      ∀ a, 0 ≤ a → a ≤ α → HasEvenGap L a b c := by
  induction N with
  | zero =>
    exact ⟨1, one_pos, fun L _ hL ↦ ((NeZero.pos L).not_ge hL).elim⟩
  | succ N ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨d, hd, h'⟩ := fixed_small hb α (N + 1)
    refine ⟨min c d, lt_min hc hd, fun L _ hL a ha hα ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hL with he | hl
    · subst L
      exact even_weaken (h' a ha hα) (min_le_right _ _)
    exact even_weaken (h L (by omega) a ha hα) (min_le_left _ _)

/-- Uniformity for every small coupling and every positive torus width. -/
theorem small_even (hβ : β < 0) : ∃ α c : ℝ, 0 < α ∧ 0 < c ∧
    ∀ (L : ℕ) [NeZero L], ∀ a, 0 ≤ a → a ≤ α → HasEvenGap L a (-(2 * β)) c := by
  have hb : 0 < -(2 * β) := by linarith
  obtain ⟨s, hs, hh⟩ := exists_sharp_criterion
  have hu : 0 < s * |β| := mul_pos hs (abs_pos.mpr hβ.ne)
  obtain ⟨α, hα, hα'⟩ := exists_between hu
  obtain ⟨c, N, hc, h⟩ := exists_uniform_signed_gap hα.le hβ (((hh hα hβ).1 hα').1)
  obtain ⟨d, hd, h'⟩ := interval_small hb α N
  refine ⟨α, min c d, hα, lt_min hc hd, fun L _ a ha h₁ ↦ ?_⟩
  rcases le_total L N with hl | hl
  · exact even_weaken (h' L hl a ha h₁) (min_le_right _ _)
  obtain ⟨i, hi⟩ := Finite.exists_max
    (isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) α (-(2 * β))).eigenvalues
  exact even_weaken (hasEvenGap_of_full_at_larger ha h₁ hb hc.le (h L hl _ i hi))
    (min_le_left _ _)

end LGT.Ising.Boundary
