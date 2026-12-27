/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OrderedPottsLevels
import LGTLean.Net.WiredTori

/-!
# Where bad chains decay, the mean of the site term hardly depends on the size in time

The random clusters on the tori `(ℤ/M)^d × ℤ/(N (m + 1))`, with `m + 1` time steps in a unit of
time.

* `LGT.SpaceTime.farProb_anti_odds`: bad chains in a free box are less probable for larger odds.
* `LGT.SpaceTime.BadDecays.exists_rejoined_sub_le`: **if bad chains decay
  (`LGT.SpaceTime.BadDecays`), then the probability that the ends of a bond in time are joined by
  the other open bonds (`LGT.SpaceTime.rejoinedProb`) is the same on the tori with `N` and with `N'`
  units of time up to `C e^{-c M}`, for all `N, N' ≥ M`**, all large `m`, and all smaller couplings
  `β'` in time at the same time.

* `LGT.SpaceTime.BadDecays.rejoinedAgree`: so the assumption `LGT.SpaceTime.RejoinedAgree` of
  `LGTLean/Net/OrderedPottsLevels.lean` holds, and the quantum Potts model has exactly `q` levels
  and a gap above them (`LGT.SpaceTime.RejoinedAgree.exists_levels`).

The proof is `LGT.SpaceTime.offProb_le`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset Filter LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
  LGT.BadChains

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d : ℕ} {G : Type*} [CommGroup G] [Finite G]

/-- **The two forms of "joined without the bond" agree.** -/
theorem joinedOff_iff_isRejoined [Nontrivial G] {M T : ℕ} [NeZero M] [NeZero T] (e : Bond d M T)
    (O : Finset (Bond d M T)) :
    JoinedOff G ∅ {e} e.1 (e.1 + step e.2) O ↔ IsRejoined e O := by
  classical
  rw [JoinedOff, IsRejoined, ← erase_eq]
  constructor
  · intro h
    by_contra h1
    obtain ⟨c, hc⟩ := exists_ne (1 : G)
    have h2 := h (fun v ↦ if Reach ends (O.erase e) {e.1} v then c else 1) (mem_comp.2
      ⟨fun u hu ↦ absurd hu (notMem_empty u), fun e' he' u hu v hv ↦ by
        have h3 : Reach ends (O.erase e) {e.1} u ↔ Reach ends (O.erase e) {e.1} v :=
          ⟨fun h ↦ h.step he' hu hv, fun h ↦ h.step he' hv hu⟩
        simp only [h3]⟩)
    simp only [h1, ite_false] at h2
    rw [ite_eq_left (Reach.start (mem_singleton_self _))] at h2
    exact hc h2
  · intro h g hg
    have key : ∀ v, Reach ends (O.erase e) {e.1} v → g e.1 = g v := fun v hv ↦ by
      induction hv with
      | start hv => rw [mem_singleton.1 hv]
      | step _ he' hu hw ih => exact ih.trans ((mem_comp.1 hg).2 _ he' _ hu _ hw)
    exact key _ h

theorem offProb_eq [Nontrivial G] {M T : ℕ} [NeZero M] [NeZero T] (q α β τ : ℝ)
    (x : Vertex d M T) : offProb G d M T q α β τ x = rejoinedProb G q α β τ (x, none) := by
  classical
  rw [offProb, rejoinedProb]
  congr 1
  funext O
  exact ite_congr (propext (joinedOff_iff_isRejoined (G := G) (x, none) O))
    (fun _ ↦ rfl) fun _ ↦ rfl

/-- **Bad chains are less probable for larger odds.** -/
theorem farProb_anti_odds {M N r : ℕ} [NeZero M] [NeZero N] [NeZero r]
    {a a' : Bond d M (N * r) → ℝ} (ha : ∀ e, 0 < a e) (h : ∀ e, a e ≤ a' e) (n : ℕ)
    (x : Vertex d M N) :
    farProb (cellBlock r) (IsBadCell r) CellAdj cellDist (fun e ↦ constOn G (ends e))
        (constOn G ∅) a' n x ≤
      farProb (cellBlock r) (IsBadCell r) CellAdj cellDist (fun e ↦ constOn G (ends e))
        (constOn G ∅) a n x := by
  classical
  have ha' : ∀ e, 0 < a' e := fun e ↦ (ha e).trans_le (h e)
  have h1 := mean_mono_odds (K := boxSub (fun e ↦ constOn G (ends e))
    (ball (cellBlock r) cellDist x (2 * n))) (D := constOn G ∅) ha h
    (monotone_not_farBad (Adj := CellAdj) (ρ := cellDist) (isSystem_cells d M N r).bad_anti x n)
  beta_reduce at h1
  rw [mean_not (weight_pos ha), mean_not (weight_pos ha')] at h1
  simp only [farProb, freeBox]
  linarith

/-- **The probability that the ends of a bond in time are joined by the other open bonds hardly
depends on the size in time.** See the module docstring. -/
theorem BadDecays.exists_rejoined_sub_le [Nontrivial G] (hd : 1 ≤ d) {q α β t : ℝ} (hq : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (H : BadDecays G d q α β t) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ R : ℕ, ∀ᶠ m : ℕ in atTop, ∀ (M N N' : ℕ) [NeZero M] [NeZero N]
      [NeZero N'], R ≤ M → M ≤ N → M ≤ N' → ∀ β' : ℝ, 0 < β' → β' ≤ β * Real.exp (-t) →
        ∀ (x : Vertex d M (N * (m + 1))) (x' : Vertex d M (N' * (m + 1))),
          |rejoinedProb G q (α * Real.exp t) β' ((m : ℝ) + 1) (x, none) -
            rejoinedProb G q (α * Real.exp t) β' ((m : ℝ) + 1) (x', none)| ≤
              C * Real.exp (-(c * M)) := by
  obtain ⟨C, c, hc, R, H⟩ := H
  refine ⟨3 ^ (d + 1) * max C 1 * Real.exp (5 * c), c / 2, by positivity, by positivity,
    max R 9, H.mono fun m hm M N N' _ _ _ hM hN hN' β' hβ' hle x x' ↦ ?_⟩
  have hα' : 0 < α * Real.exp t := mul_pos hα (Real.exp_pos t)
  have hR : R ≤ M := (le_max_left _ _).trans hM
  have hM9 : 9 ≤ M := (le_max_right _ _).trans hM
  -- the distance
  set n := (M - 7) / 2 with hn
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 * n + 7 ≤ M := by omega
  have hn3 : M ≤ 2 * (n - 1) + 10 := by omega
  set v := max C 1 * Real.exp (-(c * (n - 1 : ℕ))) with hv
  have hv0 : 0 ≤ v := by positivity
  have hfar : ∀ (N : ℕ) [NeZero N], M ≤ N → ∀ y : Vertex d M N,
      farProb (cellBlock (m + 1)) (IsBadCell (m + 1)) CellAdj cellDist
        (fun e ↦ constOn G (ends e)) (constOn G ∅) (odds q (α * Real.exp t) β' (m + 1 : ℕ))
          (n - 1) y ≤ v := fun N _ hN y ↦ by
    have hτ : (0 : ℝ) < m + 1 := by positivity
    refine (farProb_anti_odds (a := odds q (α * Real.exp t) (β * Real.exp (-t)) (m + 1 : ℕ))
      (odds_pos hq hα' (mul_pos hβ (Real.exp_pos _)) (by push_cast; exact hτ)) (fun e ↦ ?_)
        (n - 1) y).trans ?_
    · unfold odds
      split_ifs
      · exact div_le_div_of_nonneg_left (by positivity) hβ' hle
      · exact le_rfl
    · have h1 := hm M N hR (hR.trans hN) (n - 1) y
      rw [badProb] at h1
      push_cast
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have hbound : 3 ^ (d + 1) * v ≤ 3 ^ (d + 1) * max C 1 * Real.exp (5 * c) *
      Real.exp (-(c / 2 * M)) := by
    rw [hv, mul_assoc (3 ^ (d + 1) * max C 1), ← Real.exp_add, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
    have h1 : (M : ℝ) ≤ 2 * (n - 1 : ℕ) + 10 := by exact_mod_cast hn3
    nlinarith
  have h1 := offProb_le (G := G) (r := m + 1) hq hα' hβ' hd hn1 hn2 (hn2.trans hN) hn2
    (hn2.trans hN') hv0 (hfar N hN) x x'
  have h2 := offProb_le (G := G) (r := m + 1) hq hα' hβ' hd hn1 hn2 (hn2.trans hN') hn2
    (hn2.trans hN) hv0 (hfar N' hN') x' x
  rw [offProb_eq, offProb_eq] at h1 h2
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> linarith

/-- **Where bad chains decay, the means of the site term agree**, as it is needed for the levels. -/
theorem BadDecays.rejoinedAgree {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] [Nontrivial K]
    (hd : 1 ≤ d) {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (H : BadDecays K d (Fintype.card K) α β t) :
    RejoinedAgree K d (α * Real.exp t) (β * Real.exp (-t)) := by
  obtain ⟨C, c, -, hc, R, H⟩ :=
    H.exists_rejoined_sub_le hd (Nat.cast_pos.2 Fintype.card_pos) hα hβ
  refine ⟨C, c, 0, R, hc, fun β' hβ' M _ hM k _ _ ↦ (H.mono fun m hm x x' ↦ ?_).frequently⟩
  rw [pow_zero, mul_one]
  exact hm M (k * M) M hM (Nat.le_mul_of_pos_left M (NeZero.pos k)) le_rfl β' hβ'.1 hβ'.2 x x'

end LGT.SpaceTime

end
