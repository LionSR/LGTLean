/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeTiles

/-!
# Exponential decay of bad chains from tori

`LGT.SpaceTime.badDecays_of_torus`: **if at `t₀`, for every `ε > 0`, there is a distance `n` that a
bad chain reaches with at most the probability `ε` on arbitrarily large tori, for all large numbers
of time steps, then bad chains decay exponentially with a free boundary at every `t > t₀`**
(`LGT.SpaceTime.BadDecays`), uniformly in the number of the time steps and in the size of the
torus.

*Proof.* In the first third of the way from `t₀` to `t` the torus is cut into free boxes
(`LGT.SpaceTime.badProb_le_of_torus`), which gives a small number at one distance. In the rest this
number gives exponential decay (`LGT.BadChains.exists_farProb_decay_of_half`). The hypothesis is
used at two values of `ε` only, on one torus for each.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/SpaceTimeTorus.lean`.
-/

open Finset Filter LGT.HomogeneousClusters LGT.BadChains LGT.DecisionTree LGT.RandomCluster

noncomputable section

namespace LGT.SpaceTime

variable (G : Type*) [CommGroup G] [Finite G] {d : ℕ} {q α β : ℝ}

open scoped Classical in
/-- **The probability of a bad chain on a torus** from the cell `x` to the distance `n`, with `r`
steps in a unit of time and in a slab. -/
def torusBadProb (d M N r : ℕ) [NeZero M] [NeZero N] [NeZero r] (q α β t : ℝ) (n : ℕ)
    (x : Vertex d M N) : ℝ :=
  mean (weight (fun e : Bond d M (N * r) ↦ constOn G (ends e)) (expOdds (odds q α β r) t)
    (constOn G ∅)) fun O ↦ if FarBad (IsBadCell r) CellAdj cellDist x n O then 1 else 0

/-- Small numbers on arbitrarily large tori, whose side is a multiple of a given number. -/
def SmallOnTori (d : ℕ) (q α β t₀ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, ∀ A R : ℕ, 0 < A → ∃ (M P : ℕ) (_ : NeZero M), M = A * P ∧ R ≤ M ∧
    ∀ᶠ m : ℕ in atTop, ∀ x : Vertex d M M, torusBadProb G d M M (m + 1) q α β t₀ n x ≤ ε

variable {G}

/-- One small number in free boxes. -/
theorem exists_badProb_le {t₀ t₁ : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (ht : t₀ < t₁)
    (H : SmallOnTori G d q α β t₀) {ε : ℝ} (hε : 0 < ε) : ∃ A : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ (M N : ℕ) [NeZero M] [NeZero N], 4 * A + 6 ≤ M → 4 * A + 6 ≤ N → ∀ x : Vertex d M N,
        badProb G d M N (m + 1) q α β (m + 1) t₁ A x ≤ ε := by
  obtain ⟨n, H⟩ := H (ε / 2) (half_pos hε)
  set C := tileConst d (Nat.card G) n (α * Real.exp t₀) with hC
  have h1 : Tendsto (fun A : ℕ ↦ C / (t₁ - t₀) / (A : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨A, hA1, hA2⟩ := ((h1.eventually (gt_mem_nhds (half_pos hε))).and
    (eventually_ge_atTop (4 * n + 4))).exists
  obtain ⟨M₀, P, _, hM, hR, H⟩ := H A (4 * A + 6) (by omega)
  refine ⟨A, H.mono fun m hm M N _ _ hMA hNA x ↦ ?_⟩
  have hτ : (0 : ℝ) < m + 1 := by positivity
  have h2 := badProb_le_of_torus G (d := d) (r := m + 1) hq hα hβ hA2 hM ht hm 0
  rw [Nat.cast_add_one] at h2
  rw [badProb_eq_of_large G hq hα hβ hτ t₁ hMA hNA hR hR x 0]
  rw [mul_comm (A : ℝ), ← div_div] at h2
  linarith

/-- **Exponential decay of bad chains from tori.** See the module docstring. -/
theorem badDecays_of_torus {t₀ t : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) (ht : t₀ < t)
    (H : SmallOnTori G d q α β t₀) : BadDecays G d q α β t := by
  set δ := (t - t₀) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have ht₁ : t₀ < t₀ + δ := by linarith
  obtain ⟨A₁, h1⟩ := exists_badProb_le hq hα hβ ht₁ H (one_half_pos (α := ℝ))
  obtain ⟨ε₀, hε₀, hdecay⟩ := exists_farProb_decay_of_half (3 ^ d * 3) 2 hδ0 A₁
  obtain ⟨A₂, h2⟩ := exists_badProb_le hq hα hβ ht₁ H hε₀
  obtain ⟨C, c, hc, hdecay⟩ := hdecay A₂
  refine ⟨C, c, hc, 4 * (A₁ + A₂) + 6, ?_⟩
  filter_upwards [h1, h2] with m h3 h4 M N _ _ hM hN n x
  have hτ : (0 : ℝ) < m + 1 := by positivity
  have heq : ∀ (s : ℝ) (n : ℕ) (x : Vertex d M N), badProb G d M N (m + 1) q α β (m + 1) s n x =
      farProb (cellBlock (m + 1)) (IsBadCell (m + 1)) CellAdj cellDist
        (fun e ↦ constOn G (ends e)) (constOn G ∅) (expOdds (odds q α β (m + 1)) s) n x :=
    fun s n x ↦ by rw [badProb, funext (odds_eq_expOdds_apply q α β _ s)]
  have h5 := hdecay (isSystem_cells d M N (m + 1)) (K := fun e ↦ constOn G (ends e))
    (D := constOn G ∅) (odds_pos hq hα hβ hτ) (fun s n x y ↦ by
      rw [← heq, ← heq]
      exact badProb_eq G hq hα hβ hτ s n x y) x (t₀ + δ)
    (by rw [← heq]; exact h3 M N (by omega) (by omega) x)
    (by rw [← heq]; exact h4 M N (by omega) (by omega) x) n
  rw [← heq, show t₀ + δ + 2 * δ = t by rw [hδ]; ring] at h5
  exact h5

end LGT.SpaceTime

end
