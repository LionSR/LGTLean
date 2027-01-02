/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TwistTension

/-!
# The decay of bad chains with given constants, and the traces with a twist

`LGT.SpaceTime.BadDecays` says that there are constants. Here they are given
(`LGT.SpaceTime.BadDecaysWith`), so that the results hold for many couplings at the same time.

* `LGT.SpaceTime.exists_trace_twist_le`: **then the trace of `e^{k M X_γ}` for a twist `γ ≠ 1` is at
  most `e^{-c' M}` times that without a twist**, for all `k ≥ 1` and all large `M`, with constants
  that depend on `C`, `c` and `R` only.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix LGT.PottsTrace LGT.RandomCluster LGT.HomogeneousClusters LGT.BadChains
  LGT.DecisionTree
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.SpaceTime

variable {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K] {d : ℕ}

/-- **The traces with a twist are small**, with constants for many couplings. See the module
docstring. -/
theorem exists_trace_twist_le (hd : 2 ≤ d) {c : ℝ} (hc : 0 < c) (C : ℝ) (R₀ : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ M₀ : ℕ, ∀ α β : ℝ, 0 < α → 0 < β →
      BadDecaysWith K d (Fintype.card K) α β C c R₀ → ∀ (M : ℕ) [NeZero M], M₀ ≤ M →
        ∀ γ : Fin d → K, γ ≠ 1 → ∀ k : ℕ, 1 ≤ k →
          (NormedSpace.exp (((k * M : ℕ) : ℝ) • pottsMatrix (M := M) γ α β)).trace ≤
            Real.exp (-(c' * M)) *
              (NormedSpace.exp (((k * M : ℕ) : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace
      := by
  classical
  obtain ⟨n, hn⟩ := exists_small_bound d hc C
  set v : ℝ := max C 1 * Real.exp (-(c * n)) with hv
  have hv0 : 0 < v := by positivity
  set R := 4 * n + 2 with hR
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  have hv1 : v ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((4 * R + 1) ^ d : ℕ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact (le_mul_of_one_le_left hv0.le h1).trans (hn.trans (Real.exp_le_one_iff.2 (by norm_num)))
  have hcc : 1 / (8 * R : ℝ) < 1 / (4 * R) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (eventually_mul_pow_le hcc (Real.exp 2) d)
  refine ⟨1 / (8 * R), by positivity, max (max M₁ R₀) (4 * R),
    fun α β hα hβ H M _ hM γ hγ k hk ↦ ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : R₀ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM3 : 4 * R ≤ M := (le_max_right _ _).trans hM
  have hkM : M ≤ k * M := Nat.le_mul_of_pos_left M hk
  have : NeZero (k * M) := ⟨by have := NeZero.pos M; omega⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hγ
  obtain ⟨j, hij⟩ : ∃ j : Fin d, i ≠ j := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd
    exact (exists_ne i).imp fun _ h ↦ h.symm
  -- the length of the chains
  have hR4 : 0 < 4 * R := by omega
  obtain ⟨s, hs⟩ : ∃ s, M / (4 * R) = s + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Nat.div_pos hM3 hR4).ne'
  have hs1 : 2 * R * (s + 1) ≤ M / 2 := by
    have h1 := Nat.div_mul_le_self M (4 * R)
    rw [hs] at h1
    rw [Nat.le_div_iff_mul_le two_pos]
    calc 2 * R * (s + 1) * 2 = (s + 1) * (4 * R) := by ring
      _ ≤ M := h1
  have hs2 : (M : ℝ) / (4 * R) - 2 ≤ s := by
    have h1 := Nat.lt_div_mul_add (a := M) hR4
    rw [hs] at h1
    have h2 : (M : ℝ) < (s + 1) * (4 * R) + 4 * R := by exact_mod_cast h1
    have h3 : (M : ℝ) / (4 * R) < s + 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith
    linarith
  rw [← div_le_iff₀ (trace_exp_pottsMatrix_pos 1 α β _)]
  refine le_of_tendsto (tendsto_ratio (M := M) γ α hβ (k * M)) (Eventually.mono H fun m hm ↦ ?_)
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 := mean_isCompatible_le (K := K) (M := M) (S := k * M) (r := m + 1)
    (a := odds (Fintype.card K) α β ((m : ℝ) + 1))
    (odds_pos (Nat.cast_pos.2 Fintype.card_pos) hα hβ hτ) hv0.le
    (fun y ↦ (hm M (k * M) hM2 (hM2.trans hkM) n y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) hij hi (m := 1) (s := s)
    (by omega) hs1
  refine h1.trans ?_
  rw [pow_one]
  have h3 : (M : ℝ) ^ d * (((4 * R + 1) ^ d : ℕ) : ℝ) ^ s * v ^ (s + 1) ≤
      (M : ℝ) ^ d * Real.exp (-s) := by
    rw [mul_assoc, pow_succ, ← mul_assoc _ _ v, ← mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc _ ≤ Real.exp (-1) ^ s * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hn s)
          hv1 hv0.le (by positivity)
      _ = _ := by rw [mul_one, ← Real.exp_natCast_mul, mul_neg_one]
  refine h3.trans (le_trans ?_ (hM₁ M hM1))
  have h4 : Real.exp (-(s : ℝ)) ≤ Real.exp 2 * Real.exp (-(1 / (4 * R) * M)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : 1 / (4 * R : ℝ) * M = M / (4 * R) := by ring
    rw [this]
    linarith
  calc _ ≤ (M : ℝ) ^ d * (Real.exp 2 * Real.exp (-(1 / (4 * R) * M))) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = _ := by ring

end LGT.SpaceTime
