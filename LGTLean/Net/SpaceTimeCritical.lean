/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimePeierls
import LGTLean.Net.SpaceTimeSharpness

/-!
# The critical point of the random clusters of the quantum Potts model

The random clusters on tori in `d ≥ 1` dimensions of space and in time, with the couplings `α e^t`
in space and `β e^{-t}` in time and `m + 1` time steps in a unit of time
(`LGTLean/Net/SpaceTimeTorus.lean`), `θ_n` the probability of a connection to the distance `n` with
a wired boundary at the distance `2n`.

* `LGT.SpaceTime.exists_decays`: exponential decay for small `t`, uniformly in `m`.
* `LGT.SpaceTime.exists_not_decays`: no exponential decay for large `t`, if `d ≥ 1`.
* `LGT.SpaceTime.exists_criticalPoint`: **there is a real number `t_c` such that for `t < t_c` the
  connections decay exponentially, uniformly in infinitely many `m`, and for `t > t_c`, for every
  `n`, for all large `m`, `θ_n ≥ c (t - t_c)`**, with `c > 0` that does not depend on `n` and `m`.
  In both statements `θ_n` is that of any torus that is large compared with `2n`; it is the same for
  all of them.

*Proof of the first statement.* `θ_1` tends to zero for `t → -∞`, uniformly in `m`, and one small
number is sufficient by `LGT.UniformSharpness.exists_decay`.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Filter Set Topology LGT.HomogeneousClusters

noncomputable section

namespace LGT.SpaceTime

variable (G : Type*) [CommGroup G] [Finite G] (d : ℕ) {q α β : ℝ}

/-- **Exponential decay at weak coupling.** -/
theorem exists_decays (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) : ∃ t, Decays G d q α β t := by
  obtain ⟨K, hK, hdecay⟩ := UniformSharpness.exists_decay
    (curveConst_pos (d := d) (α := α) hq hβ 0) one_pos
  obtain ⟨c, hc, hdecay⟩ := hdecay 1 le_rfl
  -- the bound of the connections to the distance one
  have hlim : Tendsto (fun t : ℝ ↦ 1 - (β * Real.exp (-t) / (q + β * Real.exp (-t))) ^ 2 *
      Real.exp (-(6 * d * (α * Real.exp t)))) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ β * Real.exp (-t) / (q + β * Real.exp (-t))) atBot (𝓝 1) := by
      have h2 : (fun t : ℝ ↦ β * Real.exp (-t) / (q + β * Real.exp (-t))) =
          fun t ↦ β / (q * Real.exp t + β) := by
        funext t
        rw [Real.exp_neg]
        have := Real.exp_pos t
        field_simp
      rw [h2]
      have h3 : Tendsto (fun t : ℝ ↦ β / (q * Real.exp t + β)) atBot (𝓝 (β / (q * 0 + β))) :=
        tendsto_const_nhds.div ((Real.tendsto_exp_atBot.const_mul q).add_const β)
          (by rw [mul_zero, zero_add]; exact hβ.ne')
      rwa [mul_zero, zero_add, div_self hβ.ne'] at h3
    have h4 : Tendsto (fun t : ℝ ↦ Real.exp (-(6 * d * (α * Real.exp t)))) atBot (𝓝 1) := by
      have h5 := (Real.continuous_exp.tendsto _).comp
        (((Real.tendsto_exp_atBot.const_mul α).const_mul (6 * (d : ℝ))).neg)
      simpa [Function.comp_def] using h5
    simpa using ((h1.pow 2).mul h4).const_sub 1
  obtain ⟨t₁, ht₁, ht0⟩ := ((hlim.eventually (gt_mem_nhds (one_div_pos.2 hK))).and
    (eventually_le_atBot 0)).exists
  refine ⟨t₁ - 1, c, hc, Frequently.of_forall fun m n M T _ _ hL ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero]
    exact (radiusProb_mem_Icc (curveOdds_pos hq hα hβ m _) 0 0).2
  have hT := hL.two_mul_add_one_le hn
  have hτ : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hpos := fun t ↦ curveOdds_pos (M := M) (T := T) (d := d) hq hα hβ m t
  refine hdecay (curveProb G d M T q α β (m + 1)) t₁
    (fun k s _ ↦ (radiusProb_mem_Icc (hpos s) k _).1)
    (fun k s _ ↦ (radiusProb_mem_Icc (hpos s) k _).2)
    (fun s _ ↦ radiusProb_zero (hpos s) (fun x ↦ (dist_self _ x).ge) _)
    (fun s _ ↦ radiusProb_antitone (hpos s) _)
    (fun i hi s hs ↦ exists_deriv_curveProb_ge hq hα hβ hτ hT (hs.2.trans ht0) hi) ?_ n
  have h1 := one_sub_radiusProb_one_ge (G := G) (d := d) (M := M) (T := T) hq
    (mul_pos hα (Real.exp_pos t₁)) (mul_pos hβ (Real.exp_pos (-t₁))) hτ hT 0
  rw [Nat.cast_one, mul_one, curveProb]
  linarith

variable {d}

/-- **No exponential decay at strong coupling**, in at least one dimension of space. -/
theorem exists_not_decays (hd : 1 ≤ d) (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) :
    ∃ t, ¬Decays G d q α β t := by
  set v : ℝ := (2048 * Real.exp 1)⁻¹ with hv
  have hv0 : 0 < v := by positivity
  have h1 : Tendsto (fun t : ℝ ↦ Nat.card G * (β * Real.exp (-t))) atTop (𝓝 0) := by
    have := ((Real.tendsto_exp_neg_atTop_nhds_zero.const_mul β).const_mul (Nat.card G : ℝ))
    simpa using this
  have h2 : Tendsto (fun t : ℝ ↦ v ^ 3 * (α * Real.exp t)) atTop atTop :=
    (Real.tendsto_exp_atTop.const_mul_atTop hα).const_mul_atTop (pow_pos hv0 3)
  obtain ⟨t, h3, h4⟩ := ((h1.eventually (gt_mem_nhds (mul_pos (pow_pos hv0 3) hq))).and
    (h2.eventually_ge_atTop (Nat.card G : ℝ))).exists
  refine ⟨t, fun ⟨c, hc, H⟩ ↦ ?_⟩
  obtain ⟨m, H⟩ := H.exists
  have h5 : Tendsto (fun n : ℕ ↦ Real.exp (-(c * n))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  obtain ⟨n, hn⟩ := (h5.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have hL := isLarge_of_le (R := (2 * n : ℕ)) (n := 2 * n) le_rfl (m + 1)
    (M := 4 * n + 3) (T := (4 * n + 3) * (m + 1)) (by omega) (by nlinarith)
  rw [Nat.cast_add, Nat.cast_one] at hL
  have h6 := H n (4 * n + 3) ((4 * n + 3) * (m + 1)) hL
  have h7 := half_le_curveProb (G := G) (L := 4 * n + 3) (r := m + 1) hd hq hα hβ hv0.le
    (by rw [hv]; exact (mul_inv_cancel₀ (by positivity)).le) h3.le h4 (n := n) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at h7
  linarith

/-- **The critical point.** See the module docstring. -/
theorem exists_criticalPoint (hd : 1 ≤ d) (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) :
    ∃ tc : ℝ, (∀ t < tc, Decays G d q α β t) ∧ ∀ t, tc < t →
      ¬Decays G d q α β t ∧ ∀ n : ℕ, ∀ᶠ m : ℕ in atTop,
        ∀ (M T : ℕ) [NeZero M] [NeZero T], IsLarge M T ((m : ℝ) + 1) (2 * n : ℕ) →
          curveConst d q α β t / 6 * (t - tc) ≤ curveProb G d M T q α β (m + 1) n t := by
  obtain ⟨t₀, h₀⟩ := exists_decays G d hq hα hβ
  obtain ⟨t₁, h₁⟩ := exists_not_decays G hd hq hα hβ
  have hbdd : BddAbove {t | Decays G d q α β t} := ⟨t₁, fun t ht ↦ by
    by_contra h
    exact h₁ (Decays.mono hq hα hβ (not_le.1 h).le ht)⟩
  have hnot : ∀ t, sSup {t | Decays G d q α β t} < t → ¬Decays G d q α β t := fun t ht h ↦
    absurd (le_csSup hbdd h) (not_le.2 ht)
  refine ⟨sSup {t | Decays G d q α β t}, fun t ht ↦ ?_, fun t ht ↦ ⟨hnot t ht, fun n ↦ ?_⟩⟩
  · obtain ⟨s, hs, hts⟩ := exists_lt_of_lt_csSup ⟨t₀, h₀⟩ ht
    exact Decays.mono hq hα hβ hts.le hs
  · set tc := sSup {t | Decays G d q α β t}
    refine (exists_longRange_of_not_decays hq hα hβ (t := (tc + t) / 2) (t' := t) (by linarith)
      (hnot _ (by linarith)) n).mono fun m h M T _ _ hL ↦ ?_
    refine le_trans (le_of_eq ?_) (h M T hL)
    ring

end LGT.SpaceTime

end
