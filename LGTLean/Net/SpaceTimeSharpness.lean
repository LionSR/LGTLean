/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeTorus
import LGTLean.Net.UniformDecay

/-!
# Sharpness for random clusters in space and time with small time steps

The random clusters on the torus in space and time of `LGTLean/Net/SpaceTimeTorus.lean`, those of
the quantum Potts model, with the couplings `α e^t` in space and `β e^{-t}` in time, and `m + 1`
time steps in a unit of time. Let `θ n` be the probability of a connection to the distance `n` with
a wired boundary at the distance `2n` (`LGT.SpaceTime.curveProb`).

* `LGT.SpaceTime.Decays`: for infinitely many `m`, and for all tori with a time of at least about
  two units, `θ n ≤ e^{-c n}` for all `n`, with the same `c > 0`.
* `LGT.SpaceTime.Decays.mono`: this holds at all smaller `t`, for the same `m` and `c`.
* `LGT.SpaceTime.exists_longRange_of_not_decays`: **if it does not hold at `t`, then at every
  `t' > t` for every `n`, for all large `m` there is a torus with `θ n ≥ c' (t' - t)`**, with
  `c' > 0` that does not depend on `n` and `m`.

So there is one critical value of `t`, possibly `±∞`, with exponential decay below it and long
connections above it, both uniformly in `m`. That it is finite is not proved here. In the second
statement the torus may depend on `n` and `m`; the probabilities do not depend on the torus if it is
large compared with `n`, but this is not proved here.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter LGT.HomogeneousClusters

noncomputable section

namespace LGT.SpaceTime

/-- **Exponential decay, uniformly in infinitely many numbers of time steps** and in the torus. -/
def Decays (G : Type*) [CommGroup G] [Finite G] (d : ℕ) (q α β t : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ᶠ m : ℕ in atTop, ∀ (M T : ℕ) [NeZero M] [NeZero T],
    2 * ((m : ℝ) + 1) + 1 ≤ T → ∀ n : ℕ,
      curveProb G d M T q α β (m + 1) n t ≤ Real.exp (-(c * n))

variable {G : Type*} [CommGroup G] [Finite G] {d : ℕ} {q α β : ℝ}

theorem curveOdds_pos (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {M T : ℕ} (m : ℕ) (t : ℝ)
    (e : Bond d M T) : 0 < odds q (α * Real.exp t) (β * Real.exp (-t)) (m + 1) e :=
  odds_pos hq (mul_pos hα (Real.exp_pos _)) (mul_pos hβ (Real.exp_pos _)) (by positivity) e

/-- The probabilities increase with `t`. -/
theorem monotone_curveProb (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {M T : ℕ} [NeZero M] [NeZero T]
    {m : ℕ} (hT : 2 * ((m : ℝ) + 1) + 1 ≤ T) (n : ℕ) :
    Monotone (curveProb G d M T q α β (m + 1) n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · intro s t _
    exact le_of_eq ((radiusProb_zero (curveOdds_pos hq hα hβ m s) (fun x ↦ (dist_self _ x).ge)
      _).trans (radiusProb_zero (curveOdds_pos hq hα hβ m t) (fun x ↦ (dist_self _ x).ge) _).symm)
  · have h1 : ∀ t, ∃ θ', HasDerivAt (curveProb G d M T q α β (m + 1) n) θ' t ∧ 0 ≤ θ' := fun t ↦ by
      obtain ⟨θ', h2, h3⟩ := exists_deriv_curveProb_ge (G := G) (d := d) (M := M) hq hα hβ
        (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]) hT (le_refl t) hn
      refine ⟨θ', h2, le_trans ?_ h3⟩
      have h4 : ∀ k, 0 ≤ curveProb G d M T q α β (m + 1) k t := fun k ↦
        (radiusProb_mem_Icc (curveOdds_pos hq hα hβ m t) k _).1
      exact mul_nonneg (mul_nonneg (curveConst_pos hq hβ t).le
        (div_nonneg (Nat.cast_nonneg n) (sum_nonneg fun k _ ↦ h4 k))) (h4 n)
    choose θ' h2 h3 using h1
    exact monotone_of_deriv_nonneg (fun t ↦ (h2 t).differentiableAt) fun t ↦ by
      rw [(h2 t).deriv]
      exact h3 t

/-- **Decay holds at all smaller `t`.** -/
theorem Decays.mono (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {s t : ℝ} (hst : s ≤ t)
    (H : Decays G d q α β t) : Decays G d q α β s := by
  obtain ⟨c, hc, H⟩ := H
  exact ⟨c, hc, H.mono fun m hm M T _ _ hT n ↦
    (monotone_curveProb (G := G) (d := d) hq hα hβ hT n hst).trans (hm M T hT n)⟩

/-- **Long connections above every point without decay.** See the module docstring. -/
theorem exists_longRange_of_not_decays (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {t t' : ℝ}
    (htt : t < t') (H : ¬Decays G d q α β t) (n : ℕ) : ∀ᶠ m : ℕ in atTop,
      ∃ (M T : ℕ) (_ : NeZero M) (_ : NeZero T), 2 * ((m : ℝ) + 1) + 1 ≤ T ∧
        curveConst d q α β t' / 3 * (t' - t) ≤ curveProb G d M T q α β (m + 1) n t' := by
  set κ := curveConst d q α β t' with hκ
  have hκ0 : 0 < κ := curveConst_pos hq hβ t'
  set δ := (t' - t) / 3 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- the point between
  obtain ⟨K, hK, hdecay⟩ := UniformSharpness.exists_decay hκ0 hδ0
  obtain ⟨N, hN, -, hlong⟩ := exists_curveProb_ge (G := G) d (t₀ := t + δ) (t₁ := t') (C := 1 / K)
    (ε := κ * δ) hq hα hβ (by rw [hδ]; linarith) (by positivity) 1 n (by positivity)
  obtain ⟨c, hc, hdecay⟩ := hdecay N hN
  have H' : ∀ᶠ m : ℕ in atTop, ∃ (M T : ℕ) (_ : NeZero M) (_ : NeZero T),
      2 * ((m : ℝ) + 1) + 1 ≤ T ∧ ∃ k : ℕ, Real.exp (-(c * k)) <
        curveProb G d M T q α β (m + 1) k t := by
    by_contra h1
    refine H ⟨c, hc, (not_eventually.1 h1).mono fun m hm M T _ _ hT k ↦ ?_⟩
    by_contra h2
    exact hm ⟨M, T, inferInstance, inferInstance, hT, k, not_le.1 h2⟩
  filter_upwards [H'] with m ⟨M, T, _, _, hT, k, hk⟩
  have hτ : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have hmem := fun (t : ℝ) (k : ℕ) ↦ radiusProb_mem_Icc (G := G) (S := ends)
    (ρ := dist ((m : ℝ) + 1)) (curveOdds_pos (M := M) (T := T) (d := d) hq hα hβ m t) k 0
  refine ⟨M, T, inferInstance, inferInstance, hT, ?_⟩
  -- the number at `t + δ` is not small
  have h1 : 1 / K / (N : ℝ) ^ 1 ≤ curveProb G d M T q α β (m + 1) N (t + δ) := by
    by_contra h2
    have h3 : curveProb G d M T q α β (m + 1) N (t + δ) ≤ 1 / (K * N) := by
      rw [pow_one, div_div] at h2
      exact (not_le.1 h2).le
    have h4 := hdecay (curveProb G d M T q α β (m + 1)) (t + δ) (fun k s _ ↦ (hmem s k).1)
      (fun k s _ ↦ (hmem s k).2)
      (fun s _ ↦ radiusProb_zero (curveOdds_pos hq hα hβ m s) (fun x ↦ (dist_self _ x).ge) _)
      (fun s _ ↦ radiusProb_antitone (curveOdds_pos hq hα hβ m s) _)
      (fun i hi s hs ↦ exists_deriv_curveProb_ge hq hα hβ hτ hT (by
        have := hs.2
        rw [hδ] at this
        linarith) hi) h3 k
    rw [add_sub_cancel_right] at h4
    exact absurd h4 (not_le.2 hk)
  refine le_trans (le_of_eq ?_) (hlong M T ((m : ℝ) + 1) hτ hT h1)
  rw [hδ]
  ring

end LGT.SpaceTime

end
