/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpaceTimeFree
import LGTLean.Net.TimeDecay

/-!
# If loops around the torus are exponentially improbable, the clusters decay

The random clusters of the quantum Potts model on tori in space and time, with the odds
proportional to `e^t` (`LGTLean/Net/SpaceTimeTorus.lean`). Suppose that at `t₂`, for all large `L`,
the probability of an open path that goes once around the torus with the side `L`, along an axis in
space, is at most `C e^{-c L}`, for all large numbers `m + 1` of time steps in a unit of time and
some extent in time of at least `L` units.

* `LGT.SpaceTime.prob_joined_le_of_loop`: then the connections to all points with a coordinate `k`
  in space have a probability of at most `C e^{-c k}`, at all times, if `2k` divides `L`.
* `LGT.SpaceTime.decays_of_loops`: **then the connections decay exponentially at every `t < t₂`**,
  in the strong sense, with a wired boundary (`LGT.SpaceTime.Decays`).

*Proof.* `L / 2k` translates of a connection by `2k` along an axis make a loop; here it is used that
the bound for the loops is exponentially small. The rest is `LGT.SpaceTime.prob_far_le` and
`LGT.SpaceTime.decays_of_freeProb`. The uniqueness of an infinite cluster is not used.

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter LGT.Clusters LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
open scoped Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d : ℕ} {K : Type*} [CommGroup K] [Finite K]

/-- **From loops to connections.** -/
theorem prob_joined_le_of_loop {M T : ℕ} [NeZero M] [NeZero T] {q α β τ : ℝ} (hq : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (hτ : 0 < τ) {C c : ℝ} (hC : 1 ≤ C) {i : Fin d}
    (hloop : prob (M := M) (T := T) K q α β τ (fun O ↦ Joined O Set.univ 0 (axis i M)) ≤
      C * Real.exp (-(c * M))) (z : Cover d) (hz : 2 * (z.1 i).natAbs ∣ M) :
    prob (M := M) (T := T) K q α β τ (fun O ↦ Joined O Set.univ 0 z) ≤
      C * Real.exp (-(c * (z.1 i).natAbs)) := by
  set k := (z.1 i).natAbs with hk
  obtain ⟨s, hs⟩ := hz
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact NeZero.ne M (by rw [hs, mul_zero])
  set p := prob (M := M) (T := T) K q α β τ
    fun O ↦ Joined O Set.univ 0 (axis i ((2 * k : ℕ) : ℤ)) with hp
  have h1 := prob_joined_sq_le (K := K) (M := M) (T := T) hq hα hβ hτ i z
  have h2 := prob_joined_pow_le (K := K) (M := M) (T := T) hq hα hβ hτ i ((2 * k : ℕ) : ℤ) s
  have h3 : ((s : ℤ) * ((2 * k : ℕ) : ℤ)) = (M : ℤ) := by rw [hs]; push_cast; ring
  rw [h3] at h2
  have hC0 : 0 < C := by linarith
  have h4 : p ≤ C * Real.exp (-(c * (2 * k))) := by
    by_contra h5
    have h6 : (C * Real.exp (-(c * (2 * k)))) ^ s < p ^ s :=
      pow_lt_pow_left₀ (not_le.1 h5) (by positivity) hs0
    have h7 : C * Real.exp (-(c * M)) ≤ (C * Real.exp (-(c * (2 * k)))) ^ s := by
      rw [mul_pow, ← Real.exp_natCast_mul]
      have h8 : (s : ℝ) * -(c * (2 * k)) = -(c * M) := by rw [hs]; push_cast; ring
      rw [h8]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC hs0) (Real.exp_pos _).le
    linarith [h2.trans hloop]
  have h0 := (prob_mem_Icc (K := K) (M := M) (T := T) hq hα hβ hτ
    fun O ↦ Joined O Set.univ 0 z).1
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (h1.trans h4).trans ?_
  rw [mul_pow, ← Real.exp_natCast_mul]
  have h8 : ((2 : ℕ) : ℝ) * -(c * k) = -(c * (2 * k)) := by push_cast; ring
  rw [h8]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (Real.exp_pos _).le

/-- The tails of the sums over the shells. -/
theorem exists_sum_Ioc_le {C c ε : ℝ} (hC : 0 ≤ C) (hc : 0 < c) (hε : 0 < ε) :
    ∃ W : ℕ, ∀ n, W ≤ n →
      2 * ∑ k ∈ Ioc W n, (2 * (k : ℝ) + 1) ^ d * (C * Real.exp (-(c * k))) ≤ ε := by
  set f : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) ^ d * (C * Real.exp (-(c * k))) with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hsum : Summable f := by
    have h1 : Summable fun k : ℕ ↦ (k : ℝ) ^ d * Real.exp (-c) ^ k :=
      summable_pow_mul_geometric_of_norm_lt_one d
        (by rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_lt_one_iff.2 (by linarith))
    have h2 := ((summable_nat_add_iff 1).2 h1).mul_left (C * Real.exp c * 2 ^ d)
    refine Summable.of_nonneg_of_le hf0 (fun k ↦ ?_) h2
    have h3 : Real.exp (-c) ^ (k + 1) = Real.exp (-c) * Real.exp (-(c * k)) := by
      rw [pow_succ, ← Real.exp_natCast_mul, mul_comm]
      congr 2
      ring
    have h4 : Real.exp c * Real.exp (-c) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h5 : (2 * (k : ℝ) + 1) ^ d ≤ 2 ^ d * ((k + 1 : ℕ) : ℝ) ^ d := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by positivity) ?_ _
      push_cast
      linarith
    calc f k ≤ 2 ^ d * ((k + 1 : ℕ) : ℝ) ^ d * (C * Real.exp (-(c * k))) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = C * (Real.exp c * Real.exp (-c)) * 2 ^ d *
            (((k + 1 : ℕ) : ℝ) ^ d * Real.exp (-(c * k))) := by rw [h4]; ring
      _ = _ := by rw [h3]; ring
  have h1 := hsum.hasSum.tendsto_sum_nat
  obtain ⟨W, hW⟩ :=
    (h1.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists_forall_of_atTop
  refine ⟨W, fun n hn ↦ ?_⟩
  have h2 : ∑ k ∈ range (W + 1), f k + ∑ k ∈ Ioc W n, f k = ∑ k ∈ range (n + 1), f k := by
    rw [← sum_union (disjoint_left.2 fun k h h' ↦ by
      have := mem_range.1 h
      have := mem_Ioc.1 h'
      omega)]
    refine sum_congr (Finset.ext fun k ↦ ?_) fun _ _ ↦ rfl
    simp only [mem_union, mem_range, mem_Ioc]
    omega
  have h3 := hsum.sum_le_tsum (range (n + 1)) fun k _ ↦ hf0 k
  have h4 := hW (W + 1) (Nat.le_succ W)
  linarith

/-- **Exponential decay from loops.** See the module docstring. -/
theorem decays_of_loops {q α β : ℝ} (hq : 0 < q) (hα : 0 < α) (hβ : 0 < β) {t t₂ : ℝ} (ht : t < t₂)
    {C c : ℝ} (hc : 0 < c) {L₀ : ℕ}
    (H : ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∃ (N : ℕ) (_ : NeZero N), L ≤ N ∧
      ∀ i : Fin d, ∀ᶠ m : ℕ in atTop, prob (M := L) (T := N * (m + 1)) K q (α * Real.exp t₂)
        (β * Real.exp (-t₂)) ((m : ℝ) + 1) (fun O ↦ Joined O Set.univ 0 (axis i L)) ≤
          C * Real.exp (-(c * L))) : Decays K d q α β t := by
  have hα' : 0 < α * Real.exp t₂ := mul_pos hα (Real.exp_pos _)
  have hβ' : 0 < β * Real.exp (-t₂) := mul_pos hβ (Real.exp_pos _)
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hC0 : 0 < C' := by linarith
  refine decays_of_freeProb hq hα hβ ht fun ε hε ↦ ?_
  -- the width, the time and the distance
  obtain ⟨W, hW⟩ := exists_sum_Ioc_le (d := d) hC0.le hc (show 0 < ε / 3 by positivity)
  set δ := cutConst d W q (α * Real.exp t₂) (β * Real.exp (-t₂)) with hδ
  have hδ0 : 0 < δ := cutConst_pos hq hβ' W
  have hδ1 : δ ≤ 1 := cutConst_le_one hq hα'.le hβ' W
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 3 by positivity)
    (show 1 - δ < 1 by linarith)
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ d * Real.exp (-c) ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one d
      (by rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_lt_one_iff.2 (by linarith))
  have hlim' := hlim.const_mul (2 * d * 3 ^ d * (2 * J + 1) * (α * Real.exp t₂) * C')
  rw [mul_zero] at hlim'
  obtain ⟨n, hn1, hn2⟩ := ((hlim'.eventually (ge_mem_nhds (show 0 < ε / 3 by positivity))).and
    (eventually_ge_atTop (max (max W J) 1))).exists
  have hWn : W ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn2)
  have hJn : J ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn2)
  have hn : 1 ≤ n := (le_max_right _ _).trans hn2
  refine ⟨n + 1, Nat.le_add_left 1 n, fun R ↦ ?_⟩
  -- a large torus
  set L := 2 * n.factorial * (max L₀ (4 * (n + R) + 8)) with hL
  have hfac := Nat.factorial_pos n
  have hbig : max L₀ (4 * (n + R) + 8) ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have hL₀ : L₀ ≤ L := (le_max_left _ _).trans hbig
  have hLn : 4 * (n + R) + 8 ≤ L := (le_max_right _ _).trans hbig
  have : NeZero L := ⟨by omega⟩
  obtain ⟨N, hN0, hLN, hN⟩ := H L hL₀
  refine Eventually.frequently ?_
  filter_upwards [eventually_all.2 hN] with m hm
  refine ⟨L, N * (m + 1), inferInstance, inferInstance, ?_, ?_⟩
  · have h1 : 2 * (n + R) * (m + 1) + 3 ≤ N * (m + 1) := by
      have h2 : (2 * (n + R) + 3) * (m + 1) ≤ N * (m + 1) := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    have h2 := isLarge_of_le (R := (R : ℝ)) (n := n + R) (Nat.cast_le.2 (Nat.le_add_left R n))
      (m + 1) (M := L) (T := N * (m + 1)) (by omega) h1
    push_cast at h2
    exact h2
  · have hτ : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
    have hfar := prob_far_le (d := d) (M := L) (T := N * (m + 1)) (K := K) (n := n) (W := W)
      (J := J) hq hα' hβ' (Nat.succ_pos m) hn hJn hWn (by omega) (by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.succ_pos m))
      (θ := fun k ↦ C' * Real.exp (-(c * k))) (fun k ↦ by positivity) fun z i h1 h2 ↦ by
        refine prob_joined_le_of_loop hq hα' hβ' (by positivity) hC1 (i := i) ?_ z ?_
        · rw [← hτ]
          exact (hm i).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
        · exact Dvd.dvd.mul_right (Nat.mul_dvd_mul_left 2 (Nat.dvd_factorial h1 h2)) _
    rw [← hτ] at hfar
    refine le_trans (le_of_eq ?_) (hfar.trans ?_)
    · unfold freeProb prob
      rfl
    · have h1 := hW n hWn
      have h2 : 2 * (d : ℝ) * (2 * n + 1) ^ d * (2 * J + 1) * (α * Real.exp t₂) *
          (C' * Real.exp (-(c * n))) ≤ ε / 3 := by
        refine le_trans ?_ hn1
        have h3 : (2 * (n : ℝ) + 1) ^ d ≤ 3 ^ d * (n : ℝ) ^ d := by
          rw [← mul_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        have h4 : Real.exp (-c) ^ n = Real.exp (-(c * n)) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring
        rw [h4]
        have h5 : 0 ≤ 2 * (d : ℝ) * (2 * J + 1) * (α * Real.exp t₂) *
          (C' * Real.exp (-(c * n))) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h3 h5]
      linarith

end LGT.SpaceTime

end
