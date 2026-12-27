/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsLevels
import LGTLean.Net.TwistProbability

/-!
# The cost of a twist in the quantum Potts model

The quantum Potts model with the spins in a finite abelian group `K` on the torus `(ℤ/M)^d`,
`d ≥ 2`, as the matrix `X_γ = α Σ_e δ_γ(e) + β Σ_v E_v` with the twists `γ` along the directions
(`LGT.SpaceTime.pottsMatrix`); its largest eigenvalues are the lowest energies.

* `LGT.SpaceTime.BadDecays.exists_tension`: **if bad chains decay with a free boundary, then every
  eigenvalue with a twist `γ ≠ 1` is below the largest eigenvalue without a twist by at least
  `σ M`**, with `σ > 0` independent of `M` and of the twist.

*Proof.* The ratio of the traces of `e^{k X_γ}` and `e^{k X_1}` is the limit of the probability that
the open bonds fit the twist (`LGT.SpaceTime.tendsto_ratio`), so it is at most `B^{k/R}` with
`B = M^d e^{-s}` and `s` of the order of `M` (`LGT.SpaceTime.mean_isCompatible_le`, with the
distance `n` so large that `Δ e^{-c n} ≤ 1/e`). For `k → ∞` the traces give the largest eigenvalues.

The decay of the bad chains is a hypothesis here; for the duals of large finite abelian gauge
groups in two dimensions it is proved in `LGTLean/Examples/LargeAbelianBadChains.lean`. This file
mentions no gauge theory. It moves to QICLean together with `LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix Topology LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
  LGT.BadChains

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-- An exponential that is bounded by a constant does not grow. -/
theorem nonpos_of_exp_mul_le {x C : ℝ} (h : ∀ᶠ k : ℕ in atTop, Real.exp (k * x) ≤ C) : x ≤ 0 := by
  by_contra! hx
  have h1 : Tendsto (fun k : ℕ ↦ Real.exp (k * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  obtain ⟨k, hk, hk'⟩ := (h.and (h1.eventually_gt_atTop C)).exists
  exact absurd hk (not_le.2 hk')

/-- **The largest eigenvalue with a twist**, from a bound for bad chains at one distance `n`. -/
theorem eigenvalue_le_of_farProb {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {γ : Fin d → K} {i j : Fin d}
    (hij : i ≠ j) (hγ : γ i ≠ 1) {n s R₀ : ℕ} {v : ℝ} (hv0 : 0 < v)
    (hv : ∀ᶠ m : ℕ in atTop, ∀ (S : ℕ) [NeZero S], R₀ ≤ S → ∀ x : Vertex d M S,
      farProb (cellBlock (m + 1)) (IsBadCell (m + 1)) CellAdj cellDist
        (fun e ↦ constOn K (ends e)) (constOn K ∅)
        (odds (Fintype.card K) α β ((m : ℝ) + 1)) n x ≤ v)
    (hs : 2 * (4 * n + 2) * (s + 1) ≤ M / 2) {lam : ℝ}
    (hlam : ∀ x, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β).eigenvalues x ≤ lam)
    (x : (Fin d → ZMod M) → K) :
    ((4 * n + 2 : ℕ) : ℝ) * ((isHermitian_pottsMatrix (M := M) γ α β).eigenvalues x - lam) ≤
      Real.log ((M : ℝ) ^ d * (((4 * (4 * n + 2) + 1) ^ d : ℕ) : ℝ) ^ s * v ^ (s + 1)) := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have hM : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
  set R := 4 * n + 2 with hR
  set B : ℝ := (M : ℝ) ^ d * (((4 * R + 1) ^ d : ℕ) : ℝ) ^ s * v ^ (s + 1) with hB
  have hB0 : 0 < B := by positivity
  set hHγ := isHermitian_pottsMatrix (M := M) γ α β
  set hH := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β
  rw [← sub_nonpos]
  refine nonpos_of_exp_mul_le (C := Fintype.card ((Fin d → ZMod M) → K)) ?_
  filter_upwards [eventually_ge_atTop (R₀ + 1)] with k hk
  have hRpos : 0 < R := by omega
  have hkpos : 0 < k := by omega
  have : NeZero (k * R) := ⟨(Nat.mul_pos hkpos hRpos).ne'⟩
  -- the ratio of the traces
  have hratio := le_of_tendsto (tendsto_ratio (M := M) γ α hβ (k * R)) (b := B ^ k) (by
    filter_upwards [hv] with m hm
    have h1 := mean_isCompatible_le (K := K) (M := M) (S := k * R) (r := m + 1)
      (a := odds (Fintype.card K) α β ((m : ℝ) + 1)) (odds_pos hq hα hβ (by positivity))
      (N := n) hv0.le (hm (k * R) ((by omega : R₀ ≤ k).trans (Nat.le_mul_of_pos_right _ hRpos)))
      hij hγ (m := k) (s := s) le_rfl hs
    exact h1)
  have hZ := trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → K) α β (k * R : ℕ)
  rw [div_le_iff₀ hZ, hH.trace_exp_smul, hHγ.trace_exp_smul] at hratio
  have h1 : Real.exp ((k * R : ℕ) * hHγ.eigenvalues x) ≤
      ∑ i, Real.exp ((k * R : ℕ) * hHγ.eigenvalues i) :=
    single_le_sum (f := fun i ↦ Real.exp ((k * R : ℕ) * hHγ.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ x)
  have h2 : ∑ i, Real.exp ((k * R : ℕ) * hH.eigenvalues i) ≤
      Fintype.card ((Fin d → ZMod M) → K) * Real.exp ((k * R : ℕ) * lam) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun i _ ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hlam i) (Nat.cast_nonneg _))
  have h3 := (h1.trans hratio).trans (mul_le_mul_of_nonneg_left h2 (pow_pos hB0 k).le)
  have h4 : B ^ k = Real.exp (k * Real.log B) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hB0 k)]
  rw [h4] at h3
  have h5 : (k : ℝ) * ((R : ℝ) * (hHγ.eigenvalues x - lam) - Real.log B) =
      (k * R : ℕ) * hHγ.eigenvalues x - (k * Real.log B + (k * R : ℕ) * lam) := by
    push_cast
    ring
  rw [h5, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), Real.exp_add]
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- **The cost of a twist is proportional to the length of the torus.** See the module docstring. -/
theorem BadDecays.exists_tension {α β t : ℝ} (hd : 2 ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (H : BadDecays K d (Fintype.card K) α β t) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ L₀ : ℕ, ∀ (M : ℕ) [NeZero M], L₀ ≤ M → ∀ γ : Fin d → K, γ ≠ 1 →
      ∀ lam : ℝ, (∀ x, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) (α * Real.exp t)
        (β * Real.exp (-t))).eigenvalues x ≤ lam) → ∀ x, (isHermitian_pottsMatrix (M := M) γ
          (α * Real.exp t) (β * Real.exp (-t))).eigenvalues x ≤ lam - σ * M := by
  obtain ⟨C, c, hc, R₀, H⟩ := H
  -- the distance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (((4 * (4 * n + 2) + 1) ^ d : ℕ) : ℝ) *
      (max C 1 * Real.exp (-(c * n))) ≤ Real.exp (-1) := by
    have h1 := (eventually_mul_pow_le (half_lt_self hc) ((25 : ℝ) ^ d * max C 1) d).and
      ((eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / c)))
    obtain ⟨n, h1, h2, h3⟩ := h1.exists
    refine ⟨n, le_trans ?_ (h1.trans ?_)⟩
    · rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [mul_right_comm, ← mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h4 : 4 * (4 * n + 2) + 1 ≤ 25 * n := by omega
      exact_mod_cast Nat.pow_le_pow_left h4 d
    · refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_iff₀ hc] at h3
      linarith
  set v : ℝ := max C 1 * Real.exp (-(c * n)) with hv
  have hv0 : 0 < v := by positivity
  set R := 4 * n + 2 with hR
  have hv1 : v ≤ 1 := by
    have h1 : (1 : ℝ) ≤ ((4 * R + 1) ^ d : ℕ) := by
      exact_mod_cast Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact (le_mul_of_one_le_left hv0.le h1).trans (hn.trans (Real.exp_le_one_iff.2 (by norm_num)))
  have hR0 : (0 : ℝ) < R := by rw [hR]; positivity
  refine ⟨1 / (8 * R ^ 2), by positivity, ?_⟩
  -- the logarithm
  have hlog : ∀ᶠ M : ℕ in atTop, d * Real.log M + 2 ≤ M / (8 * R) := by
    have h1 : Tendsto (fun M : ℕ ↦ Real.log M / M) atTop (𝓝 0) := by
      have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      exact this
    have h2 : (0 : ℝ) < 1 / (16 * R * (d + 1)) := by positivity
    filter_upwards [h1.eventually (gt_mem_nhds h2), eventually_gt_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (32 * (R : ℝ))] with M h3 h4 h5
    have hM : (0 : ℝ) < M := Nat.cast_pos.2 h4
    rw [div_lt_iff₀ hM] at h3
    have h6 : (d : ℝ) * Real.log M ≤ M / (16 * R) := by
      have h7 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
      calc (d : ℝ) * Real.log M ≤ (d + 1) * Real.log M := by nlinarith
        _ ≤ (d + 1) * (1 / (16 * R * (d + 1)) * M) :=
            mul_le_mul_of_nonneg_left h3.le (by positivity)
        _ = _ := by field_simp
    have h7 : (2 : ℝ) ≤ M / (16 * R) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    calc _ ≤ (M : ℝ) / (16 * R) + M / (16 * R) := add_le_add h6 h7
      _ = _ := by field_simp; norm_num
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 hlog
  refine ⟨max (max L₁ R₀) (4 * R), fun M _ hM γ hγ lam hlam x ↦ ?_⟩
  have hM1 : L₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans hM)
  have hM2 : R₀ ≤ M := (le_max_right _ _).trans ((le_max_left _ _).trans hM)
  have hM3 : 4 * R ≤ M := (le_max_right _ _).trans hM
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 (NeZero.pos M)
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
  have h1 := eigenvalue_le_of_farProb (K := K) (M := M) (R₀ := R₀) (mul_pos hα (Real.exp_pos t))
    (mul_pos hβ (Real.exp_pos (-t))) hij hi hv0
    (H.mono fun m hm S _ hS y ↦ (hm M S hM2 hS n y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) hs1 hlam x
  -- the logarithm of the bound
  have h2 : Real.log ((M : ℝ) ^ d * (((4 * R + 1) ^ d : ℕ) : ℝ) ^ s * v ^ (s + 1)) ≤
      d * Real.log M - s := by
    have h3 : (M : ℝ) ^ d * (((4 * R + 1) ^ d : ℕ) : ℝ) ^ s * v ^ (s + 1) ≤
        (M : ℝ) ^ d * Real.exp (-s) := by
      rw [mul_assoc, pow_succ, ← mul_assoc _ _ v, ← mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ Real.exp (-1) ^ s * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) hn s)
            hv1 hv0.le (by positivity)
        _ = _ := by rw [mul_one, ← Real.exp_natCast_mul, mul_neg_one]
    refine (Real.log_le_log (by positivity) h3).trans_eq ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp]
    ring
  have h3 := hL₁ M hM1
  have h4 : (R : ℝ) * ((isHermitian_pottsMatrix (M := M) γ (α * Real.exp t)
      (β * Real.exp (-t))).eigenvalues x - lam) ≤ R * (-(1 / (8 * R ^ 2) * M)) := by
    refine (h1.trans h2).trans ?_
    have h5 : (R : ℝ) * (-(1 / (8 * R ^ 2) * M)) = M / (8 * R) - M / (4 * R) := by
      field_simp
      norm_num
    rw [h5]
    linarith
  have h5 := le_of_mul_le_mul_left h4 hR0
  linarith

end LGT.SpaceTime

end
