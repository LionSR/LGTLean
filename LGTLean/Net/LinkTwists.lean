/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PottsLevels

/-!
# The quantum Potts model with twists of all bonds in space

The quantum Potts model with the spins in a finite abelian group `K` on the torus `(ℤ/M)^d`, with a
twist `c e ∈ K` of every bond `e` in space: `α Σ_e 1{s_{src e} c_e = s_{dst e}} + β Σ_v E_v`
(`LGT.SpaceTime.linkMatrix`). The matrices `LGT.SpaceTime.pottsMatrix` are the case of a seam.

* `LGT.SpaceTime.tendsto_link_ratio`: the ratio of the traces of `e^{k X}` with and without
  the twists is the limit of the probability that the open bonds fit the twists
  (`LGT.SpaceTime.FitsTwist`).
* `LGT.SpaceTime.eigenvalue_le_of_prob`: **if for all large `k` this probability is at most `B^k`
  for `k R` units of time, every eigenvalue with the twists is at most `λ + (log B)/R`**, `λ` the
  largest one without them.
* `LGT.SpaceTime.exists_eigenvalue_ge_of_prob`: **if for all large `k` it is at least `e^{-C k}` for
  `k` units of time, the largest eigenvalue with the twists is at least `λ - C`.**

This file mentions no gauge theory. It moves to QICLean together with
`LGTLean/Net/RandomCluster.lean`.
-/

open Finset Filter Matrix Topology LGT.DecisionTree LGT.RandomCluster LGT.HomogeneousClusters
  LGT.PottsTrace

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpaceTime

variable {d M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]

/-- **The Potts model** with the twists `c` of the bonds. -/
def linkMatrix (c : (Fin d → ZMod M) × Fin d → K) (α β : ℝ) :
    Matrix ((Fin d → ZMod M) → K) ((Fin d → ZMod M) → K) ℝ :=
  α • bondSum (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst c + β • siteSum (Fin d → ZMod M) K

theorem linkMatrix_spaceTwist (γ : Fin d → K) (α β : ℝ) :
    linkMatrix (spaceTwist γ) α β = pottsMatrix (M := M) γ α β := rfl

theorem isHermitian_linkMatrix (c : (Fin d → ZMod M) × Fin d → K) (α β : ℝ) :
    (linkMatrix c α β).IsHermitian :=
  (IsHermitian.smul (isHermitian_diagonal _) (IsSelfAdjoint.all α)).add
    (isHermitian_siteSum.smul (IsSelfAdjoint.all β))

open scoped Classical in
/-- **The ratio of the traces** is the limit of a probability. -/
theorem tendsto_link_ratio (c : (Fin d → ZMod M) × Fin d → K) (α : ℝ) {β : ℝ} (hβ : 0 < β) (k : ℕ)
    [NeZero k] :
    Tendsto (fun m : ℕ ↦ mean (clusterWeight K ends
      (odds (d := d) (M := M) (T := k * (m + 1)) (Fintype.card K) α β ((m : ℝ) + 1)) ∅)
        fun O ↦ if FitsTwist c O then 1 else 0) atTop
      (𝓝 ((NormedSpace.exp ((k : ℝ) • linkMatrix c α β)).trace /
        (NormedSpace.exp ((k : ℝ) • pottsMatrix (M := M) (1 : Fin d → K) α β)).trace)) := by
  have h := tendsto_trace (fun e : (Fin d → ZMod M) × Fin d ↦ e.1) torusDst c (fun _ ↦ 1) α β k
  rw [diagonal_one, one_mul] at h
  refine (h.div (tendsto_trace_one 1 α β k)
    (trace_exp_pottsMatrix_pos 1 α β k).ne').congr fun m ↦ ?_
  have hτ : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  rw [Pi.div_apply, pathSum_link c hβ hτ, pathSum_twist 1 hβ hτ, mul_div_mul_left _ _
    (by positivity), mean]
  simp only [isCompatible_one, ite_true, one_mul]

/-- An exponential that is bounded by a constant does not grow. -/
theorem nonpos_of_exp_mul_le {x C : ℝ} (h : ∀ᶠ k : ℕ in atTop, Real.exp (k * x) ≤ C) : x ≤ 0 := by
  by_contra! hx
  have h1 : Tendsto (fun k : ℕ ↦ Real.exp (k * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  obtain ⟨k, hk, hk'⟩ := (h.and (h1.eventually_gt_atTop C)).exists
  exact absurd hk (not_le.2 hk')

open scoped Classical in
/-- **The eigenvalues with twists from above.** See the module docstring. -/
theorem eigenvalue_le_of_prob {c : (Fin d → ZMod M) × Fin d → K} {α β : ℝ} (hβ : 0 < β) {R : ℕ}
    (hR : 0 < R) {B : ℝ} (hB : 0 < B)
    (h : ∀ᶠ k : ℕ in atTop, ∀ [NeZero (k * R)], ∀ᶠ m : ℕ in atTop, mean (clusterWeight K ends
      (odds (d := d) (M := M) (T := k * R * (m + 1)) (Fintype.card K) α β ((m : ℝ) + 1)) ∅)
        (fun O ↦ if FitsTwist c O then 1 else 0) ≤ B ^ k) {lam : ℝ}
    (hlam : ∀ x, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β).eigenvalues x ≤ lam)
    (x : (Fin d → ZMod M) → K) :
    (R : ℝ) * ((isHermitian_linkMatrix c α β).eigenvalues x - lam) ≤ Real.log B := by
  set hHγ := isHermitian_linkMatrix c α β
  set hH := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β
  rw [← sub_nonpos]
  refine nonpos_of_exp_mul_le (C := Fintype.card ((Fin d → ZMod M) → K)) ?_
  filter_upwards [eventually_ge_atTop 1, h] with k hk hkm
  have : NeZero (k * R) := ⟨(Nat.mul_pos hk hR).ne'⟩
  -- the ratio of the traces
  have hratio := le_of_tendsto (tendsto_link_ratio (M := M) c α hβ (k * R)) hkm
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
  have h3 := (h1.trans hratio).trans (mul_le_mul_of_nonneg_left h2 (pow_pos hB k).le)
  have h4 : B ^ k = Real.exp (k * Real.log B) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hB k)]
  rw [h4] at h3
  have h5 : (k : ℝ) * ((R : ℝ) * (hHγ.eigenvalues x - lam) - Real.log B) =
      (k * R : ℕ) * hHγ.eigenvalues x - (k * Real.log B + (k * R : ℕ) * lam) := by
    push_cast
    ring
  rw [h5, Real.exp_sub, div_le_iff₀ (Real.exp_pos _), Real.exp_add]
  calc _ ≤ _ := h3
    _ = _ := by ring

/-- **Twists do not raise the largest eigenvalue.** -/
theorem eigenvalue_link_le (c : (Fin d → ZMod M) × Fin d → K) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {lam : ℝ}
    (hlam : ∀ x, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β).eigenvalues x ≤ lam)
    (x : (Fin d → ZMod M) → K) : (isHermitian_linkMatrix c α β).eigenvalues x ≤ lam := by
  classical
  have hq : (0 : ℝ) < Fintype.card K := Nat.cast_pos.2 Fintype.card_pos
  have h := eigenvalue_le_of_prob (c := c) (α := α) hβ (R := 1) one_pos (B := 1) one_pos
    (Eventually.of_forall fun k _ ↦ Eventually.of_forall fun m ↦ by
      rw [one_pow]
      exact (mean_mem_Icc (clusterWeight_pos (odds_pos hq hα hβ (by positivity)) ∅)
        (fun O ↦ by split_ifs <;> norm_num) fun O ↦ by split_ifs <;> norm_num).2) hlam x
  rw [Real.log_one, Nat.cast_one, one_mul] at h
  linarith

open scoped Classical in
/-- **The largest eigenvalue with twists from below.** See the module docstring. -/
theorem exists_eigenvalue_ge_of_prob {c : (Fin d → ZMod M) × Fin d → K} {α β : ℝ} (hβ : 0 < β)
    {C : ℝ} (h : ∀ᶠ k : ℕ in atTop, ∀ [NeZero k], ∃ᶠ m : ℕ in atTop, Real.exp (-(k * C)) ≤
      mean (clusterWeight K ends
        (odds (d := d) (M := M) (T := k * (m + 1)) (Fintype.card K) α β ((m : ℝ) + 1)) ∅)
          fun O ↦ if FitsTwist c O then 1 else 0) (i : (Fin d → ZMod M) → K) :
    ∃ x, (isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β).eigenvalues i - C ≤
      (isHermitian_linkMatrix c α β).eigenvalues x := by
  set hHγ := isHermitian_linkMatrix c α β
  set hH := isHermitian_pottsMatrix (M := M) (1 : Fin d → K) α β
  obtain ⟨x, hx⟩ := Finite.exists_max hHγ.eigenvalues
  refine ⟨x, ?_⟩
  rw [← sub_nonpos]
  refine nonpos_of_exp_mul_le (C := Fintype.card ((Fin d → ZMod M) → K)) ?_
  filter_upwards [eventually_ge_atTop 1, h] with k hk hkm
  have : NeZero k := ⟨by omega⟩
  have hratio := ge_of_tendsto_of_frequently (tendsto_link_ratio (M := M) c α hβ k) hkm
  have hZ := trace_exp_pottsMatrix_pos (M := M) (1 : Fin d → K) α β k
  rw [le_div_iff₀ hZ, hH.trace_exp_smul, hHγ.trace_exp_smul] at hratio
  have h1 : Real.exp (k * hH.eigenvalues i) ≤ ∑ i, Real.exp (k * hH.eigenvalues i) :=
    single_le_sum (f := fun i ↦ Real.exp (k * hH.eigenvalues i))
      (fun i _ ↦ (Real.exp_pos _).le) (mem_univ i)
  have h2 : ∑ i, Real.exp (k * hHγ.eigenvalues i) ≤
      Fintype.card ((Fin d → ZMod M) → K) * Real.exp (k * hHγ.eigenvalues x) := by
    rw [← nsmul_eq_mul, ← card_univ, ← sum_const]
    exact sum_le_sum fun i _ ↦ Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _))
  have h3 := ((mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hratio).trans h2
  rw [show (k : ℝ) * (hH.eigenvalues i - C - hHγ.eigenvalues x) =
    -(k * C) + k * hH.eigenvalues i - k * hHγ.eigenvalues x by ring, Real.exp_sub, Real.exp_add,
    div_le_iff₀ (Real.exp_pos _)]
  exact h3

end LGT.SpaceTime

end
