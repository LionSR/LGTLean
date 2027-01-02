/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.BlockExit
import LGTLean.Examples.IsingBoundary.Criterion

/-!
# Exit tests for the quantum ground state

The centre and spatial radius are averaged before either limit.
First the time mesh goes to zero at fixed period T, then T goes
to infinity. The block, its time separation J and the spatial torus
are held fixed.
-/

open Filter Topology Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement Z2

variable {L : ℕ} [NeZero L] {a b β : ℝ} {R J T : ℕ}

local notation "D" => boxSites L 0 (3 * R)
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝕌" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)
local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

private theorem mesh_cost (ha : 0 ≤ a) (J m : ℕ) :
    4 * (2 * ((J * (m + 1) : ℕ) : ℝ) + 1) * Real.tanh (a / (m + 1)) ≤
      4 * (2 * J + 1) * a := by
  refine (mul_le_mul_of_nonneg_left (tanh_le_self (by positivity)) (by positivity)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  push_cast
  linarith only [mul_nonneg ha (Nat.cast_nonneg m)]

private theorem block_mesh_at (ha : 0 ≤ a) (hb : 0 < b) (hl : 4 * R ≤ L)
    (ht : 2 * (J + 1) ≤ T) [NeZero T]
    (m : ℕ) {N : ℕ} [NeZero N] (he : N = T * (m + 1))
    (hno : ¬ ∃ U : Finset (Box (sides L (T * (m + 1)))), Disjoint U (walls _) ∧ ∃ x ∈ U,
      exitWeight _ (spaceTime (Real.tanh (a / (m + 1))) (stepTime b m)) U x ≤ 1 / 2) :
    R ^ 3 / 2 ≤
      4 * (2 * J + 1) * a * timeBlock (stepTime b m) (a / (m + 1)) D (0 : ZMod N) 0 +
      2 * R * timeBlock (stepTime b m) (a / (m + 1)) D (0 : ZMod N) (J * (m + 1) : ℕ) := by
  subst N
  have hn : 2 * ((J + 1) * (m + 1)) ≤ T * (m + 1) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ht
  have hh : J * (m + 1) < (J + 1) * (m + 1) :=
    Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
  have he' := block_exit (stepTime_pos b m).le (stepTime_lt_one hb m)
    (by positivity) hl hn hh hno
  exact he'.trans (add_le_add_left (mul_le_mul_of_nonneg_right (mesh_cost ha J m)
    (timeBlock_nonneg (stepTime_pos b m).le (stepTime_lt_one hb m) (by positivity) _ _ _)) _)

private theorem block_thermal (ha : 0 ≤ a) (hβ : β < 0) (hl : 4 * R ≤ L)
    (hJ : 0 < J) (ht : 2 * (J + 1) ≤ T) (hno : ¬ HasFiniteCriterion a β) :
    R ^ 3 / 2 ≤ 4 * (2 * J + 1) * a *
        (∑ p ∈ D, ∑ q ∈ D, thermalPair L a (-(2 * β)) T p q) +
      2 * R * (∑ p ∈ D, ∑ q ∈ D, thermalTwo L a (-(2 * β)) T J (oneSign p) (oneSign q)) := by
  have hT : 0 < T := by omega
  have hJT : J < T := by omega
  have : NeZero T := ⟨hT.ne'⟩
  let b := -(2 * β)
  have hb : 0 < b := by unfold b; linarith
  have he : ¬ CriterionAt L T a β := fun h ↦ hno h.finite
  unfold CriterionAt at he
  have hs := tendsto_finsetSum D (fun p _ ↦ tendsto_finsetSum D fun q _ ↦
    tendsto_timePair a b hT p q)
  have hv := tendsto_finsetSum D (fun p _ ↦ tendsto_finsetSum D fun q _ ↦
    tendsto_pathTwo a b hJ hJT (oneSign p) (oneSign q))
  refine ge_of_tendsto ((hs.const_mul _).add (hv.const_mul _)) ?_
  filter_upwards [not_frequently.mp he] with m hm
  rw [stepPlane_eq] at hm
  simp only [pathTwo_one]
  exact block_mesh_at ha hb hl ht m (time_eq hT m) hm

/-- A necessary lower bound on the equal-time and two-time block
correlations whenever the finite criterion fails. -/
theorem block_ground (ha : 0 ≤ a) (hβ : β < 0) (hl : 4 * R ≤ L) (hJ : 0 < J)
    (hno : ¬ HasFiniteCriterion a β) (hb : b = -(2 * β))
    {i : 𝕌} (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    R ^ 3 / 2 ≤ 4 * (2 * J + 1) * a *
        (∑ p ∈ D, ∑ q ∈ D, groundPair L a b i p q) +
      2 * R * (∑ p ∈ D, ∑ q ∈ D, groundTwo L a b i J (oneSign p) (oneSign q)) := by
  subst b
  have hb : 0 < -(2 * β) := by linarith
  have hs := tendsto_finsetSum D (fun p _ ↦ tendsto_finsetSum D fun q _ ↦
    tendsto_thermalPair hb hi p q)
  have hv := tendsto_finsetSum D (fun p _ ↦ tendsto_finsetSum D fun q _ ↦
    tendsto_thermalTwo hb hi J (oneSign p) (oneSign q))
  refine ge_of_tendsto ((hs.const_mul _).add (hv.const_mul _)) ?_
  filter_upwards [eventually_ge_atTop (2 * (J + 1))] with T ht
  exact block_thermal ha hβ hl hJ ht hno

theorem groundTwo_shift (hb : 0 < b) {i : 𝕌}
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) (hJ : 0 < J) (p q : 𝕍) :
    groundTwo L a b i J (oneSign p) (oneSign q) =
      groundTwo L a b i J (oneSign 0) (oneSign (q - p)) := by
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_thermalTwo hb hi J _ _)
    (tendsto_thermalTwo hb hi J _ _) ?_
  filter_upwards [eventually_gt_atTop J] with T ht
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_pathTwo a b hJ ht _ _)
    (tendsto_pathTwo a b hJ ht _ _) ?_
  filter_upwards with m
  rw [pathTwo_one, pathTwo_one]
  simpa only [zero_add, sub_add_cancel, add_zero] using timePair_add
    (N := T * (m + 1) - 1 + 1) (stepTime b m) (a / (m + 1)) 0 (q - p) p 0 (J * (m + 1) : ℕ) 0

end LGT.Ising.Boundary
